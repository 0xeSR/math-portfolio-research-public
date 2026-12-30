"""Verify a folder or its enclosing ZIP without extracting any archive.
This checks bytes, identities and existing records. It never executes project code.
Run python3 verify_collection.py [folder-or-zip] with Python 3.10 or newer.
"""
from collections import Counter
from hashlib import sha256
from io import BytesIO, StringIO
from pathlib import Path, PurePosixPath
import csv, json, re, sys, zipfile


def check(v, why):
    if not v:
        raise ValueError(why)


def digest(b):
    return sha256(b).hexdigest()


def clean(name):
    p=PurePosixPath(name)
    check(not p.is_absolute() and '..' not in p.parts and str(p)==name and '\\' not in name,name)
    return name


def unzip(value, prefix):
    f=BytesIO(value) if isinstance(value,bytes) else value
    with zipfile.ZipFile(f) as z:
        check(len(set(z.namelist()))==len(z.namelist()),'Duplicate ZIP names')
        content={}
        for i in z.infolist():
            check(i.filename.startswith(prefix) and not i.is_dir(),i.filename)
            name=clean(i.filename[len(prefix):])
            content[name]=z.read(i)
        return content


def sums(d,exact=True):
    found=set()
    for l in d['SHA256SUMS'].decode().splitlines():
        fingerprint,name=l.split('  ',1)
        clean(name)
        check(name not in found and name in d and digest(d[name])==fingerprint,'Checksum '+name)
        found.add(name)
    if exact:
        check(found==set(d)-{'SHA256SUMS'},'Incomplete list of files')
    return found


def signatures(blob,project):
    """Pair the declaration printed by #check with the audited declaration name."""
    with zipfile.ZipFile(BytesIO(blob)) as z:
        text=z.read(project+'/statement-types.txt').decode()
        logs=json.loads(z.read(project+'/kernel-replay.json'))
    parts=text.strip().split('## ')
    check(parts[0]=='' and len(parts)==len(logs)+1,project+' type headings')
    result={}
    for chunk,log in zip(parts[1:],logs):
        m,sep,body=chunk.partition('\n\n')
        check(sep and m==log['module'],project+' module heading')
        names=[x.split("'")[1] for x in log['axioms']]
        matches=list(re.finditer(r'^@?('+'|'.join(map(re.escape,names))+r')(?=\.\{|\s|:)',body,re.M))
        check([r[1] for r in matches]==names,project+' missing or reordered declaration types in '+m)
        for j,r in enumerate(matches):
            stop=matches[j+1].start() if j+1<len(matches) else None
            value=body[r.start():stop].strip()
            check(':' in value,project+' empty statement '+r[1])
            check(result.setdefault(r[1],(m,value))==(m,value),project+' shared type '+r[1])
    return result


def verify_case(i,folder):
    sums(folder)
    slug=f'kenyon-{i:03}'
    data=json.loads(folder['review.json'])
    project=data['project']
    check(project==f'Kenyon{i:03}' and data['id']==i and int(data['source_record']['ID'])==i,slug)
    src=folder['main.tex']
    pdf=folder[slug+'.pdf']
    meta=data['article']
    check(meta['sha256']==digest(src) and meta['pdf_sha256']==digest(pdf),slug+' mismatched manuscript hashes')
    check(meta['key']==slug and meta['ids']==[i] and not meta['issues'],slug+' metadata')
    check(meta['title']==data['title'] and meta['pages']>0 and pdf.startswith(b'%PDF'),slug+' PDF')
    check(unzip(folder[slug+'-source.zip'],'')=={'main.tex':src},slug+' source archive')
    check(src.count(rb'\author{Sai Suhas Rangineeni}')==1 and src.count(rb'\section*{AI disclosure}')==1,slug+' author or disclosure')
    check(src.rfind(rb'\section*{AI disclosure}')>src.rfind(rb'\end{thebibliography}')>0,slug+' disclosure position')
    blob=folder[project+'.zip']
    check(data['lake']['passed'] and data['lake']['archive']==digest(blob),slug+' Lake record')
    z=unzip(blob,project+'/')
    sums(z)
    sc=json.loads(z['scope.json'])
    for k in ('project','id','status','title','modules','reports'):
        check(sc[k]==data[k],slug+' '+k)
    check(sc['scope']==data['formal'] and sc['result']==data['statement'],slug+' scope')
    check(sc['mathlib']==data['lake']['mathlib'] and b'4.37.0' in z['lean-toolchain'],slug+' toolchain')
    checks=json.loads(z['kernel-replay.json'])
    check({x['module'] for x in checks}==set(sc['modules']) and len(checks)==len(sc['modules']),slug+' module list')
    modules={}; reports={}
    for x in checks:
        name=x['module']
        code=z[name.replace('.','/')+'.lean']
        check(digest(code)==x['source'] and x['compiler']==data['lake']['compiler'],name+' source')
        check('replaying '+name in x['kernel'],name+' kernel log')
        check(not re.search(rb'(?<!\w)(sorry|admit|axiom|native_decide|unsafe)(?!\w)',code),name+' excluded token')
        modules[name]=x['source']
        for line in x['axioms']:
            match=re.fullmatch(r"'([^'\n]+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)",line)
            check(bool(match),name+' '+line)
            if match[2]:
                check(set(match[2].split(', '))<={'propext','Classical.choice','Quot.sound'},line)
            reports[match[1]]=line
    recorded=z['reports.txt'].decode().splitlines()
    check(Counter(recorded)==Counter(line for x in checks for line in x['axioms']),slug+' declarations')
    check(len(recorded)==sc['reports'] and len(recorded)>0,slug+' record count')
    check(set(sc['named_in_formal_section'])<=reports.keys(),slug+' named statements')
    check(z['statement-types.txt'] and z['verify.py'] and z['lakefile.toml'],slug+' project')
    return data,sc,modules,reports


def verify(inp):
    if inp.is_file():
        with zipfile.ZipFile(inp) as z:
            top=z.namelist()[0].split('/')[0]
            clean(top)
        d=unzip(inp,top+'/')
    else:
        d={p.relative_to(inp).as_posix():p.read_bytes() for p in inp.rglob('*')
           if p.is_file() and not any(x.startswith('.') or x=='__pycache__' for x in p.relative_to(inp).parts)}
    sums(d)
    index=list(csv.DictReader(StringIO(d['questions.csv'].decode('utf-8-sig'))))
    expected=json.loads(d['summary.json'])
    scopes=list(csv.DictReader(StringIO(d['formal-scope.csv'].decode('utf-8-sig'))))
    signatures_table=list(csv.DictReader(StringIO(d['declarations.csv'].decode('utf-8-sig'))))
    types={r['Declaration']:(r['Module'],r['Lean statement']) for r in signatures_table}
    check(len(types)==len(signatures_table),'Duplicated declarations in index')
    direct=[]
    ids=[int(r['ID']) for r in index]
    check([int(r['ID']) for r in scopes]==ids,'Matching formal scope rows')
    check(sorted(set(ids))==ids==expected['ids'],'Index and identifiers')
    names={}; modules={}; total=0; pages=0; counts=Counter()
    for row,scope in zip(index,scopes):
        i=int(row['ID'])
        prefix=f'kenyon-{i:03}/'
        data,sc,mods,rs=verify_case(i,{n[len(prefix):]:b for n,b in d.items() if n.startswith(prefix)})
        check(row['Title']==data['title'] and row['Category']==data['verdict'],prefix+' index')
        check(row['Source URL']==data['source_record']['URL'],prefix+' source')
        for field in ('PDF','TeX source','Lean package'):
            check(row[field] in d,prefix+field)
        statements=signatures(d[row['Lean package']],data['project'])
        check(statements.keys()==rs.keys(),prefix+' scope type names')
        check(all(types.get(n)==pair for n,pair in statements.items()),prefix+' type index')
        check(row['Formal coverage']==scope['Formal coverage'],prefix+' coverage')
        main=scope['Primary declarations'].split()
        if main:
            direct.append(i)
            check(set(main)<=rs.keys() and scope['Formal target'] and
                  scope['Formal coverage']=='Direct theorem',prefix+' formal target')
        else:
            check(scope['Formal coverage']=='Supporting statements',prefix+' support')
        check(scope['PDF SHA256']==data['article']['pdf_sha256'] and
              scope['Lean SHA256']==data['lake']['archive'],prefix+' scope hashes')
        check(scope['Reports']==row['Reports']==str(sc['reports']),prefix+' scope count')
        for target,added in [(names,rs),(modules,mods)]:
            for k,v in added.items():
                check(target.setdefault(k,v)==v,'Inconsistent shared item '+k)
        total+=sc['reports']
        pages+=data['article']['pages']
        counts[data['verdict']]+=1
    check(set(types)==set(names) and direct==expected['direct_theorems'],'Verified types and direct theorem registry')
    check(total==expected['reports'] and pages==expected['pages'] and len(names)==expected['declarations'], 'Total counts')
    check(counts==expected['categories'] and len(modules)==expected['modules'],'Scope counts')
    print('Verified',len(ids),'manuscripts and Lean packages,',pages,'pages,',len(modules),'distinct modules,',len(names),'distinct declaration names.')
    print('Recorded declaration checks including shared modules',total)
    print(dict(counts))
    print('This verifies the release and its build records. Each project has a separate Lake replay script.')


if __name__=='__main__':
    verify(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent)
