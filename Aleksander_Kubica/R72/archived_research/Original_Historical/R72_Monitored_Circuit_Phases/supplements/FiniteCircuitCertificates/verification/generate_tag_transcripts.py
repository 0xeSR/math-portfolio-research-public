#!/usr/bin/env python3
"""Independent integer transcript generator for original six-tag Gram certificate.
Generated blocks checked in Lean by kernel-reducible decide, no native_decide.
"""
from pathlib import Path
import sys
D=Path(__file__).resolve().parent.parent
orig=D.parent.parent/"research_supplements"/"symmetric_squashing_qubit_gram_certificate.py"
# Reimplement actual original bit/amplitude formula; compare histogram separately.
amp=[]
for i in range(8):
 for j in range(8):
  if i!=j:
   amp.extend([(i*512+j*64+i*8+j,1),(i*512+j*64+j*8+i,-1)])
def take(x,ps):
 y=0
 for p in ps:y=2*y+((x>>(11-p))&1)
 return y
def group(xs):
 d={}
 for k,v in xs:d.setdefault(k,[]).insert(0,v)
 return list(d.items())
def term(x):
 if isinstance(x,list):return '['+','.join(map(term,x))+']'
 if isinstance(x,tuple):return '('+','.join(map(term,x))+')'
 return str(x)
def generate(m):
 keep=[0,1,2]+[6+k for k in range(6) if m>>k&1]
 drop=[k for k in range(12) if k not in keep]
 proj=[(take(x,drop),(take(x,keep),v)) for x,v in amp]
 col=group(proj)
 pair=[(a*512+b,v*w) for _,rows in col for a,v in rows for b,w in rows]
 shards=[]
 for s in range(2**len(keep)//8):
  G=[(k,sum(v)) for k,v in group([(k,v) for k,v in pair if k//4096==s])]
  shards.append((sum(v for k,v in G if k//512==k%512),sum(v*v for k,v in G)))
 assert sum(t for t,p in shards)==112
 # Actual input table projection, grouping, pair expansion checked separately.
 prefix=f'tag{m}_'
 out='import QubitTagGram\nnamespace LedgerCircuit\nset_option maxRecDepth 20000\nset_option maxHeartbeats 5000000\n'
 names=[]
 def add(name,stmt,proof):
  nonlocal out
  n=prefix+name;names.append(n);out+=f'theorem {n} : {stmt}:={proof}\n';return n
 out+=f'def {prefix}proj : List (Nat×(Nat×Int)):={term(proj)}\n'
 out+=f'def {prefix}cols : List (Nat×List (Nat×Int)):={term(col)}\n'
 out+=f'def {prefix}pairs : List (Nat×Int):={term(pair)}\n'
 n1=add('projection',f'projections {m}={prefix}proj','by decide')
 n2=add('columns',f'tagColumns {m}={prefix}cols',f'by rw [tagColumns,{n1}];decide')
 n3=add('pairs_eq',f'pairEntries {m}={prefix}pairs',f'by rw [pairEntries,{n2}];decide')
 add('coverage',f'({prefix}pairs.all (fun p=>p.1/4096<nShards {m}))=true','by decide')
 sh=[]
 for i,tup in enumerate(shards):
  sh.append(add(f'shard{i}',f'shardCheck {prefix}pairs {i}={term(tup)}','by decide'))
 rg=add('shards_range',f'List.range (nShards {m})={term(list(range(len(shards))))}','by decide')
 n4=add('all',f'allShards {m}={term(shards)}',f'by rw [allShards,{n3},{rg}];simp only [List.map_cons,List.map_nil,'+','.join(sh)+']')
 add('trace_purity',f'gramTrace {m}=112 ∧ gramPurity {m}={sum(p for t,p in shards)}',f'by rw [gramTrace,gramPurity,{n4}];decide')
 out+='\n'.join('#print axioms '+n for n in names)+'\nend LedgerCircuit\n'
 (D/'lean'/f'TagMask{m:02d}.lean').write_text(out)
 print(m,len(shards),sum(p for t,p in shards),len(names))
if __name__=='__main__':
 for m in map(int,sys.argv[1:]):generate(m)
