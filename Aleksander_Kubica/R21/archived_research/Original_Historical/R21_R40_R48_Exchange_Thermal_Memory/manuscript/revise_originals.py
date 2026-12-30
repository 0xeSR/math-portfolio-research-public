from pathlib import Path
import fitz,zipfile,re
root=Path(__file__).resolve().parent
z=zipfile.ZipFile(root.parent/'source_material/Exchange_and_Thermal_Memory_Research.zip')
generic='AI was used extensively for mathematical development, theoretical modeling, numerical computation, formalization, review and manuscript preparation under the author’s direction. This does not assert that the author personally derived every argument or independently checked every line.'
for f in ['Exchange_Gradient_Control','Exchange_Hardware','Thermal_Spin_Memory']:
 orig=z.read('Spin_Hardware/'+f+'.pdf'); doc=fitz.open(stream=orig,filetype='pdf')
 p=doc[0]
 p.add_redact_annot(fitz.Rect(71,70,285,90),fill=(1,1,1))
 p.add_redact_annot(fitz.Rect(71,694,541,726),fill=(1,1,1))
 p.apply_redactions()
 p.insert_text((72,82),'Sai Suhas Rangineeni | RESEARCH DRAFT',fontsize=10,color=(.10,.27,.35),fontname='hebo')
 p.insert_textbox(fitz.Rect(72,696,540,727),'Theory and simulation or conditional analysis for independent review. No experimental or worldwide priority claim. See final page for AI disclosure and formal verification scope.',fontsize=9,color=(.10,.27,.35),fontname='heit',lineheight=1.2)
 n=doc.new_page(width=612,height=792)
 n.insert_text((72,95),'Verification and disclosure',fontsize=19,fontname='hebo',color=(.10,.27,.35))
 n.insert_text((72,125),'Sai Suhas Rangineeni',fontsize=12,fontname='hebo')
 scope='The accompanying original MemoryBounds.lean source verifies 15 shared algebraic, analytic and finite combinatorial implications. The current replay migrates the proof source to Lean 4.33.0 / pinned Mathlib; actual status and edits are in the verification log. Shared declarations must not be counted as 15 distinct declarations for each paper. The mathematical hypotheses are exactly those in the statements. The full physical spectral, device, experimental, coding and end-to-end claims are not Lean formalized. Numerical and conditional work is not evidence of a fabricated device, achieved fidelity or practical lifetime.'
 n.insert_textbox(fitz.Rect(72,148,540,365),scope,fontsize=11,fontname='heit',lineheight=1.4)
 n.insert_text((72,380),'AI disclosure',fontsize=14,fontname='hebo',color=(.10,.27,.35))
 n.insert_textbox(fitz.Rect(72,400,540,600),generic.replace('’',"'"),fontsize=11,fontname='helv',lineheight=1.4)
 meta=doc.metadata;meta['author']='Sai Suhas Rangineeni';doc.set_metadata(meta); doc.save(root/(f+'_Reviewed.pdf'),garbage=4,deflate=True)
 tex=z.read('Spin_Hardware/'+f+'.tex').decode()
 tex=tex.replace('RESEARCH DRAFT\\hfill','Sai Suhas Rangineeni | RESEARCH DRAFT\\hfill',1)
 tex=re.sub(r'\\noindent\{\\small\\color\{sea\}(?:Research draft for independent review|Theory and simulation draft for independent review|Research draft prepared with AI assistance)[^\n]+\}',r'\\noindent{\\small\\color{sea}Theory and simulation or conditional analysis for independent review. No experimental or worldwide priority claim. See final section for AI disclosure and verification scope.}',tex,count=1)
 tex=tex.replace('\\end{document}','\\newpage\n\\section*{Verification and disclosure}\n\\textbf{Sai Suhas Rangineeni}\\par\n'+scope+'\n\\section*{AI disclosure}\n'+generic.replace('’',"'")+'\n\\end{document}')
 (root/(f+'_Reviewed.tex')).write_text(tex)
 old=fitz.open(stream=orig,filetype='pdf'); out=fitz.open(root/(f+'_Reviewed.pdf'))
 assert len(out)==len(old)+1
 for i in range(1,len(old)): assert old[i].get_pixmap().samples==out[i].get_pixmap().samples,(f,i)
 print(f, len(out), 'all original body pages pixel-identical')
