#!/usr/bin/env python3
from pathlib import Path
import re
base=Path(".")
v5=(base/"inherited_v5.tex").read_text()
stand=(base/"inherited_below_half.tex").read_text()
# Frozen source copies are preserved; construct new document only.
v5=v5.replace("(Version 5)","(Version 6)",1)
v5=v5.replace(r"\hypersetup{colorlinks=true",r"\hypersetup{pdftitle={Rigorous phases of monitored quantum circuits — Version 6},colorlinks=true",1)
v5=v5.replace(r"\usepackage{microtype}",r"\usepackage{microtype,graphicx}",1)
v5=v5.replace(r"\newtheorem{proposition}[theorem]{Proposition}",r"""\newtheorem{proposition}[theorem]{Proposition}
\newtheorem{corollary}[theorem]{Corollary}
\newcommand{\Prob}{\mathbb P}
\newcommand{\Id}{\mathbb I}
\newcommand{\Tr}{\operatorname{Tr}}
\newcommand{\pc}{p_{\mathrm b}}""",1)
abstract=r"""\begin{abstract}
We prove rigorous phases of monitored quantum circuits with actual Born outcomes. For every fixed finite local dimension, ordinary one-dimensional Haar brickwork has a volume law and exponentially long passive memory at a uniform positive low monitoring rate; and it has a spatial area law and logarithmic-time passive near-purification on an interval extending \emph{strictly below} the geometric bond-percolation threshold \(1/2\). The high-side proof uses independent normalized checkerboard resources, rare soft singleton ports, a pivotal crossing comparison, independent mixed-arm estimates, and exact hyperedge parity. Its dimension-dependent gap admits a bound \(\eta_d\ge e^{-C d^4\ln(d+1)}\). The high phase is stable for invertible Kraus operators and yields all-input, record-preserving entanglement-breaking approximations. Every fixed informative efficient monitor also has a robust high phase near product or local-SWAP interactions in every dimension.

The new low-side merged-face counting proof supplies volume law and exponential memory uniformly for \(p\le1/2-\delta\) at \(d\ge C\delta^{-6}\), with a generalization to arbitrary efficient link distributions dominated in marginal purity. For a prescribed additive density tolerance \(\epsilon\), the actual-Born entropy approaches the subcritical rank min-cut already at polynomial dimension \((C/\delta^6)^{O(1/\epsilon)}\). The previously proved uniform finite-large-\(d\) approximation over the entire rate interval, including criticality, remains valid. Exact monotone checkerboard reference-resource singleton and multiport cuts are proved, but positive multiport cut density persists even in the strict actual high phase: it cannot characterize the transition.

We also retain the rigorous all-dimensional low-rate theorem, diluted entanglers, exact thermodynamic-first equality of local entropy and purification densities, sublinear-time single-shot storage strong converse and exact heralded recovery, same-POVM bounded-Schmidt-number approximation, and deterministic measurement-insertion obstructions. No replica continuation, postselected Born law, uniqueness or monotonicity of the actual finite-dimensional phase boundary, or positive-density implication of exponential passive lifetime is asserted. This is an AI-assisted proof draft with independent internal audits, not external peer review or a claim of historical priority.
\end{abstract}
\tableofcontents
\clearpage"""
v5=re.sub(r"\\begin\{abstract\}.*?\\end\{abstract\}",lambda _:abstract,v5,count=1,flags=re.S)
insert=r"""
\paragraph{Version 6 additions and principal conclusions.}
The strict finite-dimensional ordinary-Haar high phase (Theorem~\ref{v6_main}) establishes an actual Born area law and \(O(\log L)\)-time near-purification at some \(p<1/2\), for every finite \(d\). It is stable for full-rank instruments (Theorem~\ref{thm:v6fullrank}), yields uniform record-preserving EB bounds (Theorem~\ref{thm:v6uniform}), and admits the universal high-side gap estimate in Theorem~\ref{thm:quantgap}. Theorem~\ref{thm:v6informative} extends the near-product/SWAP high side to every fixed informative efficient one-site instrument. Theorems~\ref{thm:v6criticalsoft} and \ref{thm:v6mixed} concern different, continuously soft mixed-instrument laws. They do not substitute for the ordinary-Haar proof. On the low side, Theorem~\ref{thm:v6polylow} now requires only \(d\ge C\delta^{-6}\) for \(p\le1/2-\delta\), with an arbitrary efficient-link refinement. Theorem~\ref{thm:v6quantmincut} improves subcritical min-cut approximation to polynomial dimension dependence. Theorems~\ref{thm:v6monores} and \ref{thm:v6reverse} distinguish the exactly monotone checkerboard resource cut from actual trajectory entropy, by proving extent of this resource cut even inside a genuine actual high phase. These results neither establish a unique \(p_c(d)\) nor prove positive \(h_\infty\) implies exponential passive retention.
"""
v5=v5.replace(r"\paragraph{Outline.}",insert+"\n\n"+r"\paragraph{Outline.}",1)
# Integrate the already frozen standalone high-side proof, retaining its theorem and argument.
new=stand[stand.index(r"\section{Main theorem and context}"):stand.index(r"\section{Scope and verification}")]
new=new.replace(r"\section{Main theorem and context}",r"\section{The actual Haar high-measurement phase strictly below bond percolation}\label{sec:v6standard}",1)
s0=new.index("The square-lattice min-cut description")
s1=new.index(r"\section{Exact normalized resources}")
new=new[:s0]+r"The theorem is the strict finite-dimensional ordinary-Haar high-side result. It concerns actual Born entropy, not the distinct geometric rank or exact-complexity transition. We retain the independently frozen standalone proof below with the same notation and no additional premises."+"\n\n"+new[s1:]
# All labels belonging to the standalone theorem are prefixed to avoid overlaps.
new=re.sub(r"\\(label|ref|eqref)\{([^}]+)\}",lambda m:"\\"+m[1]+"{v6_"+m[2]+"}",new)
# Retain global existing V5 reference keys for duplicates; new percolation refs appended.
new=new.replace(r"\cite{skinner}",r"\cite{skin2019}").replace(r"\cite{review,fava}",r"\cite{fknv,fava}")
new=new.replace(r"Expand into replica-decomposable terms and apply Cauchy--Schwarz to $\int\norm{B_Ua_k}_2\norm{B_Ub_k}_2dU$, bounded by $\norm{a_k}_2\norm{b_k}_2$ by \eqref{v6_complete}, also with arbitrary spectator ports.",r"Expand into replica-decomposable terms. By Cauchy--Schwarz and \eqref{v6_complete}, \[\int\norm{B_Ua_k}_2\norm{B_Ub_k}_2\,dU\le\norm{a_k}_2\norm{b_k}_2.\] This also holds with arbitrary spectator ports.") 
new=new.replace(r"\label{v6_sec:v6standard}",r"\label{sec:v6standard}")
new=new.replace(r"\begin{enumerate}",r"\begin{enumerate}",1)
ext_files=["v6_high_extensions.tex","v6_informative.tex","v6_mixed_soft.tex","v6_low.tex","v6_quantmincut_softcert.tex"]
ext="\n\n".join((base/f).read_text() for f in ext_files)
# Replace explicit manual tag inherited from proof notes with a normal number.
ext=ext.replace(r"\["+"\n"+r" \sqrt{2K}\,2^m((B+1)/d)^{m/2},"+"\n"+r" \tag{27}\label{eq:v6good}"+"\n"+r"\]",
                r"\begin{equation}\label{eq:v6good}"+"\n"+r"\sqrt{2K}\,2^m((B+1)/d)^{m/2}."+"\n"+r"\end{equation}")
ext=ext.replace(r"\["+"\n"+r" \E[(1+q/r)^{F_c}\mid Y]\le (1+q/p_{\rm add})^{2M_c}\le e^{8q M_c},"+"\n"+r" \tag{28}\label{eq:v6flag}"+"\n"+r"\]",
                r"\begin{equation}\label{eq:v6flag}"+"\n"+r"\E[(1+q/r)^{F_c}\mid Y]\le (1+q/p_{\rm add})^{2M_c}\le e^{8q M_c}."+"\n"+r"\end{equation}")
endpoint=r"""
\section{What the interval bounds do and do not resolve}\label{sec:v6endpoints}
For each fixed \(d\), define \(\ell_d\) as the supremum of rates \(p\) such that every \(q\in[0,p]\) has the positive spatial volume law and exponential passive Haar memory proved above (with its own fixed constants). Define \(u_d\) as the infimum of rates \(p\) such that every \(q\in[p,1]\) has the strict area law and logarithmic-time same-record EB approximation. These are interval endpoints of certified properties, not assumed sharp thresholds, and their attainment is not asserted. The low interval is nonempty by Theorem~\ref{thm:main}; high interval by Theorems~\ref{thm:quantgap}, \ref{thm:v6uniform}. Spatial volume and bounded area are incompatible, so \(\ell_d\le u_d<1/2\). Combining the new polynomial lower theorem and quantitative high theorem gives, for sufficiently large \(d\), universal \(C,C'>0\),
\[
 \exp[-C d^4\ln(d+1)]
 \ \le\ 1/2-u_d\ \le\ 1/2-\ell_d\ \le\ C'd^{-1/6}.
\]
Both endpoints tend to the geometric percolation value, without a claim about actual critical scaling or finite-\(d\) uniqueness. For each fixed finite \(d\), there is an intervening region not settled by these interval estimates. The normalized checkerboard resource-cut monotonicity theorem is not an actual-entropy coupling, and its sharp reverse obstruction proves that resource-cut positivity alone cannot close this gap. Likewise the thermodynamic-first equality of Section~\ref{sec:phase} and operational sublinear-time spectrum theorem do not prove \(h_\infty>0\) implies an exponential passive lifetime. We distinguish all these assertions from deterministic insertion monotonicity, which fails even on full matchings.

The manuscript is an AI-assisted research draft with independent internal mathematical audits of its individual theorem families. No external peer review, historical priority, human authorship assignment or Lean certification is claimed. The accompanying finite algebra/combinatorial/numerical sanity checks are reproducibility support and not independently formalized proofs of the analytic theorems. Prior versions and the standalone high-phase proof remain frozen separately.
"""
bib_start=v5.index(r"\begin{thebibliography}")
bib_end=v5.index(r"\end{thebibliography}",bib_start)
bib=v5[bib_start:bib_end]
stand_bib=stand[stand.index(r"\begin{thebibliography}"):stand.index(r"\end{thebibliography}")]
items=re.split(r"(?=\\bibitem\{)",stand_bib)[1:]
existing=set(re.findall(r"\\bibitem\{([^}]*)\}",bib))
for item in items:
    key=re.search(r"\\bibitem\{([^}]*)\}",item)[1]
    if key not in existing and key not in {"skinner","review","v5"}: bib+="\n"+item
out=v5[:bib_start]+"\n\n\\clearpage\n\\part*{Version 6: strict high and polynomial low phases}\n\\addcontentsline{toc}{part}{Version 6: strict high and polynomial low phases}\n"+new+"\n"+ext+"\n"+endpoint+"\n"+bib+"\n\\end{thebibliography}\n\\end{document}\n"
# Ensure enough bibliography label width.
out=re.sub(r"\\begin\{thebibliography\}\{[^}]*\}",r"\\begin{thebibliography}{99}",out,count=1)
labels=re.findall(r"\\label\{([^}]*)\}",out)
assert len(labels)==len(set(labels)), [x for x in set(labels) if labels.count(x)>1]
refs=set(re.findall(r"\\(?:ref|eqref)\{([^}]*)\}",out))
assert not refs-set(labels), sorted(refs-set(labels))
citations=set()
for match in re.finditer(r"\\cite(?:\[[^\]]*\])?\{([^}]*)\}",out):
    citations.update(x.strip() for x in match[1].split(","))
bibkeys=set(re.findall(r"\\bibitem\{([^}]*)\}",out))
assert not citations-bibkeys, sorted(citations-bibkeys)
(base/"Monitored_Circuit_Phases_v6.tex").write_text(out)
print("Assembled",len(out),"characters;",len(labels),"unique labels;",len(bibkeys),"references; no missing crossref or citation.")

