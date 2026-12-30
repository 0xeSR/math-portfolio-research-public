from reportlab.platypus import SimpleDocTemplate, Paragraph, Spacer, Table, TableStyle, PageBreak
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.styles import ParagraphStyle
from reportlab.lib.colors import HexColor, black
from reportlab.lib.enums import TA_CENTER
from reportlab.lib.pagesizes import letter
from pathlib import Path
import sys
out=Path(sys.argv[1]) if len(sys.argv)>1 else Path("note.pdf")
fonts="/usr/share/fonts/truetype/dejavu"
for name, file in [("Serif","DejaVuSerif.ttf"),("SerifBold","DejaVuSerif-Bold.ttf"),("Sans","DejaVuSans.ttf"),("Mono","DejaVuSansMono.ttf")]:
    pdfmetrics.registerFont(TTFont(name,f"{fonts}/{file}"))
pdfmetrics.registerFontFamily("Serif",normal="Serif",bold="SerifBold",italic="Serif",boldItalic="SerifBold")
body=ParagraphStyle("Body",fontName="Serif",fontSize=10.5,leading=15.5,spaceAfter=7,textColor=HexColor("#171717"))
title=ParagraphStyle("Title",parent=body,fontName="SerifBold",fontSize=21.5,leading=27,alignment=TA_CENTER,spaceAfter=12)
meta=ParagraphStyle("Meta",parent=body,fontName="Sans",fontSize=9,leading=13,alignment=TA_CENTER,textColor=HexColor("#515151"),spaceAfter=20)
head=ParagraphStyle("Heading",parent=body,fontName="SerifBold",fontSize=13,leading=18,spaceBefore=8,spaceAfter=7)
equation=ParagraphStyle("Equation",parent=body,fontName="Serif",alignment=TA_CENTER,fontSize=11.2,leading=17,spaceBefore=4,spaceAfter=12)
small=ParagraphStyle("Small",parent=body,fontSize=9.5,leading=14)
story=[]
def p(s,style=body): story.append(Paragraph(s,style))
def eq(s): p(s,equation)
def heading(s): p(s,head)
p("A counterexample to the Gaussian integral spectrum conjecture",title)
p("Research note · 25 December 2026",meta)
p("<b>Abstract.</b> For every positive integer n, we construct an explicit family of 2<super>⌈n²/2⌉</super> sign matrices with entirely integral spectrum. For even n a subfamily of size 2<super>(n²−n)/2</super> is nilpotent. Accordingly, the probability of a Gaussian-integral spectrum is at least 2<super>−⌊n²/2⌋</super>. This refutes Conjecture 9.5 of Vu’s 2021 survey. The two family counts, characteristic polynomials and probability bounds have formal Lean proofs.")
heading("1. Nilpotent sign matrices")
p("Let M be a uniform matrix in {−1, 1}<super>n×n</super>. Conjecture 9.5 of [1] predicts that Pr(spec(M) ⊆ ℤ[i]) = 2<super>−(1+o(1))n²</super>. The following gives a counterexample.")
p("<b>Theorem.</b> For n = 2m, at least 2<super>2m²−m</super> distinct matrices in {−1, 1}<super>n×n</super> satisfy M<super>n</super> = 0.")
p("<b>Proof.</b> Group the coordinate indices into m ordered pairs. Construct M as an m × m array of 2 × 2 blocks. Choose a, b ∈ {−1, 1} independently in each off-diagonal block and choose one sign a in each diagonal block.")
rows=[[Paragraph("i &lt; j",small),Paragraph("i = j",small),Paragraph("i &gt; j",small)],[Paragraph("⎡a&nbsp;&nbsp; b⎤<br/>⎣a&nbsp;&nbsp; b⎦",equation),Paragraph("⎡a&nbsp; −a⎤<br/>⎣a&nbsp; −a⎦",equation),Paragraph("⎡a&nbsp; −a⎤<br/>⎣b&nbsp; −b⎦",equation)]]
tab=Table(rows,colWidths=[150,150,150],hAlign="CENTER")
tab.setStyle(TableStyle([("ALIGN",(0,0),(-1,-1),"CENTER"),("VALIGN",(0,0),(-1,-1),"MIDDLE"),("TOPPADDING",(0,0),(-1,-1),4),("BOTTOMPADDING",(0,0),(-1,-1),5),("LINEBELOW",(0,0),(-1,0),0.5,HexColor("#BBBBBB"))]))
story.extend([tab,Spacer(1,8)])
p("Let U be the subspace of ℚ<super>2m</super> consisting of vectors equal within every pair. Every block preserves the equal-coordinate line, so M(U) ⊆ U. In its ordered pair basis the restriction is strictly upper triangular; its upper entries are a+b and the remaining entries are zero. In pairwise difference coordinates on ℚ<super>2m</super>/U, the induced map is strictly lower triangular, with lower entries a−b.")
p("It follows that M<super>m</super>(ℚ<super>2m</super>) ⊆ U and M<super>m</super>(U)=0. Thus M<super>2m</super>=0. Every chosen sign is recoverable from its block. There are m(m−1) off-diagonal blocks with two free signs and m diagonal blocks with one free sign, for an exact family size 2<super>2m(m−1)+m</super> = 2<super>2m²−m</super>. □")
story.append(PageBreak())
heading("2. A stronger bound at every order")
p("<b>Theorem.</b> For every n ≥ 1 there are at least 2<super>⌈n²/2⌉</super> sign matrices with entirely integral spectrum.")
p("In the construction on page 1, allow the diagonal blocks to be arbitrary equal-row blocks with rows (a,b). The quotient remains strictly lower triangular; the restriction to U is upper triangular with diagonal entries a+b. Its full characteristic polynomial has only integer roots (the same diagonal integers and m zeros). There are now two independent signs per block, so the family size is 2<super>2m²</super> at n=2m.")
p("For odd n=2m+1, append a singleton coordinate, placed last in the ordered basis of U. Its column has two equal entries in each pair, its row has two opposite entries in each pair, and its diagonal is an arbitrary sign. The enlarged U remains invariant; its restriction is upper triangular with an additional diagonal entry ±1. The induced quotient is unchanged. The new 2m+1 signs can be freely chosen and recovered, giving exactly 2<super>2m²+2m+1</super> distinct matrices.")
p("For both parities the family size is 2<super>⌈n²/2⌉</super>. Dividing by the 2<super>n²</super> equally likely matrices gives")
eq("Pr(spec(M) ⊆ ℤ[i]) ≥ 2<super>−⌊n²/2⌋</super>.")
p("This contradicts the exponent in Conjecture 9.5. The optimal exponential rate is not determined by this refutation.")
heading("3. Verification and related work")
p("The accompanying Lean files verify the nilpotent and integer-spectrum block constructions, injectivity, exact family and sample-space counts, factorizations of characteristic polynomials, integrality of all roots, and the cross-multiplied probability inequalities. The check uses only standard Lean foundational axioms.")
p("Already, the classical mixed-product identity gives a simpler refutation: C ⊗ B is square-zero for arbitrary sign B and C with rows (1,1), (−1,−1). The paired construction is quantitatively stronger.")
p("Small-order counts appear in OEIS A306819 [2]. A documented independent priority search found no prior explicit refutation or matching paired-block estimate. This does not certify first discovery or exclude unindexed work.")
heading("References")
p("[1] V. H. Vu, <i>Recent progress in combinatorial random matrix theory</i>, Probability Surveys 18 (2021), Conjecture 9.5. <link href='https://doi.org/10.1214/20-PS346' color='#164D78'>doi:10.1214/20-PS346</link>.",small)
p("[2] J. Thornton, <i>Number of nilpotent n × n matrices with elements {−1, 1}</i>, OEIS A306819. <link href='https://oeis.org/A306819' color='#164D78'>oeis.org/A306819</link>.",small)
def page(canvas,doc):
    canvas.saveState()
    canvas.setStrokeColor(HexColor("#BBBBBB")); canvas.setLineWidth(.4)
    canvas.line(72,44,540,44)
    canvas.setFont("Sans",8.5);canvas.setFillColor(HexColor("#555555"))
    canvas.drawString(72,29,"Research note · for mathematical review")
    canvas.drawRightString(540,29,str(doc.page))
    canvas.restoreState()
doc=SimpleDocTemplate(str(out),pagesize=letter,leftMargin=72,rightMargin=72,topMargin=55,bottomMargin=60,title="A counterexample to the Gaussian integral spectrum conjecture")
doc.build(story,onFirstPage=page,onLaterPages=page)
