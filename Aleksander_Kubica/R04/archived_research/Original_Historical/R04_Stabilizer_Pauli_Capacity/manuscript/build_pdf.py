from pathlib import Path
import re,html
from reportlab.lib import colors
from reportlab.lib.styles import ParagraphStyle
from reportlab.lib.pagesizes import letter
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.platypus import SimpleDocTemplate,Paragraph
root=Path(__file__).resolve().parent
fontdir=Path('/usr/share/fonts/truetype/dejavu')
for family,fn in [('DejaVuSans','DejaVuSans.ttf'),('DejaVuSans-Bold','DejaVuSans-Bold.ttf'),('DejaVuSans-Oblique','DejaVuSans-Oblique.ttf'),('DejaVuSans-BoldOblique','DejaVuSans-BoldOblique.ttf')]:pdfmetrics.registerFont(TTFont(family,str(fontdir/fn)))
pdfmetrics.registerFontFamily('DejaVuSans',normal='DejaVuSans',bold='DejaVuSans-Bold',italic='DejaVuSans-Oblique',boldItalic='DejaVuSans-BoldOblique')
ink=colors.HexColor('#173E51');gray=colors.HexColor('#41474F')
body=ParagraphStyle('body',fontName='DejaVuSans',fontSize=9.4,leading=13.4,spaceAfter=7,textColor=colors.HexColor('#212630'),allowWidows=0,allowOrphans=0)
head=ParagraphStyle('head',fontName='DejaVuSans-Bold',fontSize=12.5,leading=16,textColor=ink,spaceBefore=10,spaceAfter=6,keepWithNext=True)
title=ParagraphStyle('title',fontName='DejaVuSans-Bold',fontSize=22,leading=27,textColor=ink,spaceAfter=12,keepWithNext=True)
author=ParagraphStyle('author',fontName='DejaVuSans-Bold',fontSize=13,leading=17,spaceAfter=8,keepWithNext=True)
def markup(x):
 x=html.escape(x); x=re.sub(r'\*\*([^*]+)\*\*',r'<b>\1</b>',x);return x
story=[]
for line in (root/'Stabilizer_Pauli_Capacity_Reviewed.md').read_text().splitlines():
 line=line.strip()
 if not line:continue
 if line.startswith('# '):story.append(Paragraph(markup(line[2:]),title if not story else head))
 elif line.startswith('### '):story.append(Paragraph(markup(line[4:]),head))
 elif line.startswith('## '):story.append(Paragraph(markup(line[3:]),head))
 elif line.startswith('**Author:'):story.append(Paragraph(markup(line),author))
 else:story.append(Paragraph(markup(line),body))
def page(c,doc):
 c.saveState();c.setFont('DejaVuSans',7.5);c.setFillColor(gray);c.drawString(48,758,'QUANTUM INFORMATION THEORY | RESEARCH CANDIDATE');c.drawRightString(564,758,'Internal review; not peer reviewed');c.setStrokeColor(colors.HexColor('#D6E2E5'));c.line(48,750,564,750);c.drawCentredString(306,31,str(doc.page));c.restoreState()
doc=SimpleDocTemplate(str(root/'Stabilizer_Pauli_Capacity_Reviewed.pdf'),pagesize=letter,leftMargin=48,rightMargin=48,topMargin=52,bottomMargin=47,title='Positive ordinary quantum capacity and zero stabilizer-encoder capacity for an explicit correlated Pauli channel',author='Sai Suhas Rangineeni');doc.build(story,onFirstPage=page,onLaterPages=page)
