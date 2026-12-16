"""Vector diagram of the six-state instance. Run with Python and ReportLab."""
from pathlib import Path
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
root=Path(__file__).resolve().parent
p=canvas.Canvas(str(root/"pairs.pdf"),pagesize=(445,76),invariant=True)
p.setTitle("The three antipodal pairs along the word baabab")
ink=HexColor("#1A293B")
accent=HexColor("#006460")
silver=HexColor("#A4AEB8")
seq=[(1,1,1),(0,1,1),(1,0,1),(1,1,0),(0,0,1),(1,0,0),(0,0,0)]
for j,lab in enumerate(["A","B","D"]):
    p.setFont("Times-Italic",11)
    p.setFillColor(ink)
    p.drawCentredString(10,49-20*j,lab)
for i,state in enumerate(seq):
    x=34+65*i
    p.setFillColor(ink)
    p.setFont("Helvetica",8.3)
    p.drawCentredString(x,66,str(i))
    for j,value in enumerate(state):
        y=52-20*j
        if value:
            p.setStrokeColor(accent)
            p.setFillColor(accent)
            p.circle(x-3.3,y,2.35,fill=1,stroke=0)
            p.circle(x+3.3,y,2.35,fill=1,stroke=0)
        else:
            p.setLineWidth(.85)
            p.setStrokeColor(silver)
            p.circle(x,y,2.45,fill=0,stroke=1)
    if i<6:
        p.setLineWidth(.7)
        p.setStrokeColor(ink)
        p.setFillColor(ink)
        p.line(x+13,32,x+51,32)
        p.line(x+47,34,x+51,32)
        p.line(x+47,30,x+51,32)
        p.setFont("Times-Italic",12)
        p.drawCentredString(x+32,37,"baabab"[i])
p.showPage()
p.save()
