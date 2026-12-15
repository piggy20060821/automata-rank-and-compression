"""Draw both vector figures in the working manuscript. Requires reportlab."""
from pathlib import Path
from math import sqrt
import reportlab
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont

base=Path(__file__).resolve().parent
fonts=Path(reportlab.__file__).parent/"fonts"
for name,fn in (("Text","Vera.ttf"),("Bold","VeraBd.ttf"),("It","VeraIt.ttf")):
    pdfmetrics.registerFont(TTFont(name,str(fonts/fn)))
ink="#213243"; muted="#455d6d"; light="#c9d7de"; axis="#758b98"
teal="#006e68"; amber="#983a16"; fill="#d4ece8"; rose="#f9ede7"
def canvas(out,h,title):
    global c
    c=Canvas(str(base/out),pagesize=(466,h),invariant=1,initialFontName="Text",initialFontSize=9)
    c.setAuthor("Xinping Su")
    c.setTitle(title)
def word(x,y,s,size=9,col=ink,font="Text",anchor="left"):
    c.setFont(font,size)
    c.setFillColor(HexColor(col))
    fn={"left":c.drawString,"center":c.drawCentredString,"right":c.drawRightString}[anchor]
    fn(x,y,s)
def line(x,y,X,Y,col=ink,lw=.65,dash=()):
    c.setStrokeColor(HexColor(col));c.setLineWidth(lw);c.setDash(list(dash));c.line(x,y,X,Y);c.setDash([])
def rect(x,y,w,h,col):
    c.setFillColor(HexColor(col));c.rect(x,y,w,h,stroke=0,fill=1)
def end():
    c.showPage();c.save()
def regions():
    canvas("regions.pdf",123,"Two cuts of an ordered graph")
    word(7,108,"Marks across the fixed cut",9.2,ink,"Bold")
    word(301,108,"After the new cut",9.2,ink,"Bold")
    x,y,w,h=72,7,96,35
    for i in range(2):
        for j in range(2):
            u,v=x+w*j,y+h*(1-i)
            kept=i!=j
            rect(u,v,w,h,fill if kept else rose)
            label=(("pivot + old","first piece"),("second piece","old"))[i][j]
            word(u+w/2,v+14,label,9.4,teal if kept else amber,"Bold" if kept else "Text","center")
    for i in range(2):
        word(x+w*(i+.5),85,("B positive","B negative")[i],9.2,muted,"Text","center")
        word(x-6,y+h*(1.5-i)-3,("A positive","A negative")[i],9.2,muted,"Text","right")
    line(x+w,y,x+w,y+2*h,"#ffffff",1.6)
    line(x,y+h,x+2*w,y+h,"#ffffff",1.6)
    line(282,7,282,98,light,.7)
    for pos,clr,label,description,description2 in [(85,teal,"Recurse separately","The two green pieces","have disjoint vertices."),(36,amber,"Charge once","The two other cells share","one monochromatic budget.")]:
        rect(301,pos,8,8,clr)
        word(315,pos,label,9.2,clr,"Bold")
        word(301,pos-12,description,9.4,ink)
        word(301,pos-24,description2,9.4,ink)
    end()
def chart():
    canvas("profile.pdf",160,"The local saving at short rank 0.78 n")
    # Normalized compression estimate as a function of the active fraction x.
    l,r,b,t=37,301,26,139
    a=.78; x0=.34; x1=.43; y0=.075; y1=.23
    X=lambda x:l+(x-x0)*(r-l)/(x1-x0)
    Y=lambda y:b+(y-y0)*(t-b)/(y1-y0)
    old=lambda x:(1-x)**2/2
    def new(x):
        return old(x)-(a-x)**2/2+a*sqrt(max(0,a-2*x)*(a-x)/2)
    ticks=[.08,.12,.16,.20]
    for y in ticks:
        line(l,Y(y),r,Y(y),light,.42)
        word(l-5,Y(y)-2.8,"%.2f"%y,8.3,muted,"Text","right")
    for x in (.34,.36,.39,.41,.43):
        line(X(x),b,X(x),b-3,axis,.65)
        word(X(x),b-14,"%.2f"%x,8.3,muted,"Text","center")
    line(l,b,r,b,axis)
    line(l,b,l,t,axis)
    xs=[x0+q*(x1-x0)/900 for q in range(901)]+[.39]
    xs=sorted(set(xs))
    ps=c.beginPath()
    ps.moveTo(X(x1),Y(old(x1)))
    for x in reversed(xs):ps.lineTo(X(x),Y(old(x)))
    for x in xs:ps.lineTo(X(x),Y(min(old(x),new(x))))
    ps.close()
    c.setFillColor(HexColor(fill));c.drawPath(ps,fill=1,stroke=0)
    p=c.beginPath();p.moveTo(X(x0),Y(old(x0)))
    for x in xs:p.lineTo(X(x),Y(old(x)))
    c.setLineWidth(1.4);c.setStrokeColor(HexColor(ink));c.drawPath(p)
    p=c.beginPath();p.moveTo(X(x0),Y(min(old(x0),new(x0))))
    for x in xs:p.lineTo(X(x),Y(min(old(x),new(x))))
    c.setLineWidth(1.7);c.setStrokeColor(HexColor(teal));c.drawPath(p)
    line(X(.39),b,X(.39),t,amber,.8,[2.5,2.3])
    word(l,148,"First compression length divided by n²",8.8,muted,"Bold")
    word(X(.39)+4,129,"half rank",8.5,amber,"Text")
    word(r+21,12,"b / n",8.5,muted,"It")
    line(321,127,342,127,ink,1.4);word(348,124,"Frankl–Pin",9.5,ink,"Bold")
    line(321,104,342,104,teal,1.7);word(348,101,"Ordered pairs",9.5,teal,"Bold")
    rect(321,73,16,10,fill)
    word(345,74,"Saving",9.6,ink)
    word(321,52,"The saving extends",9.35,muted)
    word(321,39,"to both sides of half",9.35,muted)
    word(321,26,"the short rank.",9.35,muted)
    end()
if __name__=="__main__": regions(); chart()
