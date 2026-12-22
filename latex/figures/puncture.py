"""Regenerate the vector figure with Python and ReportLab. No fonts required."""
from math import sqrt
from pathlib import Path

from reportlab.lib.colors import HexColor, white
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas


def draw():
    width, height = 411, 104
    centers = (68.5, 205.5, 342.5)
    radius, cut, displacement = 47, 12, 19
    outer = HexColor("#152532")
    inner = HexColor("#4E6170")
    fill = HexColor("#DFE9EF")
    colors = (HexColor("#126585"), HexColor("#98462A"))
    # The bundled dynamic font is emitted only if used. A drawing with
    # no text then carries no extraneous dependency on Helvetica.
    pdfmetrics.registerFont(TTFont("Vera", "Vera.ttf"))
    c = Canvas(str(Path(__file__).with_suffix(".pdf")),
               pagesize=(width, height), invariant=1, pageCompression=1,
               initialFontName="Vera")
    c.setTitle("Puncturing two fillings along a single inner ball")
    c.setAuthor("")
    c.setLineCap(1)
    c.setLineJoin(1)

    def boundary(x, r, color=inner, shade=fill):
        c.setFillColor(shade)
        c.setStrokeColor(color)
        c.setLineWidth(1.05 if r == radius else 0.9)
        c.circle(x, 0, r, stroke=1, fill=1)

    def join():
        # Smooth the junctions between the tube and the two round balls.
        # The outer semicircles, including their two poles, stay unchanged.
        d, r = displacement, cut
        neck = c.beginPath()
        neck.moveTo(-d, r)
        neck.curveTo(-8, r, -10, 4.4, 0, 4.4)
        neck.curveTo(10, 4.4, 8, r, d, r)
        neck.arcTo(d-r, -r, d+r, r, 90, -180)
        neck.curveTo(8, -r, 10, -4.4, 0, -4.4)
        neck.curveTo(-10, -4.4, -8, -r, -d, -r)
        neck.arcTo(-d-r, -r, -d+r, r, -90, -180)
        neck.close()
        c.setLineWidth(0.9)
        c.setStrokeColor(inner)
        c.setFillColor(fill)
        c.drawPath(neck, stroke=1, fill=1)

    for stage, center in enumerate(centers):
        c.saveState()
        c.translate(center, height/2)
        boundary(0, radius, outer, white)
        if stage == 0:
            for x in (-displacement, displacement):
                boundary(x, cut)
        elif stage == 1:
            join()
        else:
            boundary(0, 24, inner, white)
        for x, color in zip((-displacement, displacement), colors):
            y = sqrt(radius**2 - x**2)
            c.setStrokeColor(color)
            c.setFillColor(color)
            if stage < 2:
                c.setLineWidth(1.45)
                c.setDash([2.1, 2.45], 0.7)
                c.line(x, -cut, x, cut)
                c.setDash()
                u, v = x, cut
            else:
                u, v = 24*x/radius, 24*y/radius
            for sign in (-1, 1):
                c.setLineWidth(2.05)
                c.line(u, sign*v, x, sign*y)
                c.circle(x, sign*y, 1.9, stroke=0, fill=1)
                c.circle(u, sign*v, 1.7, stroke=0, fill=1)
        c.restoreState()

    c.setLineWidth(0.85)
    c.setStrokeColor(outer)
    for x in (137, 274):
        y = height/2
        c.line(x-11, y, x+11, y)
        for sign in (-1, 1):
            c.line(x+11, y, x+6.5, y+sign*2.75)
    c.showPage()
    c.save()


if __name__ == "__main__":
    draw()
