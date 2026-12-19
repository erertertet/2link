"""Build the companion note with Typst 0.14, ReportLab, and pypdf."""
from io import BytesIO
from pathlib import Path
import subprocess
import tempfile

from pypdf import PdfReader, PdfWriter
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from reportlab.lib.units import mm


HERE = Path(__file__).resolve().parent
SRC = HERE / "AmbientSurgery.typ"
OUT = HERE.parent / "TwoLink-Ambient-Surgery.pdf"
TITLE = "Ambient surgery and sliceness of sphere links"
TEAL, INK, RULE = map(HexColor, ("#00665E", "#405669", "#B2C9CC"))


def folios(w, h, titles):
    data = BytesIO()
    c = canvas.Canvas(data, pagesize=(w, h), invariant=1, pageCompression=1)
    l, r, y = 26 * mm, w - 26 * mm, h - 14.5 * mm
    for n, (tag, _) in enumerate(titles, start=1):
        c.setFillColor(TEAL)
        c.rect(l, y - .5, 2.2, 7.3, stroke=0, fill=1)
        c.setFont("Helvetica-Bold", 8.2)
        c.drawString(l + 8, y, "GEOMETRIC TOPOLOGY    /    RESEARCH NOTE")
        c.setFont("Helvetica", 8.2)
        c.setFillColor(INK)
        c.drawRightString(r, y, "19 DECEMBER 2026")
        c.setStrokeColor(RULE)
        c.setLineWidth(.48)
        c.line(l, y - 8, r, y - 8)
        c.line(l, 18.6 * mm, r, 18.6 * mm)
        c.drawString(l, 13.3 * mm, tag.upper())
        c.setFont("Helvetica-Bold", 8.6)
        c.setFillColor(TEAL)
        c.drawRightString(r, 13.3 * mm, f"{n:02d}   /   {len(titles):02d}")
        c.showPage()
    c.save()
    data.seek(0)
    return PdfReader(data)


def build():
    titles = [line[3:].split(" | ", maxsplit=1)
              for line in SRC.read_text(encoding="utf8").splitlines() if line.startswith("//@")]
    with tempfile.TemporaryDirectory() as tmp:
        body = Path(tmp) / "content.pdf"
        subprocess.run(["typst", "compile", "--no-pdf-tags", "--diagnostic-format", "short",
                        str(SRC), str(body)], check=True)
        pages = PdfReader(BytesIO(body.read_bytes())).pages
        if len(pages) != len(titles):
            for j, p in enumerate(pages):
                print(j+1, p.extract_text()[:66].encode("ascii", "replace").decode())
            raise ValueError(f"{len(pages)} pages, {len(titles)} sections")
        w, h = (float(x) for x in (pages[0].mediabox.width, pages[0].mediabox.height))
        overlay = folios(w, h, titles)
        writer = PdfWriter()
        writer.add_metadata({"/Title": TITLE, "/Creator": "Typst and ReportLab",
                             "/Subject": "Geometric and group-theoretic conditions for smooth concordance"})
        for i, p in enumerate(pages):
            dest = writer.add_page(p)
            dest.merge_page(overlay.pages[i])
            writer.add_outline_item(title=titles[i][1], page_number=i)
        writer.write(OUT)
        doc = PdfReader(OUT)
        assert len(doc.pages) == len(titles)
        print(f"{len(titles)} pages, {sum(len(p.get('/Annots', [])) for p in doc.pages)} links. {OUT}")


if __name__ == "__main__":
    build()
