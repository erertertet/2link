"""Rebuild the PDF note with Typst, ReportLab and pypdf.

Run from any directory with Typst 0.14 and the Python dependencies installed.
Only the final PDF is written to docs/.
"""
from io import BytesIO
from pathlib import Path
import subprocess
import tempfile

from pypdf import PdfReader, PdfWriter
from reportlab.lib.colors import HexColor
from reportlab.lib.units import mm
from reportlab.pdfgen import canvas


HERE = Path(__file__).resolve().parent
OUTPUT = HERE.parent / "TwoLink-Concordance.pdf"
TITLE = "Smooth concordance of 2-links in the 4-sphere"
TEAL = HexColor("#09665F")
SLATE = HexColor("#405967")
HAIR = HexColor("#B5CDC9")


def furniture(width, height, total):
    """Draw restrained running heads, folios and section identifiers."""
    section = ["PAPER DEPENDENCIES", "THE LINK GROUP", "SMOOTH CONCORDANCE", "FINITE PRESENTATION",
               "FINITE COVERS", "THE CHARACTER", "RELATIONS", "THE CYCLIC COVER",
               "THE FREE KERNEL", "REFERENCES"]
    stream = BytesIO()
    sheet = canvas.Canvas(stream, pagesize=(width, height), invariant=1, pageCompression=1)
    left = 27 * mm
    right = width - left
    for i in range(total):
        baseline = height - 14.7 * mm
        sheet.setFillColor(TEAL)
        sheet.rect(left, baseline - .6, 2.1, 7.4, fill=1, stroke=0)
        sheet.setFont("Helvetica-Bold", 8.4)
        sheet.drawString(left + 8, baseline, "GEOMETRIC TOPOLOGY")
        sheet.setFillColor(SLATE)
        sheet.setFont("Helvetica", 8.4)
        sheet.drawRightString(right, baseline, "20 DECEMBER 2026")
        sheet.setStrokeColor(HAIR)
        sheet.setLineWidth(.48)
        sheet.line(left, baseline - 8, right, baseline - 8)
        sheet.line(left, 18.5 * mm, right, 18.5 * mm)
        sheet.setFont("Helvetica", 8.4)
        sheet.drawString(left, 13.3 * mm, section[i] if i < len(section) else "RESEARCH NOTE")
        sheet.setFillColor(TEAL)
        sheet.setFont("Helvetica-Bold", 8.8)
        sheet.drawRightString(right, 13.3 * mm, f"{i+1:02d}   /   {total:02d}")
        sheet.showPage()
    sheet.save()
    stream.seek(0)
    return PdfReader(stream)


def build():
    with tempfile.TemporaryDirectory() as tmp:
        body = Path(tmp) / "body.pdf"
        subprocess.run(["typst", "compile", "--no-pdf-tags", "--diagnostic-format", "short",
                        str(HERE / "Concordance.typ"), str(body)], check=True)
        content = PdfReader(BytesIO(body.read_bytes()))
    if len(content.pages) != 10:
        raise ValueError(f"Expected 10 sections, got {len(content.pages)} pages. Check the fonts.")
    mb = content.pages[0].mediabox
    folios = furniture(float(mb.width), float(mb.height), len(content.pages))
    writer = PdfWriter()
    writer.add_metadata({"/Title": TITLE, "/Subject": "Smooth sliceness, concordance and verification in Lean",
                         "/Creator": "Typst and ReportLab"})
    for index, page in enumerate(content.pages):
        dest = writer.add_page(page)
        dest.merge_page(folios.pages[index])
    sections = [(0, "Paper dependency list"),
                (1, "The complement and its parafree quotient"),
                (2, "Slicing and prescribed endpoints"),
                (3, "Appendix. Finite presentation and transfer"),
                (4, "The comparison of finite covers"),
                (5, "A primitive character"),
                (6, "The relation identity"),
                (7, "Generators and the tree in the cyclic cover"),
                (8, "The free kernel"),
                (9, "References and formal verification")]
    for index, name in sections:
        if index < len(content.pages):
            writer.add_outline_item(title=name, page_number=index)
    writer.write(OUTPUT)
    result = PdfReader(OUTPUT)
    assert len(result.pages) == len(content.pages)
    print(f"Wrote {len(result.pages)} pages to {OUTPUT}")


if __name__ == "__main__":
    build()
