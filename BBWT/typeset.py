"""Optional typesetting with Tectonic, pypdf and ReportLab."""
import argparse
from io import BytesIO
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from pypdf import PdfReader, PdfWriter
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--cached',action='store_true',help="use only cached Tectonic packages")
args = parser.parse_args()
out = root / 'output' / 'pdf'
out.mkdir(parents=True,exist_ok=True)
with TemporaryDirectory() as temp:
    cmd = ['tectonic'] + (['--only-cached'] if args.cached else [])
    subprocess.run(cmd + ['--outdir',temp,'linear.tex'],cwd=root,check=True)
    src = PdfReader(Path(temp) / 'linear.pdf')
    pdf = PdfWriter(clone_from=src)
    n = len(pdf.pages)
    for i,page in enumerate(pdf.pages,1):
        buf = BytesIO()
        width,height = float(page.mediabox.width),float(page.mediabox.height)
        footer = canvas.Canvas(buf,pagesize=(width,height),invariant=True)
        footer.setStrokeColor(HexColor('#C2D3D7'))
        footer.setLineWidth(0.55)
        footer.line(74,49,width-74,49)
        footer.setFont('Helvetica-Bold',8)
        footer.setFillColor(HexColor('#366466'))
        footer.drawString(74,34,'BBWT REACHABILITY    /    RESEARCH DRAFT')
        footer.setFont('Helvetica',9)
        footer.drawRightString(width-74,34,f'{i}   /   {n}')
        footer.save()
        buf.seek(0)
        page.merge_page(PdfReader(buf).pages[0])
    pdf.write(out / 'linear.pdf')
