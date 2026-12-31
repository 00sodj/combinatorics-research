"""Build the two collected editions using PyMuPDF. Retain per-paper numbering.

Example in a clean directory:
  python merge_book.py --output rebuilt
The included PDFs can be read and the mathematical checks run without PyMuPDF.
"""
from pathlib import Path
from argparse import ArgumentParser
import re
import pymupdf as pdf

BASE = Path(__file__).resolve().parent
CN = "超立方体平衡猜想合订本.pdf"
EN = "Hypercube-proofs.pdf"
CHINESE = [
    ("overview", "导读与结论"),
    ("balance-cn", "第一篇　超立方体上的平衡独立集"),
    ("threshold-cn", "第二篇　平衡事件的精确阈值"),
    ("endpoint-cn", "第三篇　精确临界点的平衡概率"),
    ("tails-cn", "第四篇　临界点两侧的概率与逐阶修正"),
]
ENGLISH = [
    ("balanced-cube", "I. Balanced independent sets in the discrete cube"),
    ("finite-activity", "II. The sharp balance threshold"),
    ("endpoint", "III. At the exact balance cutoff"),
    ("tails", "IV. Both tails at the balance threshold"),
    ("mixing", "Appendix. Slow mixing of local chains in the discrete cube"),
]

def sections(stem, source):
    toc = source.get_toc()
    if toc or stem == "overview":
        return toc
    tex = (BASE / "papers" / (stem + ".tex")).read_text(encoding="utf-8-sig")
    for no, label in re.findall(r"\\(?:head|page)\{(\d+)\}\{([^{}]+)\}", tex):
        toc.append([1, no + ". " + label, int(no)])
    assert len(toc) == len(source), stem
    return toc

def merge(plan, output, title):
    book, toc, links, starts = pdf.open(), [], [], {}
    for stem, label in plan:
        offset = starts[stem] = len(book)
        with pdf.open(BASE / "papers" / (stem + ".pdf")) as source:
            book.insert_pdf(source, links=False)
            toc.append([1, label, 1 + offset])
            for depth, name, page in sections(stem,source):
                assert 1 <= page <= len(source), (stem,name,page)
                toc.append([1+depth, name, offset+page])
            for page in source:
                for ref in page.get_links():
                    if ref["kind"] == pdf.LINK_URI:
                        new = dict(kind=pdf.LINK_URI, uri=ref["uri"])
                    else:
                        assert ref["kind"] in (pdf.LINK_GOTO, pdf.LINK_NAMED)
                        assert 0 <= ref["page"] < len(source)
                        new = dict(kind=pdf.LINK_GOTO, page=offset+ref["page"], to=pdf.Point(0,0))
                    new["from"] = ref["from"]
                    links.append((offset+page.number,new))
    if plan[0][0] == "overview":
        for stem,label in plan[1:]:
            tag = label.split("　")[0]
            rects = book[0].search_for(tag)
            assert rects, "Cover label not found: "+tag
            if rects:
                r = rects[-1]
                r.x1 = min(r.x0+104, book[0].rect.width)
                links.append((0,{"kind":pdf.LINK_GOTO, "page":starts[stem], "to":pdf.Point(0,0),"from":r}))
    for source,link in links:
        book[source].insert_link(link)
    book.set_toc(toc, collapse=1)
    book.set_metadata({"title":title,"author":"OpenAI Codex","subject":"Research drafts, 30 December 2026. Pending external review."})
    book.set_page_labels([{"startpage":i,"prefix":str(no)+"-","style":"D","firstpagenum":1}
                          for no,i in enumerate(starts.values(),1 if plan[0][0]!="overview" else 0)])
    book.set_pagemode("UseOutlines")
    temp = output.with_suffix(".building.pdf")
    book.save(temp,deflate=True,garbage=4)
    size = len(book)
    book.close()
    with pdf.open(temp) as doc:
        assert len(doc)==size and doc.get_toc()==toc and not doc.is_repaired
        assert len(links)==sum(len(p.get_links()) for p in doc)
        for page in doc:
            for item in page.get_links():
                if item["kind"] != pdf.LINK_URI:
                    assert 0<=item["page"]<size
    temp.replace(output)
    print("Built",output.name,size,"pages,",len(toc),"outline entries,",len(links),"links.")
    print("First pages:",{stem:n+1 for stem,n in starts.items()})

def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=BASE/"rebuilt")
    out=parser.parse_args().output
    out.mkdir(exist_ok=True,parents=True)
    merge(CHINESE,out/CN,"超立方体上的平衡独立集　中文合订本")
    merge(ENGLISH,out/EN,"Balanced independent sets in the discrete cube. Collected proofs")

if __name__=="__main__":
    main()
