"""Draw all four extension boards. Recount the increasing triples shown."""
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parents[1] / "missing-ninth"
GOLD, INK, PAPER = "#e7c589", "#0f0d0a", "#fff2d3"
METAL, DIM = "#987746", "#665236"
SERIF, SANS, MONO = "Cormorant Garamond", "DM Sans", "DM Mono"


def draw():
    # The first figure supplies the common frame and the Assayer's seal.
    base = (HERE / "Missing-Ninth.svg").read_text()
    frame = base[:base.index('<title id=')] + (
        '<title id="title">The four extensions</title>'
        '<desc id="desc">Score by the number of ways to choose three points in '
        'different rows and columns. The gold point is new.</desc>'
    ) + base[base.index("<defs>"):base.index('<path d="M90 1148')]
    out = [frame.replace("MUB7  /  GRAPH THEORY", "MUB7  /  THE MISSING NINTH")]
    add = out.append

    def label(x, y, text, size, font=SANS, fill=PAPER, weight=400, anchor="middle"):
        add(f'<text x="{x}" y="{y}" text-anchor="{anchor}" fill="{fill}" '
            f'font-family="{font}" font-size="{size}" font-weight="{weight}">{text}</text>')

    def rule(y):
        add(f'<path d="M90 {y} H1710" stroke="{METAL}" stroke-width="2"/>')
        add(f'<path d="M900 {y-7} l7 7 -7 7 -7 -7Z" fill="{GOLD}"/>')

    label(900, 317, "The four extensions", 166, SERIF, PAPER, 700)
    label(900, 406, "Add the gold point to an optimal eight-point board.", 57, SANS, GOLD)
    label(900, 476, "Count triples that use three different rows and three different columns.", 43)
    for x in (485, 900, 1315):
        add(f'<path d="M{x} 560 V1080" stroke="{DIM}" stroke-width="2"/>')
    configs = [(2, 2, "Join both", 6), (2, 3, "Row only", 10),
               (3, 2, "Column only", 10), (3, 3, "Join neither", 18)]
    for i, (row, col, name, total) in enumerate(configs):
        pts = [divmod(j, 3) for j in range(8)] + [(row, col)]
        hits = [s for s in combinations(range(9), 3)
                if all(len({pts[j][a] for j in s}) == 3 for a in (0, 1))]
        if len(hits) != total or sum(8 not in s for s in hits) != 4:
            raise ValueError((name, hits))
        cx = 278 + 415*i
        label(cx, 599, name, 49, SERIF, GOLD, 700)
        coords = [(cx+92*c-46*col, 807+92*r-46*row) for r,c in pts]
        for axis in (0, 1):
            for k in range(3):
                line = [p for p,q in zip(coords, pts) if q[axis] == k]
                x,y = line[0]
                u,v = line[-1]
                paint = GOLD if line[-1] == coords[-1] else METAL
                add(f'<path d="M{x} {y} L{u} {v}" stroke="{paint}" stroke-width="4"/>')
        if i:
            add(f'<circle cx="{cx+184-46*col}" cy="{807+184-46*row}" r="26" '
                f'fill="none" stroke="{METAL}" stroke-width="2" stroke-dasharray="5 6"/>')
        for j,(x,y) in enumerate(coords, start=1):
            fill,stroke = ("url(#lit)", GOLD) if j == 9 else (INK, METAL)
            add(f'<circle cx="{x}" cy="{y}" r="29" fill="{fill}" stroke="{stroke}" stroke-width="3"/>')
            if j == 9:
                add(f'<circle cx="{x}" cy="{y}" r="36" fill="none" stroke="{GOLD}" stroke-width="2"/>')
            label(x, y+11, j, 32, SANS, INK if j == 9 else PAPER, 700)
        label(cx, 1090, total, 111, SERIF, PAPER if i else GOLD, 700)
    rule(1140)
    label(900, 1235, "Only one placement scores six.", 83, SERIF, PAPER, 700)
    label(900, 1315, "No legal nine-point board scores 7, 8 or 9.", 47, SANS, GOLD)
    rule(1365)
    label(90, 1446, "Yang et al.  /  2612.23626v2  /  (b)–(e), strict (g)", 31, MONO, GOLD, 400, "start")
    label(1710, 1446, "@misopogonos", 33, MONO, GOLD, 400, "end")
    return "\n".join(out) + "\n</svg>\n"


if __name__ == "__main__":
    print(draw(), end="")
