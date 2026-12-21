"""English versions of the Turkish-labelled figures (for the paper).

Each run script draws its figure once, in Turkish. For the English version it calls
`translate(fig, PAIRS)` before saving: every text artist (titles, axis labels, tick labels, legend
entries, annotations) gets the substring replacements below, longest phrases first.
"""
from __future__ import annotations

from matplotlib.text import Text
from functools import partial

from matplotlib.ticker import FixedFormatter, FuncFormatter

PAIRS = [
    # names first (generic pairs below must not touch them)
    ("CPL, alacakaranlık gökyüzü", "CPL, twilight sky"),
    ("CPL, yıldız oluşum bölgesi", "CPL, star-forming region"),
    ("Kiral kalsit yüzü (adsorpsiyon)", "chiral calcite face (adsorption)"),
    ("Manyetit CISS (kristallenme)", "magnetite CISS (crystallization)"),
    ("Meteoritik izovalin", "meteoritic isovaline"),
    ("β elektronları (Vester–Ulbricht)", "β electrons (Vester–Ulbricht)"),
    # aggregation
    ("KN 1985 kimyası (sürekli üretim)", "KN 1985 chemistry (continuous production)"),
    ("oylama (çoğunluk, karışma)", "vote (majority, mixing)"),
    ("yarış (işarete kör kazanan)", "race (sign-blind winner)"),
    ("bağımsız karar alanı sayısı K", "number of independent decision domains K"),
    ("Alanlar nasıl birleşiyor (alan başına", "How domains combine (per domain"),
    ("gereken dinleme süresi τ (yıl)", "required listening time τ (yr)"),
    ("Karar donmadan ne kadar beklemeli", "How long before the decision freezes"),
    ("karar alanının boyu ξ (m)", "decision-domain size ξ (m)"),
    ("Karar alanı ne kadar büyük olmalı", "How large the domain must be"),
    ("etkin taşınım katsayısı D (m²/s)", "effective transport coefficient D (m²/s)"),
    ("moleküler\ndifüzyon", "molecular\ndiffusion"),
    ("(Lean olay tabanı)", "(Lean event floor)"),
    ("renkler ortadaki panelle aynı", "colours as in the middle panel"),
    ("rasemleşme", "racemization"),
    ("10³ yıl", "10³ yr"),
    ("10⁵ yıl", "10⁵ yr"),
    # rival
    ("ortak rakip yok", "no shared rival"),
    ("ortak rakip", "shared rival"),
    ("rakip yok", "no rival"),
    ("dinlenen olay sayısı × ε²", "events heard × ε²"),
    ("alan içi seçim P(L) − P(D)", "selection in one domain, P(L) − P(D)"),
    ("Kalıcı rakip dinlemeyi doyuruyor", "A persistent rival saturates listening"),
    ("oylayan karar alanı sayısı K", "number of voting domains K"),
    ("Ortak rakip oylamayı da durduruyor", "A shared rival stops the vote too"),
    ("her alanda yerel rakip", "local rival in every domain:"),
    ("etkilediği olay başına yanlılık x", "bias per affected event, x"),
    ("Bilinen kiral etkiler PV'den kaç kat büyük", "Known chiral influences against PV"),
    ("ortalanır (yerel / zamanla değişen işaret)", "averages out (local or time-varying sign)"),
    ("ortalanmaz (ortak işaret)", "does not average (shared sign)"),
    ("PV'nin kendi işareti", "PV's own sign"),
    ("küresel seçim", "global selection"),
    # memcost
    ("denge sınırı 2√Var₀(c)", "equilibrium bound 2√Var₀(c)"),
    ("üretilen entropi Σ_t  (k_B)", "entropy produced Σ_t  (k_B)"),
    ("seçim eğimi |dδ/dε|", "selection slope |dδ/dε|"),
    ("Hafıza dissipasyonla büyüyor", "Memory grows with dissipation"),
    ("noktalı: varsayım", "dotted: conjecture"),
    ("rastgele ağlar (her biri en kötü t)", "random networks (worst t of each)"),
    ("molekül + sayaç hafızası", "molecule + counter memory"),
    ("varsayım sınırı (oran = 1)", "conjectured bound (ratio = 1)"),
    ("(dengenin ötesi)", "(beyond equilibrium)"),
    ("Dengenin ötesindeki seçim ≤ dissipasyon", "Selection beyond equilibrium ≤ dissipation"),
    ("karşı örnek araması, en kötü oran", "adversarial search, worst ratio"),
    ("sayaç", "counter"),
    # entropic
    ("J = 0 (bağımsız)", "J = 0 (independent)"),
    ("J = 1.5 (iki kararlı)", "J = 1.5 (bistable)"),
    ("Dengede seçim", "Selection at equilibrium"),
    ("Lean olay tabanı / harcanan olay", "Lean event floor / events spent"),
    ("Lean tabanı", "Lean floor"),
    ("Olay verimi", "Event efficiency"),
    ("Entropi verimi", "Entropy efficiency"),
    ("kümedeki molekül sayısı m", "molecules per cluster, m"),
]


def _tr(s: str, pairs) -> str:
    for a, b in pairs:
        s = s.replace(a, b)
    return s


def translate(fig, pairs=PAIRS) -> None:
    for t in fig.findobj(Text):
        s = t.get_text()
        if s:
            new = _tr(s, pairs)
            if new != s:
                t.set_text(new)
    # fixed tick labels are regenerated from their formatter at every draw
    for ax in fig.axes:
        for axis in (ax.xaxis, ax.yaxis):
            fmt = axis.get_major_formatter()
            if isinstance(fmt, FixedFormatter):
                fmt.seq = [_tr(str(s), pairs) for s in fmt.seq]
            elif isinstance(fmt, FuncFormatter) and isinstance(fmt.func, partial) \
                    and fmt.func.args and isinstance(fmt.func.args[0], dict):
                # Axis.set_ticks(..., labels) stores the labels in a dict (matplotlib >= 3.5)
                d = fmt.func.args[0]
                fmt.func = partial(fmt.func.func, {k: _tr(str(v), pairs) for k, v in d.items()})


def leftover_turkish(fig) -> list[str]:
    """Texts that still contain Turkish letters (for checking)."""
    tr = set("çğıöşüÇĞİÖŞÜ")
    return [t.get_text() for t in fig.findobj(Text) if set(t.get_text()) & tr]
