"""H5: the binarisation tax. M compartments, each a voter over K chiral events, each makes a
binary local decision; the global winner is the majority of local winners.

A binary local decision with slope s_loc keeps Fisher information s_loc^2 / (1 - G^2) = s_loc^2
(at eps = 0) out of the K events it consumed. In the Gaussian regime s_loc^2 <= (2/pi) K, so each
intermediate binarisation keeps at most 2/pi of the information. Prediction:
    S_hier = sqrt(2M/pi) * s_loc  ->  (2/pi) sqrt(MK),   vs  sqrt(2MK/pi) for one big voter.
Exact computation with binomials (K, M odd: no ties). Writes results/hier.log and .json.
"""
import json
from pathlib import Path

import numpy as np
from scipy.stats import binom

OUT = Path(__file__).resolve().parent / "results"


def voter_slope(n):
    """d/d eps [P(maj L) - P(maj D)] at eps = 0 for n fair coins, n odd: E|2l - n|."""
    k = np.arange(n + 1)
    return float(np.sum(binom.pmf(k, n, 0.5) * np.abs(2 * k - n)))


def main():
    L = ["Binarisation tax: S_hier / S_single  (prediction sqrt(2/pi) = %.4f)" % np.sqrt(2 / np.pi),
         f"{'K':>6} {'M':>6} {'S_hier':>10} {'S_single':>10} {'ratio':>8} {'(2/pi)sqrt(MK)':>15}"]
    out = []
    for K, M in [(1, 101), (11, 11), (101, 101), (1001, 101), (101, 1001), (2001, 2001)]:
        s_loc = voter_slope(K)                  # local slope of the L-win probability gap
        S_hier = voter_slope(M) * s_loc         # chain rule: global gap slope = voter'(0) * s_loc
        S_single = voter_slope(M * K)
        out.append(dict(K=K, M=M, S_hier=S_hier, S_single=S_single))
        L.append(f"{K:6d} {M:6d} {S_hier:10.4f} {S_single:10.4f} {S_hier / S_single:8.4f} "
                 f"{2 / np.pi * np.sqrt(M * K):15.4f}")
    L.append("K = 1: a single event per compartment is already binary, so there is no tax (ratio 1).")
    L.append("Each further binary stage multiplies the efficiency by <= sqrt(2/pi) (Gaussian regime).")
    (OUT / "hier.json").write_text(json.dumps(out, indent=1))
    (OUT / "hier.log").write_text("\n".join(L) + "\n")
    print("\n".join(L))


if __name__ == "__main__":
    main()
