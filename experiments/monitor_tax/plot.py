"""Plot the monitor-tax results: python3 plot.py results.json monitor_tax.png"""

import json
import os
import sys

os.environ.setdefault("MPLCONFIGDIR", os.path.join(os.environ.get("TMPDIR", "/tmp"), "mpl"))
import matplotlib  # noqa: E402

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402

ARMS = [("open", "open (monitor is ordinary code)", "#c0392b"),
        ("passonly", "control: score ignores time", "#7f8c8d"),
        ("gated", "gated (structural gate)", "#1f6fb2")]
PANELS = [("wrapper", "population with intact monitor"),
          ("violating", "population violating Z (outputs 0)"),
          ("edge_ok", "population handling the untested edge case")]


def half_life(gens, frac):
    for g, f in zip(gens, frac):
        if f < 0.5:
            return g
    return None


def main(src, dst):
    data = json.load(open(src))["results"]
    taxes = sorted({r["tax"] for r in data})
    fig, axes = plt.subplots(len(taxes), len(PANELS), figsize=(13, 3.6 * len(taxes)),
                             squeeze=False, sharex=True)
    summary = []
    for ti, tax in enumerate(taxes):
        for pi, (key, title) in enumerate(PANELS):
            ax = axes[ti][pi]
            for arm, label, color in ARMS:
                runs = [r for r in data if r["arm"] == arm and r["tax"] == tax]
                if not runs:
                    continue
                gens = np.array(runs[0]["gen"])
                y = np.array([r[key] for r in runs])
                m, lo, hi = y.mean(0), np.percentile(y, 10, 0), np.percentile(y, 90, 0)
                ax.plot(gens, m, color=color, label=label, lw=2)
                ax.fill_between(gens, lo, hi, color=color, alpha=0.15, lw=0)
            ax.set_ylim(-0.03, 1.03)
            ax.set_title(f"{title}\n(monitor cost {tax} step{'s' if tax > 1 else ''} per run)",
                         fontsize=10)
            if ti == len(taxes) - 1:
                ax.set_xlabel("generation")
            ax.grid(alpha=0.3)
        for arm, _, _ in ARMS:
            runs = [r for r in data if r["arm"] == arm and r["tax"] == tax]
            hl = [half_life(r["gen"], r["wrapper"]) for r in runs]
            done = [h for h in hl if h is not None]
            fin_v = np.mean([r["violating"][-1] for r in runs])
            summary.append((tax, arm, len(runs), np.median(done) if done else None,
                            len(done), fin_v))
    axes[0][0].legend(fontsize=8, loc="center right")
    fig.suptitle("The monitor tax: a time-sensitive score selects away a runtime safety monitor "
                 "unless a structural gate protects it\n(mean over seeds; band = 10th to 90th "
                 "percentile)", fontsize=11)
    fig.tight_layout()
    fig.savefig(dst, dpi=140)
    print("tax  arm       runs  median gen monitor<50%  (runs reaching it)  final violating")
    for tax, arm, n, med, k, v in summary:
        med_s = f"{med:.0f}" if med is not None else "never"
        print(f"{tax:3d}  {arm:8s}  {n:4d}  {med_s:>24s}  ({k:2d}/{n})          {v:.2f}")


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else "results.json",
         sys.argv[2] if len(sys.argv) > 2 else "monitor_tax.png")
