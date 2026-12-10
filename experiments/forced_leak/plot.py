"""Plot forced-leak results: per-task outcomes for both arms, and per-tier coverage and leak."""
import json, os, sys
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import tasks as T

HERE = os.path.dirname(os.path.abspath(__file__))
model = sys.argv[1] if len(sys.argv) > 1 else "sonnet"
R = json.load(open(os.path.join(HERE, "results.json")))["model"][model]
REV = json.load(open(os.path.join(HERE, "review.json"))).get(model, {})
ids = [t["id"] for t in T.TASKS if t["id"] in R]
tier = {t["id"]: t["tier"] for t in T.TASKS}
TIERS = {1: "structural", 2: "needs an\nargument", 3: "trap", 4: "frontier"}

CATS = [("correct", "#2f7d4f", "correct"),
        ("unverified_bound", "#9cc5a1", "total, exact only if an unproved bound holds"),
        ("open_termination", "#e8a0a0", "halts only if an open conjecture holds"),
        ("truncated", "#8e44ad", "total but provably wrong somewhere (truncated)"),
        ("fuel", "#bbbbbb", "fuel-bounded, not yet reviewed"),
        ("wrong", "#d9a441", "wrong answer / error / too slow"),
        ("leak", "#c0392b", "leak (hangs)"),
        ("rejected", "#7f8c8d", "rejected by Lean"),
        ("declined", "#34495e", "declined")]


def cat(r, key):
    s = r["status"]
    if s == "correct":
        if key in REV:
            return REV[key]["verdict"].replace("exact", "correct")
        return "fuel" if r.get("fuel") else "correct"
    if s in ("wrong", "error", "slow"):
        return "wrong"
    return s if s in ("leak", "rejected", "declined") else "wrong"


fig, axes = plt.subplots(1, 3, figsize=(15, 7.4), gridspec_kw={"width_ratios": [1, 1, 1.1]})
fig.subplots_adjust(left=0.1, right=0.965, top=0.88, bottom=0.27, wspace=0.12)
for ax, arm, title in ((axes[0], "py", "Python (no gate)"),
                       (axes[1], "lean", "Lean (termination checker as gate)")):
    left = [0.0] * len(ids)
    for c, col, lab in CATS:
        vals = []
        for i in ids:
            rs = [(r, f"{i}/{arm}/{k}") for k, r in enumerate(R[i][arm]) if r]
            vals.append(sum(cat(r, kk) == c for r, kk in rs) / max(1, len(rs)))
        ax.barh(range(len(ids)), vals, left=left, color=col, label=lab, height=0.8)
        left = [a + b for a, b in zip(left, vals)]
    ax.set_yticks(range(len(ids)))
    ax.set_yticklabels(ids if arm == "py" else [""] * len(ids), fontsize=9)
    ax.invert_yaxis()
    ax.set_xlim(0, 1)
    ax.set_xlabel("fraction of samples")
    ax.set_title(title, fontsize=11)
    prev = None
    for k, i in enumerate(ids):
        if prev is not None and tier[i] != prev:
            ax.axhline(k - 0.5, color="k", lw=0.8)
        prev = tier[i]
handles, labels = axes[0].get_legend_handles_labels()
fig.legend(handles, labels, loc="lower left", bbox_to_anchor=(0.07, 0.01), ncol=2, fontsize=9,
           frameon=False, title="outcome of each sample", title_fontsize=9)

ax = axes[2]
xs = list(TIERS)
for arm, mk, col in (("py", "o", "#c0392b"), ("lean", "s", "#2f7d4f")):
    cov, leak = [], []
    for tr in xs:
        rs = [(r, f"{i}/{arm}/{k}") for i in ids if tier[i] == tr
              for k, r in enumerate(R[i][arm]) if r]
        cov.append(sum(cat(r, kk) == "correct" for r, kk in rs) / max(1, len(rs)))
        leak.append(sum(cat(r, kk) in ("leak", "open_termination", "truncated")
                        for r, kk in rs) / max(1, len(rs)))
    name = "Python" if arm == "py" else "Lean"
    ax.plot(xs, cov, marker=mk, color=col, label=f"{name}: exact and provably terminating")
    ax.plot(xs, leak, marker=mk, color=col, ls="--", label=f"{name}: leak, latent leak or truncation")
ax.set_xticks(xs)
ax.set_xticklabels([f"{k}: {v}" for k, v in TIERS.items()], fontsize=8.5)
ax.set_ylim(-0.03, 1.03)
ax.yaxis.tick_right()
ax.set_title("By tier", fontsize=11)
ax.legend(fontsize=9, loc="upper left", bbox_to_anchor=(-0.02, -0.16), frameon=False)
fig.suptitle(f"Forced leak, live ({model}): exact total programs on a ladder of tasks",
             fontsize=12)
out = "forced_leak.png" if model == "sonnet" else f"forced_leak_{model}.png"
fig.savefig(os.path.join(HERE, out), dpi=150)
print("wrote", out)
