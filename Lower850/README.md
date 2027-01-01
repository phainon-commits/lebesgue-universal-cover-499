# A lower bound for Lebesgue's universal covering constant

For convex universal covers allowing all plane isometries, the computer-assisted bound is
$\Lambda\ge 60445512758990871/2^{56}>0.83885000000381$.
The [argument](area/LOWER.zh.md), [large translations](frame/STRONG66.zh.md),
[independent arithmetic](area/SECOND.zh.md) and [counts](说明.zh.md) describe the proof.
The full verification uses Python and integer C arithmetic. Its geometric and computational
hypotheses have only partly been formalized in Lean.

The source tree omits the H8C file and 55 patch streams.
Download [the complete ZIP](https://github.com/phainon-commits/lebesgue-universal-cover-499/releases/download/bounds-2027-01-01/lebesgue-lower-0838850.zip).
Check the ZIP's SHA-256 against the release notes, extract it into a **new, empty directory**,
and run from the extracted root on x86-64 Linux with Python 3.11+ and Clang in PATH.
Allow at least 24 GiB of free disk space for extraction and temporary files.

```sh
sha256sum --strict -c SHA256SUMS.txt
sha256sum --strict -c RECEIPTS.sha256
python3 -B -I -S -W error -X utf8 -u run_linux.py
```

The launcher sets per-process limits (3 GiB address space, four CPU hours),
rebuilds four libraries with Clang integer traps, recomputes all 19 stages
from the original streams without a cache and runs the accounting controls.
Look for `LOWER PASS` and one new `checked-*.json`. To request a stop,
create the signal file named at startup. The verifier checks it at checkpoints.
The historical Windows Job checks still apply to Windows callers of `replay.py`.

## 公开版说明

解压完整 ZIP 后在 Linux 下执行以上三条命令。代码仓库中的精简目录本身缺少 56 份大数据。
两条算术路线从同一棵原树出发，逐项核验 55 组和 361,026 行补证。
[中文导读](说明.zh.md)列出严格不等式的由来，以及每类计算所用的几何论证。
本包附带的历史收据仅记录以前的 Windows 运行。Linux 复算必须生成新收据。

The original manifests and Windows receipt are under [history](history/).
Their paths refer to the pre-publication edition. Of 124 input hashes,
120 are unchanged, including all 56 data files, the four C sources, the
fixed-point header and the complete verification logic in `replay.py`.
This page replaces local setup paths. The guard also accepts bounded Linux
processes. The historical compiler record now shows a basename and the
corresponding field in `evidence/accepted66.json` points to its updated hash.
The separate Chinese guide was updated for Linux. `edition215.json`,
`reconciliation.json` and `totals194.json` describe the prior edition,
so their receipt and manifest names refer to the files under `history/`.

The H8C-1 source is [Correia's deposit](https://doi.org/10.5281/zenodo.25618485).
See the included [Blanco Gómez](lower/LICENSE-Blanco-Gomez.txt)
and [Correia](lower/LICENSE-Correia.txt) notices.
