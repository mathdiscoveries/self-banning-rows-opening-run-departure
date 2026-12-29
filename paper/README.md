# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact computation of every verified number and table in the manuscript. | Sections 3, 4, 6, 7 | 68 s |
| `paper/figures/make_figures.py` | Generate the three figures of the paper on self-banning rows (OEIS A398589). | not named in the text | 331 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |
| `paper/verify_right_path.py` | Checker of the right path and of the last group for first-merge optimality: for n = 12k (k >= 3) the two backward paths first meet after exactly N(n) = n(3n + 7)/4 = 3k(36k + 7) steps. | Section 6 | 21 s |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
The timed runs used Python 3.11.15.
The Python import scan found matplotlib.

`figures/make_figures.py` looks for the Lean files in a folder `lean`. Before you start it, run `ln -s . lean` in the main folder of this repository.

## Copies with changes

Programs supplied with changes:

- `compute.py`: a copy; comments say what `pure_proj_word_fast` checks: two equal blocks, not the least period; no line of code differs. SHA-256 of the original: `18a2cf5cf0e1af2c4f3151afe119034b463942debae127f19d99899cffdbc3b9`; of this copy: `bfb06c9cd8fe1c1d55180d96b2afd50a513fad231e64f74cc24087ea7ec43fe3`.
- `figures/make_figures.py`: a copy; the opening comment says that the PDFs show the pictures smaller; no line of code differs. SHA-256 of the original: `c68bd4f06bd4d7157a6915f552cd1f84183328a4547e15ac1eafc062a018741d`; of this copy: `7fd0b058de04c07adaaaee768bc2c8cd5b70de22eefa8dfbf860290a21d90aa1`.

These files belong to the edition 2026-12-28-v10 of the paper.

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `lean-snapshot/SelfBanningRowsOpeningRunDeparture/receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `388480be80014f5a031c917c9639ecb6ecaa503e1ef66ddc0a15dfbaf5adc2a5`; of this copy: `d86015bfdf8a2e0fb469b2734cce0a4aec5bc67fcfe990870a9fe27ee8e338e7`.
- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `44321024447a2124f664a74af56f3573ccacafaad381903d9b4dd9913796910d`; of this copy: `def5d86e4dbc339504d4e5061db7028b2d204f9bd778cd0d01fde503cffd9ded`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
- `receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `a19afa2d00b296f6bb0f2f203bfe877ecfceadfd47897dc607f75bc7e3fce05e`; of this copy: `d86015bfdf8a2e0fb469b2734cce0a4aec5bc67fcfe990870a9fe27ee8e338e7`.
