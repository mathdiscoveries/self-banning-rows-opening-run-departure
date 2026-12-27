# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact computation of every verified number and table in the manuscript. | Sections 3, 4, 6, 7 | 4 s |
| `paper/figures/make_figures.py` | Generate the three figures for Draft 1 of self-banning-rows-opening-run-departure. | not named in the text | 5 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for hermetic `compute.py` scripts. | not named in the text | used by `compute.py` |
| `paper/verify_right_path.py` | Standalone, zero-float, fail-closed exact verifier for the sharp 5th-symbol predecessor-frontier extinction depth theorem: for every n = 12k (k >= 3), the earliest empty generation is EXACTLY N(n) = n(3n + 7)/4 = 3k(36k + 7). | Section 6 | not run for this page |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output, with the records that are named below. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib.

## Records that are not here as they were

A program below also reads records of how the paper was made. We do not publish them as they are. The program was run with them, ended without an error and gave its recorded output; with the files of this folder alone it stops where it reads them.

- `compute.py` reads `lean-snapshot/SelfBanningRowsOpeningRunDeparture/receipt.json`, of which the copy here differs, see Checksums
- `compute.py` reads `lean-snapshot/SelfBanningRowsOpeningRunDeparture/fidelity.json`, not in this folder

These files belong to the edition 2026-12-26-v9 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `lean-snapshot/SelfBanningRowsOpeningRunDeparture/receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `af7c4cfaeb1dd3e0796ba230e2fda5713c4c0c323ba88fed8c0335f5fcfdc295`; of this copy: `d86015bfdf8a2e0fb469b2734cce0a4aec5bc67fcfe990870a9fe27ee8e338e7`.
- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `fcd7b01be5590878d9ddcedd69754a943871c6deb18b377ace0d3a6213592680`; of this copy: `ee095f6f6323922aa4625e501b0ea9499709e12477ce960d613c53cb227e6867`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
- `receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `d3a41ef5d301e072a4d038c328095ab2710838ca62d1abefaca7824b37e52077`; of this copy: `d86015bfdf8a2e0fb469b2734cce0a4aec5bc67fcfe990870a9fe27ee8e338e7`.
