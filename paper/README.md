# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact computation of every verified number and table in the manuscript. | Sections 3, 4, 6, 7 | 4 s |
| `paper/figures/make_figures.py` | Generate the three figures for Draft 1 of self-banning-rows-opening-run-departure. | not named in the text | 5 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for hermetic `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output, with the records that are named below. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib.

## Records that are not here as they were

A program below also reads records of how the paper was made. We do not publish them as they are. The program was run with them, ended without an error and gave its recorded output; with the files of this folder alone it stops where it reads them.

- `compute.py` reads `lean-snapshot/SelfBanningRowsOpeningRunDeparture/receipt.json`, of which the copy here differs, see Checksums
- `compute.py` reads `lean-snapshot/SelfBanningRowsOpeningRunDeparture/fidelity.json`, not in this folder

These files belong to the edition 2026-12-21-v8 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `lean-snapshot/SelfBanningRowsOpeningRunDeparture/receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `af7c4cfaeb1dd3e0796ba230e2fda5713c4c0c323ba88fed8c0335f5fcfdc295`; of this copy: `d86015bfdf8a2e0fb469b2734cce0a4aec5bc67fcfe990870a9fe27ee8e338e7`.
- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `c7955196bfdf2fe0e63e1aeab9b5d14e0f7727f2613aea7870da99f3d2a001c3`; of this copy: `fb22537e05b81deaf78c9532b9b60392b8c65d9e81e86e8e954eca421abc1cb1`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
- `receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `17d20dfa61fb5bb76709395a40b8b5a3d3a733b7a5ccd3fa2f5bb40b0dafe963`; of this copy: `d86015bfdf8a2e0fb469b2734cce0a4aec5bc67fcfe990870a9fe27ee8e338e7`.
