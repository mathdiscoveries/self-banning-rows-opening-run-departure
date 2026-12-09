# Self-banning rows (OEIS A398589): the periodic part replays the opening run n, n+1, ... for exactly 2, 3 or 4 terms, according as n is odd, even but not divisible by 3, or divisible by 6 (all n >= 3 except n = 12)

Pure core Lean 4 (zero Mathlib imports) formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/self-banning-rows-opening-run-departure
- **Repository:** https://github.com/mathdiscoveries/self-banning-rows-opening-run-departure
- **License:** Apache-2.0

## Build and Check

```bash
lake build
```

## Prior Work and Antecedents

- **J. B. Weinstein**, *"Self-banning irregular triangle"* (`https://oeis.org/A398589`) — Originating OEIS entry (A398589, rev. 33, Sep 27 2026; read in full) posing the self-banning triangle and supplying the definition of row n formalized as IsSelfBanningRow and selfBanningRow, noting pure periodicity for rows 0-2 and row 3 preperiod 47 and period 32.
- **J. Shallit**, *"Least non-divisor of n"* (`https://oeis.org/A007978`) — OEIS entry (A007978, rev. 67, Oct 19 2026; read in full) supplying the least positive non-divisor function m(n) formalized as leastNonDivisor in departure_eq_min_leastNonDivisor and expectedDeparture_eq_min_leastNonDivisor.
- **W. Goddard and H. Xu**, *"The S-packing chromatic number of a graph"* (`https://doi.org/10.7151/dmgt.1642`) — Related graph-colouring context discussed in Section 6 of the companion paper (read in full): shifting v >= n to colour v - n + 1 views row n as a greedy first-fit S_n-packing colouring on the one-way infinite path for S_n = (n, n+1, ...). S-packing colouring, density bounds, and chi_S(P_inf) <= 3 are not defined or used in this Lean formalization.
- Prior independent Lean 4 formalizations: `https://github.com/levzzz5154/open-problems-lean` (module `SelfBanning`, commit `5fac952e5e`) and `https://github.com/the-omega-institute/trureturing/pull/11864` (eventual periodicity of every A398589 row); see `formalization.yaml` `related_formalizations`.

## Provenance and Review Status

Generated and checked by AI systems. Local Lean 4 kernel build, axiom-check (`SelfBanningRowsOpeningRunDeparture/Verify.lean`, 320 public theorems and lemmas), and local specification-comparison results are recorded in `SelfBanningRowsOpeningRunDeparture/receipt.json`. An earlier version of this package was registered in the Palomar Registry; independent external mechanical re-checking by Palomar Comparator and automated editorial review of this updated revision take place in the Palomar submission pipeline upon re-submission (no external Palomar Comparator execution receipt covering this revision is pinned in this repository). No human mathematician has yet refereed the proof.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `source_sha256` records reader-copy edits, and `dossier_sha256` records Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts are reissued on each recertification, so their digests can differ from the printed ones.
