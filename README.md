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

- **W. Goddard and H. Xu**, *"The S-packing chromatic number of a graph"* (`https://doi.org/10.7151/dmgt.1642`) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Definition of S-packing colouring, density bound on the infinite path, and characterization of...

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review are performed through the Palomar submission pipeline.
