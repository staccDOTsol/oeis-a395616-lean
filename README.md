> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# oeis-a395616-lean

Standalone, zero-import Lean `4.37.1` certification that `a(n) > 0` for all
`n = 1..8` (`N = 2..256`) of `OEIS A395616`
(`google-deepmind/formal-conjectures#12839`: cyclic doubling permutations of
`Z/2^n`).

Author: `@staccoverflow`

## Theorem Summary (`OEISA395616.lean`)

`OEISA395616.lean` (`359L`, `16,214B`, `0` imports, `0` errors, `0` warnings,
`0` `set_option`, `0` `sorry`, `0` `native_decide`) certifies:

- `rot_doubling_ok`: cyclic rotation preserves the doubling condition
  `s[(i + 1) % N] in {(2 * s[i]) % N, (2 * s[i] + 1) % N}`.
- `singleCycle_go_sound`, `isSingleCycleBool_sound`: if `isSingleCycleBool s N = true`,
  then `iterAt s 0 N = 0` and `iterAt s 0 k != 0` for all `1 <= k < N` (so the
  orbit of `0` has exact minimal period `N`, forcing `s` to be a single `N`-cycle
  bijection on `Fin N`).
- `noZeroSteps_go`, `checkDoubling_of_range`, `checkDoublingRange_sound`:
  chunked verification lemmas eliminating any `maxRecDepth` increase for
  `n = 7` (`N = 128`) and `n = 8` (`N = 256`).
- `a395616_n1..a395616_n8`, `all_a395616_n1_to_n8`: exact kernel-verified
  single-cycle doubling permutation witnesses for ALL `n = 1..8`, each
  obtained from a single rotation of the FKM binary de Bruijn sequence (or its
  bitwise complement for `n = 7`).

All `15/15` exported theorems depend strictly on
`[propext, Classical.choice, Quot.sound]` or fewer (`noZeroSteps_go` and
`a395616_n1..a395616_n6` use only `[propext, Classical.choice]`).

## Honest Scope

The general conjecture `forall n >= 1, a(n) > 0` (`FC#12839`) remains open.
Empirically, a single rotation of the FKM binary de Bruijn sequence (original
or bitwise complement) yielded a single-cycle doubling permutation for every
`n = 1..13` tested.

## Reproducing

```bash
# Lean 4.37.1 proof (zero Mathlib, zero Std)
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false OEISA395616.lean

# Verify checksums
shasum -a 256 -c SHA256SUMS.txt
```

## License

MIT License (c) 2026 `@staccoverflow`.
