# mathoverflow-512531

Lean 4 formalization resolving [MathOverflow question 512531](https://mathoverflow.net/questions/512531) (Tuong Le, 2026) on the numerical semigroup `S_va(X, L) = {0} union {m >= 1 : L^m is very ample}` of an ample invertible sheaf `L` on an integral projective scheme `X` over a field `k`.

## Main results

- **Scheme-theoretic universal realization over every field** (`isNumericalSemigroup_veryAmpleSemigroup`, `exists_pinchedCurve_simultaneous_realization`, `realizable_veryAmpleSemigroup_iff`, `realizable_simultaneous_semigroup_iff`, `realizable_base_field_independent`): proves in full universe polymorphism over every field `k` (arbitrary characteristic, finite or infinite) that a subset `S` of `N` arises as `S_va(X, L)` for an ample invertible sheaf `L` on an integral proper `k`-scheme `X` if and only if `S` is a numerical semigroup, realizing every numerical semigroup simultaneously as both the very ample and the globally generated semigroup on a one-dimensional pinched rational monomial curve constructed from an explicit Apery-pinch mixed-radix generating set.
- **Segre intersection, two-chart monomial curves, and low-degree separation** (`veryAmpleSemigroup_projectiveSpace`, `veryAmpleSemigroup_fiberProduct_eq_inter`, `veryAmpleSemigroup_spec_finite_eq_univ`, `exists_pinchedCurve_family`, `cuspidalQuartic_degree_one_semigroups`, `cuspidalQuartic_positivity_separation`, `minimal_simultaneous_two_five`): establishes `S_va(P^n_k, O(1)) = S_va(Spec A, L) = N`, the fiber-product intersection law `S_va(X_1 x_k X_2, L_1 boxtimes L_2) = S_va(X_1, L_1) inter S_va(X_2, L_2)`, exact global-generation and very-ampleness criteria for all two-chart pinched rational monomial curves `X_k(S_1, S_2)`, and sharp low-degree witnesses for `<2, 5>` both separating and equating global generation and very ampleness.
- **Normal projective toric dichotomy and terminal lattice simplices** (`isVeryAmpleDilate_mono`, `isVeryAmpleDilate_of_ge`, `polytopeVeryAmpleSemigroup_eq_univ_of_isSmooth`, `polytopeVeryAmpleSemigroup_terminalLatticeSimplex`, `realizable_normalToricSemigroup_dim_iff`, `realizable_normalToricSemigroup_iff`, `normal_vs_nonnormal_toric_dichotomy`): proves that every rational lattice polytope in dimension `d` has an ordinary very ample semigroup `{0} union Z_{>= c}` with `1 <= c <= max(1, d - 1)`, constructs terminal lattice simplices attaining every such threshold `c`, and establishes strict separation between normal toric varieties and projective curves.

## Repository layout

- `Mathoverflow512531.lean` -- self-contained definitions and complete proofs of all 33 exported theorems (`34` definitions and `33` theorems in namespace `Mathoverflow512531`).
- `Challenge.lean` and `Solution.lean` -- statement and solution entrypoints checked by `comparator.json`.
- `paper/mathoverflow_512531.tex` and `paper/mathoverflow_512531.pdf` -- companion exposition with numerical tables and line-anchored declaration summary.
- `formalization.yaml` -- [Palomar](https://submit.palomar-registry.org/) `v0.4` metadata record.

## Verification

Toolchain: `leanprover/lean4:v4.35.0-rc2` with Mathlib `v4.35.0-rc2` (see `lean-toolchain` and `lakefile.toml`).

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

## License

Apache License 2.0 (see `LICENSE`).
