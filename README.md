# Open Conjecture Formal Proofs (Lean 4.36.0)

Self-contained, zero-`sorry`, zero-`native_decide` Lean 4.36.0 formalization focused on two graph-domination problems from `google-deepmind/formal-conjectures`, verified strictly within `{propext, Classical.choice, Quot.sound}`.

## Principal Results (`Challenge.lean` -> `Solution.lean`)

| Declaration | Target Problem | Result |
| :--- | :--- | :--- |
| `OpenConjectureProofs.wow2Family_conjecture402_invariants` | Written on the Wall II Conjecture 402 | Exact full-RHS invariants of the infinite connected family `wow2Family m` (`m >= 1`): `|V| > 2`, `0` isolates in `A_delta`, `0` unique-neighbor vertices in `A_Delta`, `gamma_t <= 2`, and `gamma_2 >= m + 3` |
| `OpenConjectureProofs.wow2_conjecture402_unbounded_violation` | Written on the Wall II Conjecture 402 | For every `N : Nat`, exhibits a finite connected graph violating the full Conjecture 402 RHS by strictly more than `N` |
| `OpenConjectureProofs.not_wow2_conjecture402` | Written on the Wall II Conjecture 402 | Complete refutation matching `FormalConjectures/WrittenOnTheWallII/GraphConjecture402.lean` |
| `OpenConjectureProofs.tx_graffiti_conjecture_3_deg_one` | TxGraffiti Conjecture 3 (`arXiv:2507.17780`) | Sharp proof of `i(G) <= mu*(G)` for all finite 1-regular graphs |
| `OpenConjectureProofs.tx_graffiti_3_universal_ratio_bound` | TxGraffiti Conjecture 3 (`arXiv:2507.17780`) | Universal regular-graph bound `r * i(G) <= (2r - 1) * mu*(G)` for all `r >= 1` (`i(G) / mu*(G) <= 2 - 1/r`) |

## Prior Art Context

- **WOWII Conjecture 402**: Prior work ([formal-conjectures#10209](https://github.com/google-deepmind/formal-conjectures/issues/10209), [PR #10214](https://github.com/google-deepmind/formal-conjectures/pull/10214)) settled Conjecture 402 via an 11-vertex finite counterexample with deficit `1`. This formalization strengthens the refutation to an infinite connected parametric family with arbitrarily large deficit beyond the full Conjecture 402 right-hand side.
- **TxGraffiti Conjecture 3**: Prior finite 3-regular counterexamples ([formal-conjectures#6737](https://github.com/google-deepmind/formal-conjectures/issues/6737), 48- and 50-vertex graphs with `i(G) = 16 > mu*(G) = 15`) disproved the conjecture. Our theorem proves a universal regular-graph upper bound `r * i(G) <= (2r - 1) * mu*(G)` for all `r >= 1`, sharp at `r = 1`.

## Build and Kernel Verification

```bash
lake exe cache get
lake --wfail build Challenge Solution
lake env leanchecker --fresh Solution
```

## Palomar Preflight

This repository carries `comparator.json`, `formalization.yaml` (`v0.4`), and `.github/workflows/palomar-preflight.yml` pinned to `PalomarRegistry/PalomarSubmission@e6254aed82dfc3bace3b4a7109c2c29a1cca56e8`.

## Organization & Attribution

Maintained by [Inception Engine Systems](https://inceptionengine.systems) (`Inception-Engine-Systems/open-conjecture-formal-proofs`). See `CITATION.cff` and `formalization.yaml` for citation and provenance metadata.
