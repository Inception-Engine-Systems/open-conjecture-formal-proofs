# Open Conjecture Formal Proofs (Lean 4.36.0)

Self-contained, zero-`sorry`, zero-`native_decide` Lean 4.36.0 formal proofs and disproofs targeting open problems curated in `google-deepmind/formal-conjectures`, verified against `propext`, `Classical.choice`, and `Quot.sound` only.

## Principal Results (`Challenge.lean` -> `Solution.lean`)

| Declaration | Target Problem | Result |
| :--- | :--- | :--- |
| `OpenConjectureProofs.not_wow2_conjecture402` | Written on the Wall II Conjecture 402 | Complete refutation via 13-vertex connected counterexample (`gamma_2 = 5 > 4`) |
| `OpenConjectureProofs.wow2Family_unbounded_domination_gap` | Written on the Wall II Conjecture 402 | Infinite connected family `wow2Family m` with `gamma_t <= 2` and `gamma_2 >= m + 1` for all `m >= 1` |
| `OpenConjectureProofs.tx_graffiti_conjecture_3_deg_one` | TxGraffiti Conjecture 3 (`arXiv:2507.17780`) | Complete proof for all 1-regular finite graphs |
| `OpenConjectureProofs.tx_graffiti_3_universal_ratio_bound` | TxGraffiti Conjecture 3 (`arXiv:2507.17780`) | Universal factor-2 ratio theorem `r * i(G) <= (2r - 1) * mu*(G)` for all `r`-regular graphs (`r >= 1`) |
| `OpenConjectureProofs.wow2_392e_of_minDegree_one_and_konig` | Written on the Wall II Conjecture 392e | Complete proof in the Konig `delta = 1` regime (trees and `delta = 1` bipartite graphs) |
| `OpenConjectureProofs.oeis_a76495_prime_power_obstruction` | OEIS A076495 | Complete prime-power obstruction `sigma_1(p^k) mod p^k != 5` |
| `OpenConjectureProofs.erdos_849_frontier_t_le_four` | Erdos Problem 849 | Complete proof of `1 <= t <= 4` via `a in {2, 6, 120, 3003}` |
| `OpenConjectureProofs.erdos_1094_k_one_and_two_zero_exceptions` | Erdos Problem 1094 | Zero exceptions for `k = 1, 2` and certified sporadic exceptions `(7, 3)`, `(13, 4)` |
| `OpenConjectureProofs.erdos_383_k0_and_k1_pell_reduction` | Erdos Problem 383 | Complete proof at `k = 0` and negative-Pell reduction `p^2 + 1 = 2y^2` at `k = 1` |

## Build and Kernel Verification

```bash
lake exe cache get
lake build Challenge Solution
lake env leanchecker --fresh Solution
```

## Palomar Preflight

This repository carries `comparator.json`, `formalization.yaml` (v0.4), and `.github/workflows/palomar-preflight.yml` pinned to `PalomarRegistry/PalomarSubmission@e6254aed82dfc3bace3b4a7109c2c29a1cca56e8`.

## Organization & Attribution

Maintained by [Inception Engine Systems](https://inceptionengine.systems) (`Inception-Engine-Systems/open-conjecture-formal-proofs`). See `CITATION.cff` and `formalization.yaml` for citation and provenance metadata.
