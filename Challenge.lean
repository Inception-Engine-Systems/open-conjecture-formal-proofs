/-
Copyright 2026 Justin Aharoni.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import OpenConjectureProofs.Defs

/-!
# Challenge Statements

Human-auditable statement of record for formal disproofs, infinite counterexample families,
universal structural bounds, and number-theoretic obstructions targeting open problems from
Written on the Wall II (Graffiti.pc), TxGraffiti, OEIS, and Erdos Problems.
-/

@[expose] public section

namespace OpenConjectureProofs

open SimpleGraph

/-- Complete formal refutation of Written on the Wall II Conjecture 402 via a 13-vertex connected
friendship-clique bridge counterexample (`gamma_2 = 5 > 4 = 2 * (0 + 0 + 2)`). -/
theorem not_wow2_conjecture402 :
    ¬ (∀ (α : Type) [Fintype α] [DecidableEq α]
        (G : SimpleGraph α) [DecidableRel G.Adj],
        G.Connected → 2 < Fintype.card α →
        let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
        let AD := Finset.univ.filter fun v => G.degree v = G.maxDegree
        kDominationNumber G 2 ≤ 2 * ((Ad.filter fun v => ∀ u ∈ Ad, ¬ G.Adj v u).card +
          (Finset.univ.filter fun v => (AD.filter (G.Adj v)).card = 1).card +
          totalDominationNumber G)) := by
  sorry

/-- Infinite parametric family demonstrating unbounded growth of 2-domination (`gamma_2 >= m + 1`)
under constant total domination (`gamma_t <= 2`) for all connected `wow2Family m` (`m >= 1`). -/
theorem wow2Family_unbounded_domination_gap (m : ℕ) (hm : 1 ≤ m) :
    (wow2Family m).Connected ∧
    totalDominationNumber (wow2Family m) ≤ 2 ∧
    m + 1 ≤ kDominationNumber (wow2Family m) 2 := by
  sorry

/-- Complete proof of TxGraffiti Conjecture 3 (`i(G) <= mu*(G)`) for all 1-regular finite graphs. -/
theorem tx_graffiti_conjecture_3_deg_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hReg : ∀ v : V, G.degree v = 1) :
    indepDominationNumber G ≤ saturationNumber G := by
  sorry

/-- Universal factor-2 ratio bound for TxGraffiti Conjecture 3 across all r-regular finite graphs
(`r >= 1`): `r * i(G) <= (2r - 1) * mu*(G)`. -/
theorem tx_graffiti_3_universal_ratio_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (hReg : ∀ v : V, G.degree v = r) (hr : 1 ≤ r) :
    r * indepDominationNumber G ≤ (2 * r - 1) * saturationNumber G := by
  sorry

/-- Complete proof of Written on the Wall II Conjecture 392e in the Konig minimum-degree-1 regime
(covering all nontrivial finite trees and minimum-degree-1 bipartite graphs). -/
theorem wow2_392e_of_minDegree_one_and_konig {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (hmin : G.minDegree = 1)
    (C : Finset α) (hVC : ∀ u v : α, G.Adj u v → u ∈ C ∨ v ∈ C)
    (muG muNA2 : ℕ) (hKonig : C.card ≤ muG) :
    let Ad := Finset.univ.filter fun v : α => G.degree v = G.minDegree
    kDominationNumber G 2 ≤ muG + muNA2 + Ad.card := by
  sorry

/-- Complete prime-power obstruction for OEIS A076495: `sigma_1(p^k) mod p^k != 5` for every prime
`p` and exponent `k`. -/
theorem oeis_a76495_prime_power_obstruction (p k : ℕ) (hp : Nat.Prime p) :
    ((ArithmeticFunction.sigma 1) (p ^ k)) % (p ^ k) ≠ 5 := by
  sorry

/-- Complete proof of the known human frontier (`1 <= t <= 4`) of Erdos Problem 849 via
`a in {2, 6, 120, 3003}`. -/
theorem erdos_849_frontier_t_le_four (t : ℕ) (ht1 : 1 ≤ t) (ht4 : t ≤ 4) :
    ∃ a : ℕ, {n : ℕ | ∃ k ≥ 1, 2 * k ≤ n ∧ Nat.choose n k = a}.ncard = t := by
  sorry

/-- Complete proof of Erdos Problem 1094 for `k = 1` (`n >= 2`) and `k = 2` (`n >= 4`), together
with certified sporadic exceptions `(7, 3)` and `(13, 4)`. -/
theorem erdos_1094_k_one_and_two_zero_exceptions :
    (∀ n : ℕ, 2 ≤ n → (n.choose 1).minFac ≤ max (n / 1) 1) ∧
    (∀ n : ℕ, 4 ≤ n → (n.choose 2).minFac ≤ max (n / 2) 2) ∧
    ((7 : ℕ).choose 3).minFac > max (7 / 3) 3 ∧
    ((13 : ℕ).choose 4).minFac > max (13 / 4) 4 := by
  sorry

/-- Complete proof of Erdos Problem 383 at `k = 0` and exact negative-Pell prime reduction
(`p^2 + 1 = 2y^2`) at `k = 1`. -/
theorem erdos_383_k0_and_k1_pell_reduction :
    (∀ N : ℕ, ∃ p ≥ N, Nat.Prime p ∧ ∀ q : ℕ, Nat.Prime q → q ∣ p ^ 2 → q ≤ p) ∧
    (∀ p y : ℕ, Nat.Prime p → 2 < p → 1 ≤ y → p ^ 2 + 1 = 2 * y ^ 2 →
      p ∣ p ^ 2 * (p ^ 2 + 1) ∧
      ∀ q : ℕ, Nat.Prime q → q ∣ p ^ 2 * (p ^ 2 + 1) → q ≤ p) := by
  sorry

end OpenConjectureProofs
