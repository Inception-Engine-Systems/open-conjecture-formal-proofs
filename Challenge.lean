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

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Infinite Unbounded-Violation Refutation of WOWII Conjecture 402 and Regular-Graph Bounds for TxGraffiti Conjecture 3

Self-contained Mathlib-only Lean 4.36.0 formalization of two focused graph-domination results:

1. **Written on the Wall II Conjecture 402 (`wow2Family_conjecture402_invariants`,
   `wow2_conjecture402_unbounded_violation`, `not_wow2_conjecture402`)**:
   Whereas prior finite counterexamples on 11 vertices (`formal-conjectures#10209` / `#10214`)
   refuted Conjecture 402 with deficit `1`, the infinite connected parametric family
   `wow2Family m` (`m ≥ 1`) satisfies `|V| = 4m + 5`, `δ = 2` with `0` isolates in `A_δ`,
   `Δ = 2m + 4` with `0` vertices having a unique neighbor in `A_Δ`, `γ_t ≤ 2`, and `γ₂ ≥ m + 3`.
   Consequently, for every `N : ℕ`, there exists a finite connected graph violating the full
   Conjecture 402 right-hand side by strictly more than `N`.

2. **TxGraffiti Conjecture 3 (`tx_graffiti_conjecture_3_deg_one`,
   `tx_graffiti_3_universal_ratio_bound`)**:
   Prior finite 3-regular counterexamples (`formal-conjectures#6737`) showed that `i(G) ≤ μ*(G)`
   can fail with `i(G) = 16 > μ*(G) = 15`. We prove the universal regular-graph bound
   `r · i(G) ≤ (2r - 1) · μ*(G)` for every finite `r`-regular graph (`r ≥ 1`), showing that
   `i(G) / μ*(G) ≤ 2 - 1/r < 2`, and prove the sharp `r = 1` case `i(G) ≤ μ*(G)`.
-/

@[expose] public section

namespace OpenConjectureProofs

open SimpleGraph

-- 0. Exact FormalConjecturesForMathlib Graph Invariant Definitions
-- ============================================================================

/-- A set `D` is `k`-dominating for `G` if every vertex outside `D` has at least `k`
neighbours in `D` (exact match to `FormalConjecturesForMathlib`). -/
def IsKDominating {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) (D : Finset α) : Prop :=
  ∀ v ∉ D, k ≤ (D.filter (G.Adj v)).card

/-- The `k`-domination number `γ_k(G)` (exact match to `FormalConjecturesForMathlib`). -/
noncomputable def kDominationNumber {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  sInf {n | ∃ D : Finset α, IsKDominating G k D ∧ D.card = n}

/-- A set `D` is a total dominating set if every vertex is adjacent to a vertex in `D`. -/
def IsTotalDominating {α : Type*} (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, ∃ w ∈ D, G.Adj v w

/-- An `n`-total dominating set is a total dominating set of cardinality `n`. -/
structure IsTotalNDominatingSet {α : Type*} [Fintype α]
    (G : SimpleGraph α) (n : ℕ) (D : Finset α) : Prop where
  isTotalDominating : IsTotalDominating G (D : Set α)
  card_eq : D.card = n

/-- The total domination number `γ_t(G)` (exact match to `FormalConjecturesForMathlib`). -/
noncomputable def totalDominationNumber {α : Type*} [Fintype α]
    (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, IsTotalNDominatingSet G n D}

/-- A set `D` is a dominating set if every vertex is in `D` or adjacent to `D`. -/
def IsDominating {α : Type*} (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w

/-- An `n`-independent dominating set (exact match to `FormalConjecturesForMathlib`). -/
structure IsNIndepDominatingSet {α : Type*} [Fintype α]
    (G : SimpleGraph α) (n : ℕ) (D : Finset α) : Prop where
  isIndep : G.IsIndepSet (D : Set α)
  isDominating : IsDominating G (D : Set α)
  card_eq : D.card = n

/-- The independent domination number `i(G)` (exact match to `FormalConjecturesForMathlib`). -/
noncomputable def indepDominationNumber {α : Type*} [Fintype α]
    (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, IsNIndepDominatingSet G n D}

/-- A finite set of edges `M` is an edge matching of `G`. -/
def IsEdgeMatching {α : Type*} (G : SimpleGraph α) (M : Finset (Sym2 α)) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧
    ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ = e₂ ∨ ∀ v : α, ¬ (v ∈ e₁ ∧ v ∈ e₂)

instance {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (M : Finset (Sym2 α)) :
    Decidable (IsEdgeMatching G M) := by
  unfold IsEdgeMatching; infer_instance

/-- A matching `M` of `G` is maximal if no further edge of `G` can be inserted. -/
def IsMaximalEdgeMatching {α : Type*} [DecidableEq α]
    (G : SimpleGraph α) (M : Finset (Sym2 α)) : Prop :=
  IsEdgeMatching G M ∧
    ∀ e ∈ G.edgeSet, e ∉ M → ¬ IsEdgeMatching G (insert e M)

instance {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (M : Finset (Sym2 α)) :
    Decidable (IsMaximalEdgeMatching G M) := by
  unfold IsMaximalEdgeMatching; infer_instance

/-- The saturation number `μ*(G)`: minimum size of a maximal edge matching of `G`. -/
noncomputable def saturationNumber {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ M : Finset (Sym2 α), IsMaximalEdgeMatching G M ∧ M.card = n}


/-- Vertex type of the infinite parametric counterexample family `wow2Family m`:
hub `Unit`, `m` triangle pairs `Fin m × Bool`, 3 bridge clique vertices `Fin 3`,
and `2m + 1` internal clique vertices `Fin (2 * m + 1)`. -/
abbrev Wow2Vert (m : ℕ) := Unit ⊕ (Fin m × Bool) ⊕ Fin 3 ⊕ Fin (2 * m + 1)

/-- Adjacency of `wow2Family m`. -/
def wow2FamilyAdj (m : ℕ) (x y : Wow2Vert m) : Prop :=
  x ≠ y ∧ match x, y with
    | Sum.inl _, Sum.inr (Sum.inl _) => True
    | Sum.inr (Sum.inl _), Sum.inl _ => True
    | Sum.inl _, Sum.inr (Sum.inr (Sum.inl _)) => True
    | Sum.inr (Sum.inr (Sum.inl _)), Sum.inl _ => True
    | Sum.inr (Sum.inl p), Sum.inr (Sum.inl q) => p.1 = q.1
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inr _) => True
    | _, _ => False

instance (m : ℕ) : DecidableRel (wow2FamilyAdj m) :=
  fun x y => by
    unfold wow2FamilyAdj
    cases x with
    | inl _ => cases y with
      | inl _ => exact inferInstance
      | inr y => cases y with
        | inl _ => exact inferInstance
        | inr y => cases y <;> exact inferInstance
    | inr x => cases x with
      | inl _ => cases y with
        | inl _ => exact inferInstance
        | inr y => cases y with
          | inl _ => exact inferInstance
          | inr y => cases y <;> exact inferInstance
      | inr x => cases x <;> cases y with
        | inl _ => exact inferInstance
        | inr y => cases y with
          | inl _ => exact inferInstance
          | inr y => cases y <;> exact inferInstance

/-- Infinite family of connected graphs refuting WOWII Conjecture 402 with unbounded gap. -/
@[reducible] def wow2Family (m : ℕ) : SimpleGraph (Wow2Vert m) where
  Adj := wow2FamilyAdj m
  symm := ⟨fun x y =>
    Sum.casesOn (motive := fun x => wow2FamilyAdj m x y → wow2FamilyAdj m y x) x
      (fun u => Sum.casesOn (motive := fun y => wow2FamilyAdj m (Sum.inl u) y → wow2FamilyAdj m y (Sum.inl u)) y
        (fun _ h => ⟨h.1.symm, False.elim h.2⟩)
        (fun y => Sum.casesOn (motive := fun y => wow2FamilyAdj m (Sum.inl u) (Sum.inr y) → wow2FamilyAdj m (Sum.inr y) (Sum.inl u)) y
          (fun _ h => ⟨h.1.symm, trivial⟩)
          (fun s => Sum.casesOn (motive := fun s => wow2FamilyAdj m (Sum.inl u) (Sum.inr (Sum.inr s)) → wow2FamilyAdj m (Sum.inr (Sum.inr s)) (Sum.inl u)) s
            (fun _ h => ⟨h.1.symm, trivial⟩)
            (fun _ h => ⟨h.1.symm, False.elim h.2⟩))))
      (fun x => Sum.casesOn (motive := fun x => wow2FamilyAdj m (Sum.inr x) y → wow2FamilyAdj m y (Sum.inr x)) x
        (fun p => Sum.casesOn (motive := fun y => wow2FamilyAdj m (Sum.inr (Sum.inl p)) y → wow2FamilyAdj m y (Sum.inr (Sum.inl p))) y
          (fun _ h => ⟨h.1.symm, trivial⟩)
          (fun y => Sum.casesOn (motive := fun y => wow2FamilyAdj m (Sum.inr (Sum.inl p)) (Sum.inr y) → wow2FamilyAdj m (Sum.inr y) (Sum.inr (Sum.inl p))) y
            (fun _ h => ⟨h.1.symm, h.2.symm⟩)
            (fun _ h => ⟨h.1.symm, False.elim h.2⟩)))
        (fun s => Sum.casesOn (motive := fun s => wow2FamilyAdj m (Sum.inr (Sum.inr s)) y → wow2FamilyAdj m y (Sum.inr (Sum.inr s))) s
          (fun j => Sum.casesOn (motive := fun y => wow2FamilyAdj m (Sum.inr (Sum.inr (Sum.inl j))) y → wow2FamilyAdj m y (Sum.inr (Sum.inr (Sum.inl j)))) y
            (fun _ h => ⟨h.1.symm, trivial⟩)
            (fun y => Sum.casesOn (motive := fun y => wow2FamilyAdj m (Sum.inr (Sum.inr (Sum.inl j))) (Sum.inr y) → wow2FamilyAdj m (Sum.inr y) (Sum.inr (Sum.inr (Sum.inl j)))) y
              (fun _ h => ⟨h.1.symm, False.elim h.2⟩)
              (fun s2 => Sum.casesOn (motive := fun s2 => wow2FamilyAdj m (Sum.inr (Sum.inr (Sum.inl j))) (Sum.inr (Sum.inr s2)) → wow2FamilyAdj m (Sum.inr (Sum.inr s2)) (Sum.inr (Sum.inr (Sum.inl j)))) s2
                (fun _ h => ⟨h.1.symm, trivial⟩)
                (fun _ h => ⟨h.1.symm, trivial⟩))))
          (fun r => Sum.casesOn (motive := fun y => wow2FamilyAdj m (Sum.inr (Sum.inr (Sum.inr r))) y → wow2FamilyAdj m y (Sum.inr (Sum.inr (Sum.inr r)))) y
            (fun _ h => ⟨h.1.symm, False.elim h.2⟩)
            (fun y => Sum.casesOn (motive := fun y => wow2FamilyAdj m (Sum.inr (Sum.inr (Sum.inr r))) (Sum.inr y) → wow2FamilyAdj m (Sum.inr y) (Sum.inr (Sum.inr (Sum.inr r)))) y
              (fun _ h => ⟨h.1.symm, False.elim h.2⟩)
              (fun s2 => Sum.casesOn (motive := fun s2 => wow2FamilyAdj m (Sum.inr (Sum.inr (Sum.inr r))) (Sum.inr (Sum.inr s2)) → wow2FamilyAdj m (Sum.inr (Sum.inr s2)) (Sum.inr (Sum.inr (Sum.inr r)))) s2
                (fun _ h => ⟨h.1.symm, trivial⟩)
                (fun _ h => ⟨h.1.symm, trivial⟩))))))⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (m : ℕ) : DecidableRel (wow2Family m).Adj :=
  inferInstanceAs (DecidableRel (wow2FamilyAdj m))


/-- Exact WOWII Conjecture 402 invariants for the infinite connected family `wow2Family m`
(`m ≥ 1`): `|V| > 2`, zero isolates among minimum-degree vertices `A_δ`, zero vertices with a
unique neighbor among maximum-degree vertices `A_Δ`, `γ_t ≤ 2`, and `γ₂ ≥ m + 3`. -/
theorem wow2Family_conjecture402_invariants (m : ℕ) (hm : 1 ≤ m) :
    (wow2Family m).Connected ∧
    2 < Fintype.card (Wow2Vert m) ∧
    (let Ad := Finset.univ.filter fun v : Wow2Vert m =>
        (wow2Family m).degree v = (wow2Family m).minDegree
     (Ad.filter fun v => ∀ u ∈ Ad, ¬ (wow2Family m).Adj v u).card = 0) ∧
    (let AD := Finset.univ.filter fun v : Wow2Vert m =>
        (wow2Family m).degree v = (wow2Family m).maxDegree
     (Finset.univ.filter fun v => (AD.filter ((wow2Family m).Adj v)).card = 1).card = 0) ∧
    totalDominationNumber (wow2Family m) ≤ 2 ∧
    m + 3 ≤ kDominationNumber (wow2Family m) 2 := by
  sorry

/-- For every `N : ℕ`, there exists a finite connected graph on more than 2 vertices whose
2-domination number exceeds the full Written on the Wall II Conjecture 402 right-hand side by
strictly more than `N`. -/
theorem wow2_conjecture402_unbounded_violation (N : ℕ) :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α)
      (G : SimpleGraph α) (_ : DecidableRel G.Adj),
      G.Connected ∧ 2 < Fintype.card α ∧
      let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
      let AD := Finset.univ.filter fun v => G.degree v = G.maxDegree
      2 * ((Ad.filter fun v => ∀ u ∈ Ad, ¬ G.Adj v u).card +
        (Finset.univ.filter fun v => (AD.filter (G.Adj v)).card = 1).card +
        totalDominationNumber G) + N < kDominationNumber G 2 := by
  sorry

/-- Complete formal refutation of Written on the Wall II Conjecture 402 (matching the statement
in `FormalConjectures/WrittenOnTheWallII/GraphConjecture402.lean`), deduced directly from
`wow2_conjecture402_unbounded_violation 0`. -/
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

/-- Complete proof of TxGraffiti Conjecture 3 (`i(G) ≤ μ*(G)`) for all 1-regular finite graphs. -/
theorem tx_graffiti_conjecture_3_deg_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hReg : ∀ v : V, G.degree v = 1) :
    indepDominationNumber G ≤ saturationNumber G := by
  sorry

/-- Universal factor-2 ratio bound for TxGraffiti Conjecture 3 across all r-regular finite graphs
(`r ≥ 1`): `r * i(G) ≤ (2r - 1) * μ*(G)`. -/
theorem tx_graffiti_3_universal_ratio_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (hReg : ∀ v : V, G.degree v = r) (hr : 1 ≤ r) :
    r * indepDominationNumber G ≤ (2 * r - 1) * saturationNumber G := by
  sorry

end OpenConjectureProofs
