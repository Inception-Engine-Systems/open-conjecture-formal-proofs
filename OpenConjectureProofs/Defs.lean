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
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# OpenConjectureProofs.Defs

Shared graph-theoretic invariant definitions (matching `FormalConjecturesForMathlib`) and the
parametric graph family `wow2Family` used in both `Challenge` and `Solution`.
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
    | Sum.inl (), Sum.inr (Sum.inl _) => True
    | Sum.inr (Sum.inl _), Sum.inl () => True
    | Sum.inl (), Sum.inr (Sum.inr (Sum.inl _)) => True
    | Sum.inr (Sum.inr (Sum.inl _)), Sum.inl () => True
    | Sum.inr (Sum.inl p), Sum.inr (Sum.inl q) => p.1 = q.1
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inr _) => True
    | _, _ => False

instance (m : ℕ) : DecidableRel (wow2FamilyAdj m) := by
  intro x y
  unfold wow2FamilyAdj
  rcases x with ⟨⟩ | p | j | r <;> rcases y with ⟨⟩ | q | k | s <;> exact inferInstance

/-- Infinite family of connected graphs refuting WOWII Conjecture 402 with unbounded gap. -/
@[reducible] def wow2Family (m : ℕ) : SimpleGraph (Wow2Vert m) where
  Adj := wow2FamilyAdj m
  symm := ⟨by
    intro x y ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases x with ⟨⟩ | p | j | r <;> rcases y with ⟨⟩ | q | k | s <;>
      first | trivial | exact h.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (m : ℕ) : DecidableRel (wow2Family m).Adj :=
  inferInstanceAs (DecidableRel (wow2FamilyAdj m))


end OpenConjectureProofs
