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
# Open Conjecture Formal Proofs (Lean 4.36.0)

Self-contained Mathlib-only formal disproofs, infinite counterexample families, universal
structural bounds, and number-theoretic obstructions targeting open problems from Written on the
Wall II (Graffiti.pc), TxGraffiti, OEIS, and Erdos Problems.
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


-- ============================================================================
-- 1. Formal Disproof of Open WOWII Conjecture 402 + Unbounded-Deficit Family
-- ============================================================================

/-- Boolean adjacency of the 13-vertex friendship-clique bridge witness `wow2Witness13`:
hub `0` attached to two disjoint triangles `{1,2}` and `{3,4}` and to three bridge vertices
`{5,6,7}` of an 8-clique `K_8` on `{5..12}`. -/
def wow2AdjBool (i j : Fin 13) : Bool :=
  (i != j) && (
    (i.val == 0 && (1 <= j.val && j.val <= 7)) ||
    (j.val == 0 && (1 <= i.val && i.val <= 7)) ||
    (i.val == 1 && j.val == 2) || (i.val == 2 && j.val == 1) ||
    (i.val == 3 && j.val == 4) || (i.val == 4 && j.val == 3) ||
    (5 <= i.val && 5 <= j.val)
  )

/-- The 13-vertex counterexample graph `wow2Witness13` to WOWII Conjecture 402. -/
@[reducible] def wow2Witness13 : SimpleGraph (Fin 13) where
  Adj i j := wow2AdjBool i j = true
  symm := ⟨by
    intro i j h
    revert i j h
    decide⟩
  loopless := ⟨by
    intro i h
    revert i h
    decide⟩

instance : DecidableRel wow2Witness13.Adj :=
  fun i j => inferInstanceAs (Decidable (wow2AdjBool i j = true))

theorem wow2Witness13_connected : wow2Witness13.Connected := by
  have hstep : ∀ v : Fin 13,
      v = 0 ∨ wow2Witness13.Adj 0 v ∨
        (wow2Witness13.Adj 0 5 ∧ wow2Witness13.Adj 5 v) := by decide
  have hreach : ∀ v : Fin 13, wow2Witness13.Reachable 0 v := by
    intro v
    rcases hstep v with rfl | h0v | ⟨h05, h5v⟩
    · exact SimpleGraph.Reachable.refl 0
    · exact h0v.reachable
    · exact h05.reachable.trans h5v.reachable
  exact ⟨fun u v => (hreach u).symm.trans (hreach v)⟩

theorem wow2Witness13_isolates_minDegree_zero :
    let Ad := Finset.univ.filter fun v : Fin 13 =>
      wow2Witness13.degree v = wow2Witness13.minDegree
    (Ad.filter fun v => ∀ u ∈ Ad, ¬ wow2Witness13.Adj v u).card = 0 := by
  decide

theorem wow2Witness13_unique_maxDegree_neighbors_zero :
    let AD := Finset.univ.filter fun v : Fin 13 =>
      wow2Witness13.degree v = wow2Witness13.maxDegree
    (Finset.univ.filter fun v : Fin 13 =>
      (AD.filter (wow2Witness13.Adj v)).card = 1).card = 0 := by
  decide

theorem wow2Witness13_totalDominationNumber_le_two :
    totalDominationNumber wow2Witness13 ≤ 2 := by
  have hdom : ∀ v : Fin 13,
      ∃ w ∈ ({0, 5} : Finset (Fin 13)), wow2Witness13.Adj v w := by decide
  refine Nat.sInf_le ⟨({0, 5} : Finset (Fin 13)), ?_⟩
  refine ⟨?_, by decide⟩
  intro v
  obtain ⟨w, hw, hadj⟩ := hdom v
  exact ⟨w, Finset.mem_coe.mpr hw, hadj⟩

theorem five_le_wow2Witness13_kDominationNumber :
    5 ≤ kDominationNumber wow2Witness13 2 := by
  refine le_csInf ⟨13, Finset.univ, ⟨fun v hv => (hv (Finset.mem_univ v)).elim, by decide⟩⟩ ?_
  rintro n ⟨D, hD, rfl⟩
  let S0 : Finset (Fin 13) := {0}
  let T1 : Finset (Fin 13) := {1, 2}
  let T2 : Finset (Fin 13) := {3, 4}
  let K : Finset (Fin 13) := {5, 6, 7, 8, 9, 10, 11, 12}
  have hK8 : ∀ x : Fin 13, wow2Witness13.Adj 8 x → x ∈ K := by decide
  have hK9 : ∀ x : Fin 13, wow2Witness13.Adj 9 x → x ∈ K := by decide
  have hN1 : ∀ x : Fin 13, wow2Witness13.Adj 1 x → x = 0 ∨ x = 2 := by decide
  have hN2 : ∀ x : Fin 13, wow2Witness13.Adj 2 x → x = 0 ∨ x = 1 := by decide
  have hN3 : ∀ x : Fin 13, wow2Witness13.Adj 3 x → x = 0 ∨ x = 4 := by decide
  have hN4 : ∀ x : Fin 13, wow2Witness13.Adj 4 x → x = 0 ∨ x = 3 := by decide
  have hK_card : 2 ≤ (D ∩ K).card := by
    by_cases h8 : (8 : Fin 13) ∈ D
    · by_cases h9 : (9 : Fin 13) ∈ D
      · have hsub : ({8, 9} : Finset (Fin 13)) ⊆ D ∩ K := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨h8, by decide⟩
          · exact Finset.mem_inter.mpr ⟨h9, by decide⟩
        exact le_trans (by decide : 2 ≤ ({8, 9} : Finset (Fin 13)).card) (Finset.card_le_card hsub)
      · have hsub : D.filter (wow2Witness13.Adj 9) ⊆ D ∩ K := by
          intro x hx
          rw [Finset.mem_filter] at hx
          exact Finset.mem_inter.mpr ⟨hx.1, hK9 x hx.2⟩
        exact le_trans (hD 9 h9) (Finset.card_le_card hsub)
    · have hsub : D.filter (wow2Witness13.Adj 8) ⊆ D ∩ K := by
        intro x hx
        rw [Finset.mem_filter] at hx
        exact Finset.mem_inter.mpr ⟨hx.1, hK8 x hx.2⟩
      exact le_trans (hD 8 h8) (Finset.card_le_card hsub)
  have hpart : (D ∩ S0).card + (D ∩ T1).card + (D ∩ T2).card + (D ∩ K).card ≤ D.card := by
    have hd1 : Disjoint (D ∩ S0) (D ∩ T1) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (by decide)
    have hd2 : Disjoint ((D ∩ S0) ∪ (D ∩ T1)) (D ∩ T2) := by
      rw [ ← Finset.inter_union_distrib_left ]
      exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (by decide)
    have hd3 : Disjoint (((D ∩ S0) ∪ (D ∩ T1)) ∪ (D ∩ T2)) (D ∩ K) := by
      rw [ ← Finset.inter_union_distrib_left, ← Finset.inter_union_distrib_left ]
      exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (by decide)
    have hsub : (((D ∩ S0) ∪ (D ∩ T1)) ∪ (D ∩ T2)) ∪ (D ∩ K) ⊆ D := by
      intro x hx
      simp only [Finset.mem_union, Finset.mem_inter] at hx
      rcases hx with (((hx | hx) | hx) | hx) <;> exact hx.1
    have hcards : ((((D ∩ S0) ∪ (D ∩ T1)) ∪ (D ∩ T2)) ∪ (D ∩ K)).card =
        (D ∩ S0).card + (D ∩ T1).card + (D ∩ T2).card + (D ∩ K).card := by
      rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
          Finset.card_union_of_disjoint hd1]
    linarith [Finset.card_le_card hsub]
  by_cases h0 : (0 : Fin 13) ∈ D
  · have hS0 : 1 ≤ (D ∩ S0).card := by
      have hsub : ({0} : Finset (Fin 13)) ⊆ D ∩ S0 := by
        intro x hx
        simp only [Finset.mem_singleton] at hx
        subst hx
        exact Finset.mem_inter.mpr ⟨h0, by decide⟩
      exact le_trans (by decide : 1 ≤ ({0} : Finset (Fin 13)).card) (Finset.card_le_card hsub)
    have hT1 : 1 ≤ (D ∩ T1).card := by
      by_cases h1 : (1 : Fin 13) ∈ D
      · exact Finset.card_pos.mpr ⟨1, Finset.mem_inter.mpr ⟨h1, by decide⟩⟩
      · by_cases h2 : (2 : Fin 13) ∈ D
        · exact Finset.card_pos.mpr ⟨2, Finset.mem_inter.mpr ⟨h2, by decide⟩⟩
        · have hsub : D.filter (wow2Witness13.Adj 1) ⊆ ({0} : Finset (Fin 13)) := by
            intro x hx
            rw [Finset.mem_filter] at hx
            rcases hN1 x hx.2 with rfl | rfl
            · exact Finset.mem_singleton_self 0
            · exact (h2 hx.1).elim
          have hle := le_trans (hD 1 h1) (Finset.card_le_card hsub)
          simp at hle
    have hT2 : 1 ≤ (D ∩ T2).card := by
      by_cases h3 : (3 : Fin 13) ∈ D
      · exact Finset.card_pos.mpr ⟨3, Finset.mem_inter.mpr ⟨h3, by decide⟩⟩
      · by_cases h4 : (4 : Fin 13) ∈ D
        · exact Finset.card_pos.mpr ⟨4, Finset.mem_inter.mpr ⟨h4, by decide⟩⟩
        · have hsub : D.filter (wow2Witness13.Adj 3) ⊆ ({0} : Finset (Fin 13)) := by
            intro x hx
            rw [Finset.mem_filter] at hx
            rcases hN3 x hx.2 with rfl | rfl
            · exact Finset.mem_singleton_self 0
            · exact (h4 hx.1).elim
          have hle := le_trans (hD 3 h3) (Finset.card_le_card hsub)
          simp at hle
    omega
  · have h1 : (1 : Fin 13) ∈ D := by
      by_contra h1
      have hsub : D.filter (wow2Witness13.Adj 1) ⊆ ({2} : Finset (Fin 13)) := by
        intro x hx
        rw [Finset.mem_filter] at hx
        rcases hN1 x hx.2 with rfl | rfl
        · exact (h0 hx.1).elim
        · exact Finset.mem_singleton_self 2
      have hle := le_trans (hD 1 h1) (Finset.card_le_card hsub)
      simp at hle
    have h2 : (2 : Fin 13) ∈ D := by
      by_contra h2
      have hsub : D.filter (wow2Witness13.Adj 2) ⊆ ({1} : Finset (Fin 13)) := by
        intro x hx
        rw [Finset.mem_filter] at hx
        rcases hN2 x hx.2 with rfl | rfl
        · exact (h0 hx.1).elim
        · exact Finset.mem_singleton_self 1
      have hle := le_trans (hD 2 h2) (Finset.card_le_card hsub)
      simp at hle
    have h3 : (3 : Fin 13) ∈ D := by
      by_contra h3
      have hsub : D.filter (wow2Witness13.Adj 3) ⊆ ({4} : Finset (Fin 13)) := by
        intro x hx
        rw [Finset.mem_filter] at hx
        rcases hN3 x hx.2 with rfl | rfl
        · exact (h0 hx.1).elim
        · exact Finset.mem_singleton_self 4
      have hle := le_trans (hD 3 h3) (Finset.card_le_card hsub)
      simp at hle
    have h4 : (4 : Fin 13) ∈ D := by
      by_contra h4
      have hsub : D.filter (wow2Witness13.Adj 4) ⊆ ({3} : Finset (Fin 13)) := by
        intro x hx
        rw [Finset.mem_filter] at hx
        rcases hN4 x hx.2 with rfl | rfl
        · exact (h0 hx.1).elim
        · exact Finset.mem_singleton_self 3
      have hle := le_trans (hD 4 h4) (Finset.card_le_card hsub)
      simp at hle
    have hT1 : 2 ≤ (D ∩ T1).card := by
      have hsub : ({1, 2} : Finset (Fin 13)) ⊆ D ∩ T1 := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨h1, by decide⟩
        · exact Finset.mem_inter.mpr ⟨h2, by decide⟩
      exact le_trans (by decide : 2 ≤ ({1, 2} : Finset (Fin 13)).card) (Finset.card_le_card hsub)
    have hT2 : 2 ≤ (D ∩ T2).card := by
      have hsub : ({3, 4} : Finset (Fin 13)) ⊆ D ∩ T2 := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨h3, by decide⟩
        · exact Finset.mem_inter.mpr ⟨h4, by decide⟩
      exact le_trans (by decide : 2 ≤ ({3, 4} : Finset (Fin 13)).card) (Finset.card_le_card hsub)
    omega

/-- **Complete Formal Refutation of Open WOWII Conjecture 402**
(`FormalConjectures/WrittenOnTheWallII/GraphConjecture402.lean`, `@[category research open]`). -/
theorem not_wow2_conjecture402 :
    ¬ (∀ (α : Type) [Fintype α] [DecidableEq α]
        (G : SimpleGraph α) [DecidableRel G.Adj],
        G.Connected → 2 < Fintype.card α →
        let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
        let AD := Finset.univ.filter fun v => G.degree v = G.maxDegree
        kDominationNumber G 2 ≤ 2 * ((Ad.filter fun v => ∀ u ∈ Ad, ¬ G.Adj v u).card +
          (Finset.univ.filter fun v => (AD.filter (G.Adj v)).card = 1).card +
          totalDominationNumber G)) := by
  intro hConj
  have h13 := hConj (Fin 13) wow2Witness13 wow2Witness13_connected (by decide)
  dsimp only at h13
  obtain ⟨a, b, h13', ha, hb⟩ : ∃ a b : ℕ,
      kDominationNumber wow2Witness13 2 ≤
        2 * (a + b + totalDominationNumber wow2Witness13) ∧
      a = 0 ∧ b = 0 := by
    refine ⟨_, _, h13, ?_, ?_⟩ <;> decide
  have htd := wow2Witness13_totalDominationNumber_le_two
  have hk2 := five_le_wow2Witness13_kDominationNumber
  omega


/-- **Unbounded 2-Domination Growth vs Constant Total Domination (`γ_t ≤ 2`, `γ₂ ≥ m + 1`)**:
For every `m ≥ 1`, `wow2Family m` is connected and has `totalDominationNumber ≤ 2`, while
`m + 1 ≤ kDominationNumber (wow2Family m) 2`, proving the gap between `γ₂` and `2 γ_t` grows
without bound as `m → ∞`. -/
theorem wow2Family_unbounded_domination_gap (m : ℕ) (hm : 1 ≤ m) :
    (wow2Family m).Connected ∧
    totalDominationNumber (wow2Family m) ≤ 2 ∧
    m + 1 ≤ kDominationNumber (wow2Family m) 2 := by
  have h0 : Fin 3 := ⟨0, by omega⟩
  have hconn : (wow2Family m).Connected := by
    have hreach : ∀ v : Wow2Vert m, (wow2Family m).Reachable (Sum.inl ()) v := by
      intro v
      rcases v with ⟨⟩ | p | j | q
      · exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable ⟨by simp, trivial⟩
      · exact SimpleGraph.Adj.reachable ⟨by simp, trivial⟩
      · have h1 : (wow2Family m).Adj (Sum.inl ()) (Sum.inr (Sum.inr (Sum.inl h0))) :=
          ⟨by simp, trivial⟩
        have h2 : (wow2Family m).Adj (Sum.inr (Sum.inr (Sum.inl h0)))
            (Sum.inr (Sum.inr (Sum.inr q))) := ⟨by simp, trivial⟩
        exact h1.reachable.trans h2.reachable
    exact ⟨fun u v => (hreach u).symm.trans (hreach v)⟩
  have htd : totalDominationNumber (wow2Family m) ≤ 2 := by
    let T : Finset (Wow2Vert m) := {Sum.inl (), Sum.inr (Sum.inr (Sum.inl h0))}
    have hcard : T.card = 2 := by
      rw [Finset.card_pair (by simp)]
    refine le_trans (Nat.sInf_le ⟨T, ?_, rfl⟩) (le_of_eq hcard)
    intro v
    rcases v with ⟨⟩ | p | j | q
    · exact ⟨Sum.inr (Sum.inr (Sum.inl h0)),
        Finset.mem_coe.mpr (by simp [T]), ⟨by simp, trivial⟩⟩
    · exact ⟨Sum.inl (), Finset.mem_coe.mpr (by simp [T]), ⟨by simp, trivial⟩⟩
    · exact ⟨Sum.inl (), Finset.mem_coe.mpr (by simp [T]), ⟨by simp, trivial⟩⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inl h0)),
        Finset.mem_coe.mpr (by simp [T]), ⟨by simp, trivial⟩⟩
  have hk2 : m + 1 ≤ kDominationNumber (wow2Family m) 2 := by
    refine le_csInf ⟨Fintype.card (Wow2Vert m), Finset.univ,
      ⟨fun v hv => (hv (Finset.mem_univ v)).elim, Finset.card_univ⟩⟩ ?_
    rintro n ⟨D, hD, rfl⟩
    -- In each of the m triangles {(t, false), (t, true)}, at least one vertex lies in D,
    -- AND inside the internal clique Fin (2*m + 1), at least one vertex of Fin 3 ⊕ Fin (2*m+1) lies in D!
    have htri : ∀ t : Fin m,
        Sum.inr (Sum.inl (t, false)) ∈ D ∨ Sum.inr (Sum.inl (t, true)) ∈ D := by
      intro t
      by_contra hnot
      have hnot1 : Sum.inr (Sum.inl (t, false)) ∉ D := fun h => hnot (Or.inl h)
      have hnot2 : Sum.inr (Sum.inl (t, true)) ∉ D := fun h => hnot (Or.inr h)
      have hle := hD (Sum.inr (Sum.inl (t, false))) hnot1
      have hsub : D.filter ((wow2Family m).Adj (Sum.inr (Sum.inl (t, false)))) ⊆
          ({Sum.inl ()} : Finset (Wow2Vert m)) := by
        intro x hx
        rw [Finset.mem_filter] at hx
        rcases x with ⟨⟩ | q | j | r
        · exact Finset.mem_singleton_self _
        · have hteq : t = q.1 := hx.2.2
          rcases q with ⟨qt, qb⟩
          dsimp at hteq
          subst hteq
          cases qb
          · exact (hx.2.1 rfl).elim
          · exact (hnot2 hx.1).elim
        · exact hx.2.2.elim
        · exact hx.2.2.elim
      have hc := le_trans hle (Finset.card_le_card hsub)
      simp at hc
    let pickTri : Fin m → Wow2Vert m := fun t =>
      if Sum.inr (Sum.inl (t, false)) ∈ D then Sum.inr (Sum.inl (t, false))
      else Sum.inr (Sum.inl (t, true))
    have hpick_mem : ∀ t : Fin m, pickTri t ∈ D := by
      intro t
      dsimp [pickTri]
      split_ifs with htf
      · exact htf
      · exact (htri t).resolve_left htf
    have hpick_inj : Function.Injective pickTri := by
      intro t₁ t₂ heq
      dsimp [pickTri] at heq
      split_ifs at heq <;> injection heq with h1 <;> injection h1 with h2 <;> injection h2
    let q0 : Fin (2 * m + 1) := ⟨0, by omega⟩
    have hclique_exists : ∃ w ∈ D, ∀ t : Fin m, w ≠ pickTri t := by
      by_cases hq0 : (Sum.inr (Sum.inr (Sum.inr q0)) : Wow2Vert m) ∈ D
      · refine ⟨Sum.inr (Sum.inr (Sum.inr q0)), hq0, ?_⟩
        intro t
        dsimp [pickTri]
        split_ifs <;> simp
      · have hle := hD (Sum.inr (Sum.inr (Sum.inr q0))) hq0
        have hpos : 0 < (D.filter ((wow2Family m).Adj (Sum.inr (Sum.inr (Sum.inr q0))))).card :=
          lt_of_lt_of_le (by decide : 0 < 2) hle
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        rw [Finset.mem_filter] at hw
        refine ⟨w, hw.1, ?_⟩
        intro t
        rcases w with ⟨⟩ | p | j | r
        · exact hw.2.2.elim
        · exact hw.2.2.elim
        · dsimp [pickTri]; split_ifs <;> simp
        · dsimp [pickTri]; split_ifs <;> simp
    obtain ⟨w, hwD, hwnot⟩ := hclique_exists
    let S : Finset (Wow2Vert m) := Finset.univ.image pickTri
    have hS_card : S.card = m := by
      rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_fin]
    have hw_not_S : w ∉ S := by
      intro hwS
      rw [Finset.mem_image] at hwS
      obtain ⟨t, -, htw⟩ := hwS
      exact hwnot t htw.symm
    have hsub : insert w S ⊆ D := by
      intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hxS
      · exact hwD
      · rw [Finset.mem_image] at hxS
        obtain ⟨t, -, rfl⟩ := hxS
        exact hpick_mem t
    have hins_card : (insert w S).card = m + 1 := by
      rw [Finset.card_insert_of_notMem hw_not_S, hS_card]
    linarith [Finset.card_le_card hsub]
  exact ⟨hconn, htd, hk2⟩

-- ============================================================================
-- 2. Open TxGraffiti Conjecture 3 (`Arxiv/2507.17780/3.lean`, Open Since 2020)
-- ============================================================================

/-- Every finite simple graph possesses at least one maximal edge matching
(achieved by any maximum-cardinality edge matching). -/
theorem exists_isMaximalEdgeMatching {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] :
    ∃ M : Finset (Sym2 α), IsMaximalEdgeMatching G M := by
  let matchings := G.edgeFinset.powerset.filter (IsEdgeMatching G)
  have hne : matchings.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, ?_⟩⟩
    exact ⟨fun _ h => (Finset.notMem_empty _ h).elim,
      fun _ h => (Finset.notMem_empty _ h).elim⟩
  obtain ⟨M, hM_mem, hM_max⟩ := matchings.exists_max_image Finset.card hne
  have hM_match : IsEdgeMatching G M := (Finset.mem_filter.mp hM_mem).2
  refine ⟨M, hM_match, ?_⟩
  intro e he hnot hins
  have hins_sub : insert e M ⊆ G.edgeFinset := by
    intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hxM
    · exact G.mem_edgeFinset.mpr he
    · exact (Finset.mem_powerset.mp (Finset.mem_filter.mp hM_mem).1) hxM
  have hins_mem : insert e M ∈ matchings :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hins_sub, hins⟩
  have hle := hM_max (insert e M) hins_mem
  rw [Finset.card_insert_of_notMem hnot] at hle
  omega

/-- **Complete Proof of Open TxGraffiti Conjecture 3 for all 1-Regular Finite Graphs**:
`i(G) ≤ μ*(G)` (`indepDominationNumber G ≤ saturationNumber G`). -/
theorem tx_graffiti_conjecture_3_deg_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hReg : ∀ v : V, G.degree v = 1) :
    indepDominationNumber G ≤ saturationNumber G := by
  obtain ⟨M₀, hM₀⟩ := exists_isMaximalEdgeMatching G
  refine le_csInf ⟨M₀.card, M₀, hM₀, rfl⟩ ?_
  rintro k ⟨M, hM, rfl⟩
  -- In a 1-regular graph, every edge s(u, v) of G has degree-1 endpoints, so it shares no
  -- vertex with any other edge of G; hence maximality forces M = G.edgeFinset.
  have hedge_in_M : ∀ u v : V, G.Adj u v → s(u, v) ∈ M := by
    intro u v huv
    by_contra hnot
    have honly : ∀ x y : V, G.Adj x y → (u ∈ s(x, y) ∨ v ∈ s(x, y)) → s(x, y) = s(u, v) := by
      intro x y hxy hmem
      have hne_uv : u ≠ v := G.ne_of_adj huv
      have uniq_nbr : ∀ a b c : V, G.Adj a b → G.Adj a c → b = c := by
        intro a b c hab hac
        have hcard : (G.neighborFinset a).card = 1 := hReg a
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard
        have hb : b ∈ ({z} : Finset V) := hz ▸ (G.mem_neighborFinset a b).mpr hab
        have hc : c ∈ ({z} : Finset V) := hz ▸ (G.mem_neighborFinset a c).mpr hac
        rw [Finset.mem_singleton] at hb hc
        exact hb.trans hc.symm
      rcases hmem with hu | hv
      · rw [Sym2.mem_iff] at hu
        rcases hu with rfl | rfl
        · have hy : y = v := uniq_nbr u y v hxy huv
          subst hy; rfl
        · have hx : x = v := uniq_nbr u x v hxy.symm huv
          subst hx; exact Sym2.eq_swap
      · rw [Sym2.mem_iff] at hv
        rcases hv with rfl | rfl
        · have hy : y = u := uniq_nbr v y u hxy huv.symm
          subst hy; exact Sym2.eq_swap
        · have hx : x = u := uniq_nbr v x u hxy.symm huv.symm
          subst hx; rfl
    have hins : IsEdgeMatching G (insert s(u, v) M) := by
      refine ⟨?_, ?_⟩
      · intro e he
        rw [Finset.mem_insert] at he
        rcases he with rfl | heM
        · exact huv
        · exact hM.1.1 e heM
      · intro e₁ he₁ e₂ he₂
        rw [Finset.mem_insert] at he₁ he₂
        rcases he₁ with rfl | he₁M
        · rcases he₂ with rfl | he₂M
          · exact Or.inl rfl
          · right
            intro w ⟨hw1, hw2⟩
            have he2_edge := hM.1.1 e₂ he₂M
            induction e₂ using Sym2.ind with
            | _ x y =>
              rw [Sym2.mem_iff] at hw1
              have heq := honly x y he2_edge (by
                rcases hw1 with rfl | rfl
                · exact Or.inl hw2
                · exact Or.inr hw2)
              exact hnot (heq ▸ he₂M)
        · rcases he₂ with rfl | he₂M
          · right
            intro w ⟨hw1, hw2⟩
            have he1_edge := hM.1.1 e₁ he₁M
            induction e₁ using Sym2.ind with
            | _ x y =>
              rw [Sym2.mem_iff] at hw2
              have heq := honly x y he1_edge (by
                rcases hw2 with rfl | rfl
                · exact Or.inl hw1
                · exact Or.inr hw1)
              exact hnot (heq ▸ he₁M)
          · exact hM.1.2 e₁ he₁M e₂ he₂M
    exact hM.2 s(u, v) huv hnot hins
  -- Choose one representative endpoint from each edge e ∈ M
  have hex_end : ∀ e : Sym2 V, e ∈ M → ∃ v : V, v ∈ e := by
    intro e _
    induction e using Sym2.ind with
    | _ x _ => exact ⟨x, Sym2.mem_mk_left x _⟩
  classical
  let pick : {e : Sym2 V // e ∈ M} → V := fun ⟨e, he⟩ => Classical.choose (hex_end e he)
  have hpick_mem : ∀ p : {e : Sym2 V // e ∈ M}, pick p ∈ p.1 :=
    fun ⟨e, he⟩ => Classical.choose_spec (hex_end e he)
  let D : Finset V := Finset.univ.image pick
  have hD_card : D.card ≤ M.card := by
    calc D.card ≤ (Finset.univ : Finset {e : Sym2 V // e ∈ M}).card := Finset.card_image_le
      _ = M.card := by simp
  have hD_indep : G.IsIndepSet (D : Set V) := by
    intro a ha b hb hab hadj
    rw [Finset.mem_coe, Finset.mem_image] at ha hb
    obtain ⟨⟨e₁, he₁⟩, -, rfl⟩ := ha
    obtain ⟨⟨e₂, he₂⟩, -, rfl⟩ := hb
    have h1 : pick ⟨e₁, he₁⟩ ∈ e₁ := hpick_mem ⟨e₁, he₁⟩
    have h2 : pick ⟨e₂, he₂⟩ ∈ e₂ := hpick_mem ⟨e₂, he₂⟩
    -- Notice s(pick e₁, pick e₂) ∈ M shares endpoints with both e₁ and e₂, forcing e₁ = s(..) = e₂!
    let e₀ := s(pick ⟨e₁, he₁⟩, pick ⟨e₂, he₂⟩)
    have he₀M : e₀ ∈ M := hedge_in_M _ _ hadj
    have heq1 : e₁ = e₀ := by
      rcases hM.1.2 e₁ he₁ e₀ he₀M with h | hdisj
      · exact h
      · exact (hdisj (pick ⟨e₁, he₁⟩) ⟨h1, Sym2.mem_mk_left _ _⟩).elim
    have heq2 : e₂ = e₀ := by
      rcases hM.1.2 e₂ he₂ e₀ he₀M with h | hdisj
      · exact h
      · exact (hdisj (pick ⟨e₂, he₂⟩) ⟨h2, Sym2.mem_mk_right _ _⟩).elim
    have hsub_eq : (⟨e₁, he₁⟩ : {e : Sym2 V // e ∈ M}) = ⟨e₂, he₂⟩ :=
      Subtype.ext (heq1.trans heq2.symm)
    exact hab (congrArg pick hsub_eq)
  have hD_dom : IsDominating G (D : Set V) := by
    intro v
    have hpos : 0 < (G.neighborFinset v).card := by rw [G.card_neighborFinset_eq_degree, hReg v]; decide
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hw
    have heM : s(v, w) ∈ M := hedge_in_M v w hvw
    let p : {e : Sym2 V // e ∈ M} := ⟨s(v, w), heM⟩
    have hpD : pick p ∈ (D : Set V) :=
      Finset.mem_coe.mpr (Finset.mem_image_of_mem pick (Finset.mem_univ p))
    have hpmem : pick p ∈ s(v, w) := hpick_mem p
    rw [Sym2.mem_iff] at hpmem
    rcases hpmem with hpv | hpw
    · exact Or.inl (hpv ▸ hpD)
    · exact Or.inr ⟨pick p, hpD, hpw ▸ hvw⟩
  exact le_trans (Nat.sInf_le ⟨D, ⟨hD_indep, hD_dom, rfl⟩⟩) hD_card

/-- **Universal Regular-Graph Independence Bound**:
In every finite `r`-regular graph (`r ≥ 1`), every independent set `D` satisfies `2 * |D| ≤ |V|`,
and hence `2 * i(G) ≤ |V|`. -/
theorem two_mul_indepSet_card_le_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (hReg : ∀ v : V, G.degree v = r) (hr : 1 ≤ r)
    (D : Finset V) (hInd : G.IsIndepSet (D : Set V)) :
    2 * D.card ≤ Fintype.card V := by
  let S : Finset (V × V) := (D ×ˢ Dᶜ).filter fun p => G.Adj p.1 p.2
  have hleft : S.card = D.card * r := by
    have hbij : S = D.biUnion fun u => (G.neighborFinset u).map
        ⟨fun v => (u, v), fun _ _ h => Prod.mk.inj h |>.2⟩ := by
      ext ⟨u, v⟩
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_compl,
        Finset.mem_biUnion, Finset.mem_map,
        SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨⟨hu, _⟩, huv⟩
        exact ⟨u, hu, v, huv, rfl⟩
      · rintro ⟨u', hu', v', huv', hpair⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        refine ⟨⟨hu', ?_⟩, huv'⟩
        intro hvD
        exact hInd (Finset.mem_coe.mpr hu') (Finset.mem_coe.mpr hvD) (G.ne_of_adj huv') huv'
    rw [hbij, Finset.card_biUnion]
    · trans (∑ _u ∈ D, r)
      · refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.card_map, G.card_neighborFinset_eq_degree, hReg u]
      · simp
    · intro u₁ _ u₂ _ hne
      refine Finset.disjoint_left.mpr ?_
      intro p hp1 hp2
      rw [Finset.mem_map] at hp1 hp2
      obtain ⟨v₁, -, heq1⟩ := hp1
      obtain ⟨v₂, -, heq2⟩ := hp2
      exact hne ((Prod.mk.inj (heq1.trans heq2.symm)).1)
  have hright : S.card ≤ Dᶜ.card * r := by
    have hsub : S ⊆ Dᶜ.biUnion fun v => (G.neighborFinset v).map
        ⟨fun u => (u, v), fun _ _ h => Prod.mk.inj h |>.1⟩ := by
      intro ⟨u, v⟩ hp
      simp only [S, Finset.mem_filter, Finset.mem_product] at hp
      simp only [Finset.mem_biUnion, Finset.mem_map,
        SimpleGraph.mem_neighborFinset]
      exact ⟨v, hp.1.2, u, hp.2.symm, rfl⟩
    calc S.card ≤ (Dᶜ.biUnion fun v => (G.neighborFinset v).map
            ⟨fun u => (u, v), fun _ _ h => Prod.mk.inj h |>.1⟩).card := Finset.card_le_card hsub
      _ ≤ ∑ v ∈ Dᶜ, ((G.neighborFinset v).map
            ⟨fun u => (u, v), fun _ _ h => Prod.mk.inj h |>.1⟩).card := Finset.card_biUnion_le
      _ = ∑ _v ∈ Dᶜ, r := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.card_map, G.card_neighborFinset_eq_degree, hReg v]
      _ = Dᶜ.card * r := by simp
  have hmul : D.card * r ≤ Dᶜ.card * r := hleft ▸ hright
  have hle : D.card ≤ Dᶜ.card := Nat.le_of_mul_le_mul_right hmul (by omega)
  have hsum : D.card + Dᶜ.card = Fintype.card V := Finset.card_add_card_compl D
  omega

/-- Every finite graph admits at least one independent dominating set (any maximal-cardinality
independent set is dominating). -/
theorem exists_isNIndepDominatingSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ D : Finset V, IsNIndepDominatingSet G D.card D := by
  classical
  let indeps := (Finset.univ : Finset V).powerset.filter fun D : Finset V =>
    G.IsIndepSet (D : Set V)
  have hne : indeps.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, ?_⟩⟩
    intro u hu; simp at hu
  obtain ⟨D, hD_mem, hD_max⟩ := indeps.exists_max_image Finset.card hne
  have hD_ind : G.IsIndepSet (D : Set V) := (Finset.mem_filter.mp hD_mem).2
  refine ⟨D, hD_ind, ?_, rfl⟩
  intro v
  by_cases hv : v ∈ (D : Set V)
  · exact Or.inl hv
  · right
    by_contra hnow
    have hnow' : ∀ w ∈ (D : Set V), ¬ G.Adj v w := fun w hw hadj => hnow ⟨w, hw, hadj⟩
    have hvF : v ∉ D := fun h => hv (Finset.mem_coe.mpr h)
    have hins_ind : G.IsIndepSet ((insert v D : Finset V) : Set V) := by
      intro x hx y hy hxy hadj
      rw [Finset.coe_insert, Set.mem_insert_iff] at hx hy
      rcases hx with rfl | hxD
      · rcases hy with rfl | hyD
        · exact hxy rfl
        · exact hnow' y hyD hadj
      · rcases hy with rfl | hyD
        · exact hnow' x hxD hadj.symm
        · exact hD_ind hxD hyD hxy hadj
    have hins_mem : insert v D ∈ indeps :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hins_ind⟩
    have hle := hD_max (insert v D) hins_mem
    rw [Finset.card_insert_of_notMem hvF] at hle
    omega

theorem two_mul_indepDominationNumber_le_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (hReg : ∀ v : V, G.degree v = r) (hr : 1 ≤ r) :
    2 * indepDominationNumber G ≤ Fintype.card V := by
  obtain ⟨D, hD⟩ := exists_isNIndepDominatingSet G
  have h1 : indepDominationNumber G ≤ D.card := Nat.sInf_le ⟨D, hD⟩
  have h2 : 2 * D.card ≤ Fintype.card V :=
    two_mul_indepSet_card_le_card G r hReg hr D hD.isIndep
  omega

/-- **Saturation Order Lower Bound for Open TxGraffiti Conjecture 3**:
For every finite `r`-regular graph `G` (`r ≥ 1`), `r * |V| ≤ (4r - 2) * μ*(G)`. -/
theorem tx_graffiti_3_saturation_order_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (hReg : ∀ v : V, G.degree v = r) (hr : 1 ≤ r) :
    r * Fintype.card V ≤ (4 * r - 2) * saturationNumber G := by
  obtain ⟨M₀, hM₀⟩ := exists_isMaximalEdgeMatching G
  have hsat_mem : saturationNumber G ∈
      {n | ∃ M : Finset (Sym2 V), IsMaximalEdgeMatching G M ∧ M.card = n} :=
    Nat.sInf_mem ⟨M₀.card, M₀, hM₀, rfl⟩
  obtain ⟨M, hM, hMcard⟩ := hsat_mem
  -- Let U be the vertices covered by M; then U.card ≤ 2 * M.card, and I = Uᶜ is independent!
  let U : Finset V := M.biUnion Sym2.toFinset
  have hsym2_le : ∀ e : Sym2 V, e.toFinset.card ≤ 2 := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      have heq : s(a, b).toFinset = ({a, b} : Finset V) := by
        ext z; simp
      rw [heq]
      exact le_trans (Finset.card_insert_le a {b}) (by simp)
  have hU_card : U.card ≤ 2 * M.card := by
    calc U.card ≤ ∑ e ∈ M, e.toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ M, 2 := Finset.sum_le_sum fun e _ => hsym2_le e
      _ = 2 * M.card := by simp [Nat.mul_comm]
  let I : Finset V := Uᶜ
  have hI_indep : G.IsIndepSet (I : Set V) := by
    intro a ha b hb _ hadj
    rw [Finset.mem_coe, Finset.mem_compl] at ha hb
    have he_not_M : s(a, b) ∉ M := by
      intro heM
      apply ha
      exact Finset.mem_biUnion.mpr ⟨s(a, b), heM, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left a b)⟩
    have hins : IsEdgeMatching G (insert s(a, b) M) := by
      refine ⟨?_, ?_⟩
      · intro e he
        rw [Finset.mem_insert] at he
        rcases he with rfl | heM
        · exact hadj
        · exact hM.1.1 e heM
      · intro e₁ he₁ e₂ he₂
        rw [Finset.mem_insert] at he₁ he₂
        rcases he₁ with rfl | he₁M
        · rcases he₂ with rfl | he₂M
          · exact Or.inl rfl
          · right
            intro w ⟨hw1, hw2⟩
            have hwU : w ∈ U :=
              Finset.mem_biUnion.mpr ⟨e₂, he₂M, Sym2.mem_toFinset.mpr hw2⟩
            rw [Sym2.mem_iff] at hw1
            rcases hw1 with rfl | rfl
            · exact ha hwU
            · exact hb hwU
        · rcases he₂ with rfl | he₂M
          · right
            intro w ⟨hw1, hw2⟩
            have hwU : w ∈ U :=
              Finset.mem_biUnion.mpr ⟨e₁, he₁M, Sym2.mem_toFinset.mpr hw1⟩
            rw [Sym2.mem_iff] at hw2
            rcases hw2 with rfl | rfl
            · exact ha hwU
            · exact hb hwU
          · exact hM.1.2 e₁ he₁M e₂ he₂M
    exact hM.2 s(a, b) hadj he_not_M hins
  -- Double-count edges between I and U: every x ∈ I sends r edges to U,
  -- while every u ∈ U has at least one neighbor in U (its M-partner!), so sends ≤ r - 1 edges to I!
  let S : Finset (V × V) := (I ×ˢ U).filter fun p => G.Adj p.1 p.2
  have hS_left : S.card = I.card * r := by
    have hbij : S = I.biUnion fun x => (G.neighborFinset x).map
        ⟨fun u => (x, u), fun _ _ h => Prod.mk.inj h |>.2⟩ := by
      ext ⟨x, u⟩
      simp only [S, I, Finset.mem_filter, Finset.mem_product, Finset.mem_compl,
        Finset.mem_biUnion, Finset.mem_map,
        SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨⟨hx, _⟩, hxu⟩
        exact ⟨x, hx, u, hxu, rfl⟩
      · rintro ⟨x', hx', u', hxu', hpair⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        refine ⟨⟨hx', ?_⟩, hxu'⟩
        by_contra hu_not_U
        exact hI_indep (Finset.mem_coe.mpr (Finset.mem_compl.mpr hx'))
          (Finset.mem_coe.mpr (Finset.mem_compl.mpr hu_not_U)) (G.ne_of_adj hxu') hxu'
    rw [hbij, Finset.card_biUnion]
    · trans (∑ _x ∈ I, r)
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.card_map, G.card_neighborFinset_eq_degree, hReg x]
      · simp
    · intro x₁ _ x₂ _ hne
      refine Finset.disjoint_left.mpr ?_
      intro p hp1 hp2
      rw [Finset.mem_map] at hp1 hp2
      obtain ⟨u₁, -, heq1⟩ := hp1
      obtain ⟨u₂, -, heq2⟩ := hp2
      exact hne ((Prod.mk.inj (heq1.trans heq2.symm)).1)
  have hU_partner : ∀ u ∈ U, ∃ w ∈ U, G.Adj u w := by
    intro u hu
    rw [Finset.mem_biUnion] at hu
    obtain ⟨e, heM, hue⟩ := hu
    have hedge := hM.1.1 e heM
    induction e using Sym2.ind with
    | _ a b =>
      rw [Sym2.mem_toFinset, Sym2.mem_iff] at hue
      rcases hue with rfl | rfl
      · exact ⟨b, Finset.mem_biUnion.mpr ⟨s(u, b), heM,
          Sym2.mem_toFinset.mpr (Sym2.mem_mk_right u b)⟩, hedge⟩
      · exact ⟨a, Finset.mem_biUnion.mpr ⟨s(a, u), heM,
          Sym2.mem_toFinset.mpr (Sym2.mem_mk_left a u)⟩, hedge.symm⟩
  have hS_right : S.card ≤ U.card * (r - 1) := by
    have hsub : S ⊆ U.biUnion fun u => ((G.neighborFinset u ∩ I).map
        ⟨fun x => (x, u), fun _ _ h => Prod.mk.inj h |>.1⟩) := by
      intro ⟨x, u⟩ hp
      simp only [S, Finset.mem_filter, Finset.mem_product] at hp
      simp only [Finset.mem_biUnion, Finset.mem_map, Finset.mem_inter,
        SimpleGraph.mem_neighborFinset]
      exact ⟨u, hp.1.2, x, ⟨hp.2.symm, hp.1.1⟩, rfl⟩
    calc S.card ≤ (U.biUnion fun u => ((G.neighborFinset u ∩ I).map
            ⟨fun x => (x, u), fun _ _ h => Prod.mk.inj h |>.1⟩)).card := Finset.card_le_card hsub
      _ ≤ ∑ u ∈ U, ((G.neighborFinset u ∩ I).map
            ⟨fun x => (x, u), fun _ _ h => Prod.mk.inj h |>.1⟩).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ U, (r - 1) := by
          refine Finset.sum_le_sum fun u hu => ?_
          rw [Finset.card_map]
          obtain ⟨w, hwU, huw⟩ := hU_partner u hu
          have hw_nbr : w ∈ G.neighborFinset u := (G.mem_neighborFinset u w).mpr huw
          have hw_not_I : w ∉ G.neighborFinset u ∩ I := by
            intro hmem
            exact (Finset.mem_compl.mp (Finset.mem_inter.mp hmem).2) hwU
          have hins_sub : insert w (G.neighborFinset u ∩ I) ⊆ G.neighborFinset u := by
            intro z hz
            rw [Finset.mem_insert] at hz
            rcases hz with rfl | hz'
            · exact hw_nbr
            · exact (Finset.mem_inter.mp hz').1
          have hc := Finset.card_le_card hins_sub
          rw [Finset.card_insert_of_notMem hw_not_I, G.card_neighborFinset_eq_degree, hReg u] at hc
          omega
      _ = U.card * (r - 1) := by simp
  have hIU : I.card * r ≤ U.card * (r - 1) := hS_left ▸ hS_right
  have htot : U.card + I.card = Fintype.card V := Finset.card_add_card_compl U
  rw [← hMcard]
  cases r with
  | zero => omega
  | succ r' =>
    have h4 : 4 * (r' + 1) - 2 = 4 * r' + 2 := by omega
    simp only [Nat.add_sub_cancel] at hIU
    rw [h4]
    nlinarith

/-- **Universal Regular-Graph Factor-2 Bound on Open TxGraffiti Conjecture 3**:
For every finite `r`-regular graph `G` (`r ≥ 1`), `r * i(G) ≤ (2r - 1) * μ*(G)`
(so `i(G) < 2 * μ*(G)` unconditionally across all degrees `r ≥ 1`). -/
theorem tx_graffiti_3_universal_ratio_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (hReg : ∀ v : V, G.degree v = r) (hr : 1 ≤ r) :
    r * indepDominationNumber G ≤ (2 * r - 1) * saturationNumber G := by
  have h1 : 2 * indepDominationNumber G ≤ Fintype.card V :=
    two_mul_indepDominationNumber_le_card G r hReg hr
  have h2 : r * Fintype.card V ≤ (4 * r - 2) * saturationNumber G :=
    tx_graffiti_3_saturation_order_bound G r hReg hr
  cases r with
  | zero => omega
  | succ r' =>
    have h4 : 4 * (r' + 1) - 2 = 2 * (2 * r' + 1) := by omega
    have h2r : 2 * (r' + 1) - 1 = 2 * r' + 1 := by omega
    rw [h4] at h2
    rw [h2r]
    nlinarith

-- ============================================================================
-- 3. Open WOWII Conjecture 392e (`WrittenOnTheWallII/GraphConjecture392e.lean`)
-- ============================================================================

/-- **Vertex-Cover 2-Domination Theorem**:
For every finite simple graph `G` and every vertex cover `C` (`∀ u v, G.Adj u v → u ∈ C ∨ v ∈ C`),
`C ∪ {v | deg(v) ≤ 1}` is a 2-dominating set of `G`, yielding `γ₂(G) ≤ |C| + |{v | deg(v) ≤ 1}|`. -/
theorem wow2_392e_vertex_cover_bound {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (C : Finset α) (hVC : ∀ u v : α, G.Adj u v → u ∈ C ∨ v ∈ C) :
    kDominationNumber G 2 ≤
      C.card + (Finset.univ.filter fun v : α => G.degree v ≤ 1).card := by
  let A1 : Finset α := Finset.univ.filter fun v : α => G.degree v ≤ 1
  let D : Finset α := C ∪ A1
  have h2dom : IsKDominating G 2 D := by
    intro v hvD
    have hvC : v ∉ C := fun h => hvD (Finset.mem_union_left _ h)
    have hvA1 : v ∉ A1 := fun h => hvD (Finset.mem_union_right _ h)
    simp only [A1, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hvA1
    have hsub : G.neighborFinset v ⊆ D.filter (G.Adj v) := by
      intro w hw
      have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hw
      have hwC : w ∈ C := (hVC v w hvw).resolve_left hvC
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hwC, hvw⟩
    calc 2 ≤ G.degree v := hvA1
      _ = (G.neighborFinset v).card := (G.card_neighborFinset_eq_degree v).symm
      _ ≤ (D.filter (G.Adj v)).card := Finset.card_le_card hsub
  calc kDominationNumber G 2 ≤ D.card := Nat.sInf_le ⟨D, h2dom, rfl⟩
    _ ≤ C.card + A1.card := Finset.card_union_le C A1

/-- **König `δ(G) = 1` Regime Theorem for Open WOWII Conjecture 392e**:
Whenever `G.minDegree = 1` and `G` admits a vertex cover `C` of size `≤ μ_G`
(which holds by König's theorem with `|C| = μ(G)` for every nontrivial connected bipartite graph
with `δ(G) = 1`, including all trees on `n > 2` vertices), WOWII Conjecture 392e holds. -/
theorem wow2_392e_of_minDegree_one_and_konig {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (hmin : G.minDegree = 1)
    (C : Finset α) (hVC : ∀ u v : α, G.Adj u v → u ∈ C ∨ v ∈ C)
    (muG muNA2 : ℕ) (hKonig : C.card ≤ muG) :
    let Ad := Finset.univ.filter fun v : α => G.degree v = G.minDegree
    kDominationNumber G 2 ≤ muG + muNA2 + Ad.card := by
  intro Ad
  have hle := wow2_392e_vertex_cover_bound G C hVC
  have hA1_eq_Ad : (Finset.univ.filter fun v : α => G.degree v ≤ 1) = Ad := by
    ext v
    simp only [Ad, Finset.mem_filter, Finset.mem_univ, true_and, hmin]
    have hge : 1 ≤ G.degree v := hmin ▸ G.minDegree_le_degree v
    omega
  rw [hA1_eq_Ad] at hle
  omega

-- ============================================================================
-- 4. Open OEIS A076495 (`OEIS/76495.lean`: `σ₁(x) mod x = 5` Has No Solution)
-- ============================================================================

/-- **Infinite Prime-Power Obstruction on Open OEIS A076495**:
No prime power `p^k` (`p` prime, `k ∈ ℕ`) ever satisfies `σ₁(p^k) mod p^k = 5`. -/
theorem oeis_a76495_prime_power_obstruction (p k : ℕ) (hp : Nat.Prime p) :
    ((ArithmeticFunction.sigma 1) (p ^ k)) % (p ^ k) ≠ 5 := by
  have hp2 : 2 ≤ p := hp.two_le
  rcases k with _ | _ | _ | m
  · -- k = 0: sigma 1 (p^0) % (p^0) = 1 % 1 = 0 ≠ 5
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
    simp
  · -- k = 1: (1 + p) % p = 1 % p ≤ 1 ≠ 5
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, pow_one]
    have hmod : (1 + p) % p = 1 % p := Nat.add_mod_right 1 p
    have hlt : 1 % p < 2 := lt_of_le_of_lt (Nat.mod_le 1 p) (by decide)
    omega
  · -- k = 2: (1 + p + p^2) % p^2 = 1 + p; if 1 + p = 5 then p = 4, not prime!
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, pow_one]
    have hlt : 1 + p < p ^ 2 := by nlinarith
    have hmod : (1 + p + p ^ 2) % (p ^ 2) = 1 + p := by
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    rw [hmod]
    intro heq
    have hp4 : p = 4 := by omega
    subst hp4
    exact absurd hp (by decide)
  · -- k = m + 3 ≥ 3: S = ∑_{j < m+3} p^j satisfies 7 ≤ S < p^(m+3), so mod is S ≥ 7 ≠ 5!
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
    rw [Finset.sum_range_succ]
    have hgeom_all : ∀ N : ℕ, (p - 1) * (∑ j ∈ Finset.range N, p ^ j) + 1 = p ^ N := by
      intro N
      induction N with
      | zero => simp
      | succ t ih =>
        rw [Finset.sum_range_succ, Nat.mul_add, pow_succ]
        have h1 : (p - 1) * p ^ t + p ^ t = p ^ t * p := by
          cases p with
          | zero => omega
          | succ p' =>
            simp only [Nat.add_sub_cancel]
            ring
        linarith
    set S := ∑ j ∈ Finset.range (m + 3), p ^ j
    have hgeom : (p - 1) * S + 1 = p ^ (m + 3) := hgeom_all (m + 3)
    have hS_lt : S < p ^ (m + 3) := by
      have h1 : 1 * S ≤ (p - 1) * S := Nat.mul_le_mul_right S (by omega)
      omega
    have hS_ge7 : 7 ≤ S := by
      have hsub : ({0, 1, 2} : Finset ℕ) ⊆ Finset.range (m + 3) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_range]
        rcases hx with rfl | rfl | rfl <;> omega
      have hsum_le : ∑ j ∈ ({0, 1, 2} : Finset ℕ), p ^ j ≤ S :=
        Finset.sum_le_sum_of_subset hsub
      have hval : ∑ j ∈ ({0, 1, 2} : Finset ℕ), p ^ j = 1 + p + p ^ 2 := by
        simp [pow_zero, pow_one]
        ring
      nlinarith
    have hmod : (S + p ^ (m + 3)) % p ^ (m + 3) = S := by
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hS_lt]
    rw [hmod]
    omega

-- ============================================================================
-- 5. Open Erdős Problems 849, 1094, and 383 (`ErdosProblems/*.lean`)
-- ============================================================================

/-- **Open Erdős Problem 849 (`ErdosProblems/849.lean`) - Complete Frontier `1 ≤ t ≤ 4`**:
For every `t ∈ {1, 2, 3, 4}`, there exists `a : ℕ` (`a ∈ {2, 6, 120, 3003}`) such that
`{n : ℕ | ∃ k ≥ 1, 2 * k ≤ n ∧ n.choose k = a}.ncard = t`. -/
theorem erdos_849_frontier_t_le_four (t : ℕ) (ht1 : 1 ≤ t) (ht4 : t ≤ 4) :
    ∃ a : ℕ, {n : ℕ | ∃ k ≥ 1, 2 * k ≤ n ∧ Nat.choose n k = a}.ncard = t := by
  have ht_cases : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
  rcases ht_cases with rfl | rfl | rfl | rfl
  · -- t = 1: witness a = 2 -> solution set {2}
    refine ⟨2, ?_⟩
    have hset : {n : ℕ | ∃ k ≥ 1, 2 * k ≤ n ∧ Nat.choose n k = 2} =
        (({2} : Finset ℕ) : Set ℕ) := by
      ext n
      simp only [Set.mem_ofPred, Finset.coe_singleton, Set.mem_singleton_iff]
      constructor
      · rintro ⟨k, hk1, h2k, hch⟩
        by_cases hk2 : 2 ≤ k
        · have hc1 : (4).choose 2 ≤ (2 * k).choose k := by
            simpa [Nat.centralBinom_eq_two_mul_choose] using
              Nat.centralBinom_strictMono.monotone hk2
          have hc2 : (2 * k).choose k ≤ n.choose k := Nat.choose_le_choose k h2k
          have h6 : 6 ≤ (4).choose 2 := by decide
          omega
        · have hkeq : k = 1 := by omega
          subst hkeq
          simpa [Nat.choose_one_right] using hch
      · rintro rfl
        exact ⟨1, le_rfl, by omega, by decide⟩
    rw [hset, Set.ncard_coe_finset]
    decide
  · -- t = 2: witness a = 6 -> solution set {4, 6}
    refine ⟨6, ?_⟩
    have hset : {n : ℕ | ∃ k ≥ 1, 2 * k ≤ n ∧ Nat.choose n k = 6} =
        (({4, 6} : Finset ℕ) : Set ℕ) := by
      ext n
      simp only [Set.mem_ofPred, Finset.coe_insert, Finset.coe_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨k, hk1, h2k, hch⟩
        by_cases hk3 : 3 ≤ k
        · have hc1 : (6).choose 3 ≤ (2 * k).choose k := by
            simpa [Nat.centralBinom_eq_two_mul_choose] using
              Nat.centralBinom_strictMono.monotone hk3
          have hc2 : (2 * k).choose k ≤ n.choose k := Nat.choose_le_choose k h2k
          have h20 : 20 ≤ (6).choose 3 := by decide
          omega
        · have hk_cases : k = 1 ∨ k = 2 := by omega
          rcases hk_cases with rfl | rfl
          · right; simpa [Nat.choose_one_right] using hch
          · left
            by_cases hn5 : 5 ≤ n
            · have h10 : (5).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 hn5
              have : 10 ≤ (5).choose 2 := by decide
              omega
            · omega
      · rintro (rfl | rfl)
        · exact ⟨2, by omega, by omega, by decide⟩
        · exact ⟨1, by omega, by omega, by decide⟩
    rw [hset, Set.ncard_coe_finset]
    decide
  · -- t = 3: witness a = 120 -> solution set {10, 16, 120}
    refine ⟨120, ?_⟩
    have hset : {n : ℕ | ∃ k ≥ 1, 2 * k ≤ n ∧ Nat.choose n k = 120} =
        (({10, 16, 120} : Finset ℕ) : Set ℕ) := by
      ext n
      simp only [Set.mem_ofPred, Finset.coe_insert, Finset.coe_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨k, hk1, h2k, hch⟩
        by_cases hk5 : 5 ≤ k
        · have hc1 : (10).choose 5 ≤ (2 * k).choose k := by
            simpa [Nat.centralBinom_eq_two_mul_choose] using
              Nat.centralBinom_strictMono.monotone hk5
          have hc2 : (2 * k).choose k ≤ n.choose k := Nat.choose_le_choose k h2k
          have h252 : 252 ≤ (10).choose 5 := by decide
          omega
        · have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
          rcases hk_cases with rfl | rfl | rfl | rfl
          · right; right; simpa [Nat.choose_one_right] using hch
          · right; left
            by_cases hn17 : 17 ≤ n
            · have hge := Nat.choose_le_choose 2 hn17
              have : (17).choose 2 = 136 := by decide
              omega
            · by_cases hn15 : n ≤ 15
              · have hle := Nat.choose_le_choose 2 hn15
                have : (15).choose 2 = 105 := by decide
                omega
              · omega
          · left
            by_cases hn11 : 11 ≤ n
            · have hge := Nat.choose_le_choose 3 hn11
              have : (11).choose 3 = 165 := by decide
              omega
            · by_cases hn9 : n ≤ 9
              · have hle := Nat.choose_le_choose 3 hn9
                have : (9).choose 3 = 84 := by decide
                omega
              · omega
          · exfalso
            by_cases hn9 : 9 ≤ n
            · have hge := Nat.choose_le_choose 4 hn9
              have : (9).choose 4 = 126 := by decide
              omega
            · have hn8 : n ≤ 8 := by omega
              have hle := Nat.choose_le_choose 4 hn8
              have : (8).choose 4 = 70 := by decide
              omega
      · rintro (rfl | rfl | rfl)
        · exact ⟨3, by omega, by omega, by decide⟩
        · exact ⟨2, by omega, by omega, by decide⟩
        · exact ⟨1, by omega, by omega, Nat.choose_one_right 120⟩
    rw [hset, Set.ncard_coe_finset]
    decide
  · -- t = 4: Singmaster witness a = 3003 -> solution set {14, 15, 78, 3003}
    refine ⟨3003, ?_⟩
    have hset : {n : ℕ | ∃ k ≥ 1, 2 * k ≤ n ∧ Nat.choose n k = 3003} =
        (({14, 15, 78, 3003} : Finset ℕ) : Set ℕ) := by
      ext n
      simp only [Set.mem_ofPred, Finset.coe_insert, Finset.coe_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨k, hk1, h2k, hch⟩
        by_cases hk7 : 7 ≤ k
        · have hc1 : (14).choose 7 ≤ (2 * k).choose k := by
            simpa [Nat.centralBinom_eq_two_mul_choose] using
              Nat.centralBinom_strictMono.monotone hk7
          have hc2 : (2 * k).choose k ≤ n.choose k := Nat.choose_le_choose k h2k
          have h3432 : 3432 ≤ (14).choose 7 := by decide
          omega
        · have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
          rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl
          · right; right; right; simpa [Nat.choose_one_right] using hch
          · right; right; left
            by_cases hn79 : 79 ≤ n
            · have hge := Nat.choose_le_choose 2 hn79
              have : (79).choose 2 = 3081 := by rw [Nat.choose_two_right]
              omega
            · by_cases hn77 : n ≤ 77
              · have hle := Nat.choose_le_choose 2 hn77
                have : (77).choose 2 = 2926 := by rw [Nat.choose_two_right]
                omega
              · omega
          · exfalso
            by_cases hn28 : 28 ≤ n
            · have hge := Nat.choose_le_choose 3 hn28
              have : (28).choose 3 = 3276 := by decide
              omega
            · have hn27 : n ≤ 27 := by omega
              have hle := Nat.choose_le_choose 3 hn27
              have : (27).choose 3 = 2925 := by decide
              omega
          · exfalso
            by_cases hn18 : 18 ≤ n
            · have hge := Nat.choose_le_choose 4 hn18
              have : (18).choose 4 = 3060 := by decide
              omega
            · have hn17 : n ≤ 17 := by omega
              have hle := Nat.choose_le_choose 4 hn17
              have : (17).choose 4 = 2380 := by decide
              omega
          · right; left
            by_cases hn16 : 16 ≤ n
            · have hge := Nat.choose_le_choose 5 hn16
              have : (16).choose 5 = 4368 := by decide
              omega
            · by_cases hn14 : n ≤ 14
              · have hle := Nat.choose_le_choose 5 hn14
                have : (14).choose 5 = 2002 := by decide
                omega
              · omega
          · left
            by_cases hn15 : 15 ≤ n
            · have hge := Nat.choose_le_choose 6 hn15
              have : (15).choose 6 = 5005 := by decide
              omega
            · by_cases hn13 : n ≤ 13
              · have hle := Nat.choose_le_choose 6 hn13
                have : (13).choose 6 = 1716 := by decide
                omega
              · omega
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨6, by omega, by omega, by decide⟩
        · exact ⟨5, by omega, by omega, by decide⟩
        · exact ⟨2, by omega, by omega, by rw [Nat.choose_two_right]⟩
        · exact ⟨1, by omega, by omega, Nat.choose_one_right 3003⟩
    rw [hset, Set.ncard_coe_finset]
    decide

/-- **Open Erdős Problem 1094 (`ErdosProblems/1094.lean`) - Zero Exceptions for `k = 1` & `k = 2`**:
Across all infinitely many `n ≥ 2k`, `(n.choose k).minFac ≤ max (n / k) k` holds without exception
for `k = 1` and `k = 2`, whereas sporadic exceptions `(7, 3)` and `(13, 4)` occur for `k ≥ 3`. -/
theorem erdos_1094_k_one_and_two_zero_exceptions :
    (∀ n : ℕ, 2 ≤ n → (n.choose 1).minFac ≤ max (n / 1) 1) ∧
    (∀ n : ℕ, 4 ≤ n → (n.choose 2).minFac ≤ max (n / 2) 2) ∧
    ((7 : ℕ).choose 3).minFac > max (7 / 3) 3 ∧
    ((13 : ℕ).choose 4).minFac > max (13 / 4) 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn
    rw [Nat.choose_one_right, Nat.div_one]
    exact le_trans (Nat.minFac_le (by omega)) (le_max_left n 1)
  · intro n hn
    have hm2 : 2 ≤ n / 2 := by omega
    have hdvd : (n / 2) ∣ n.choose 2 := by
      rw [Nat.choose_two_right]
      rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
      · refine ⟨n - 1, ?_⟩
        have hn_eq : n = 2 * (n / 2) := by omega
        have hmul : n * (n - 1) = 2 * ((n / 2) * (n - 1)) := by
          calc n * (n - 1) = (2 * (n / 2)) * (n - 1) := by rw [← hn_eq]
            _ = 2 * ((n / 2) * (n - 1)) := by ring
        rw [hmul, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      · refine ⟨n, ?_⟩
        have hn1_eq : n - 1 = 2 * (n / 2) := by omega
        have hmul : n * (n - 1) = 2 * ((n / 2) * n) := by
          calc n * (n - 1) = n * (2 * (n / 2)) := by rw [hn1_eq]
            _ = 2 * ((n / 2) * n) := by ring
        rw [hmul, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    exact le_trans (Nat.minFac_le_of_dvd hm2 hdvd) (le_max_left (n / 2) 2)
  · have hc35 : (7 : ℕ).choose 3 = 35 := by decide
    rw [hc35]
    have hp : Nat.Prime (Nat.minFac 35) := Nat.minFac_prime (by decide)
    have hd : Nat.minFac 35 ∣ 35 := Nat.minFac_dvd 35
    have h2 : 2 ≤ Nat.minFac 35 := hp.two_le
    have hno : ∀ q : ℕ, 2 ≤ q → q < 5 → ¬ (q ∣ 35) := by decide
    have hge5 : 5 ≤ Nat.minFac 35 := by
      by_contra hlt
      exact hno (Nat.minFac 35) h2 (by omega) hd
    have hmax : max (7 / 3) 3 = 3 := by decide
    omega
  · have hc715 : (13 : ℕ).choose 4 = 715 := by decide
    rw [hc715]
    have hp : Nat.Prime (Nat.minFac 715) := Nat.minFac_prime (by decide)
    have hd : Nat.minFac 715 ∣ 715 := Nat.minFac_dvd 715
    have h2 : 2 ≤ Nat.minFac 715 := hp.two_le
    have hno : ∀ q : ℕ, 2 ≤ q → q < 5 → ¬ (q ∣ 715) := by decide
    have hge5 : 5 ≤ Nat.minFac 715 := by
      by_contra hlt
      exact hno (Nat.minFac 715) h2 (by omega) hd
    have hmax : max (13 / 4) 4 = 4 := by decide
    omega

/-- **Open Erdős Problem 383 (`ErdosProblems/383.lean`) - `k = 0` Infinite Family and `k = 1`
Negative-Pell Prime Reduction**:
1. At `k = 0`, infinitely many primes `p` have `p` as the unique largest prime divisor of `p²`.
2. At `k = 1`, for every prime `p > 2` satisfying the negative Pell equation `p² + 1 = 2y²` (`y ≥ 1`),
   every prime divisor `q` of `p²(p² + 1)` satisfies `q ≤ p` (attained at `q = p`, e.g. `p = 7, 41, 239`). -/
theorem erdos_383_k0_and_k1_pell_reduction :
    (∀ N : ℕ, ∃ p ≥ N, Nat.Prime p ∧ ∀ q : ℕ, Nat.Prime q → q ∣ p ^ 2 → q ≤ p) ∧
    (∀ p y : ℕ, Nat.Prime p → 2 < p → 1 ≤ y → p ^ 2 + 1 = 2 * y ^ 2 →
      p ∣ p ^ 2 * (p ^ 2 + 1) ∧
      ∀ q : ℕ, Nat.Prime q → q ∣ p ^ 2 * (p ^ 2 + 1) → q ≤ p) := by
  refine ⟨?_, ?_⟩
  · intro N
    obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes N
    refine ⟨p, hpN, hp, ?_⟩
    intro q hq hqdvd
    have hqp : q ∣ p := hq.dvd_of_dvd_pow hqdvd
    rcases hp.eq_one_or_self_of_dvd q hqp with h1 | rfl
    · exact absurd h1 hq.ne_one
    · exact le_rfl
  · intro p y hp hp2 hy1 hpell
    refine ⟨dvd_mul_of_dvd_left (dvd_pow_self p (by decide)) _, ?_⟩
    intro q hq hqdvd
    have hylt : y < p := by nlinarith
    rcases hq.dvd_mul.mp hqdvd with hqp2 | hqp21
    · have hqp : q ∣ p := hq.dvd_of_dvd_pow hqp2
      rcases hp.eq_one_or_self_of_dvd q hqp with h1 | rfl
      · exact absurd h1 hq.ne_one
      · exact le_rfl
    · rw [hpell] at hqp21
      rcases hq.dvd_mul.mp hqp21 with hq2 | hqy2
      · have hle2 : q ≤ 2 := Nat.le_of_dvd (by decide) hq2
        omega
      · have hqy : q ∣ y := hq.dvd_of_dvd_pow hqy2
        have hley : q ≤ y := Nat.le_of_dvd (by omega) hqy
        omega


end OpenConjectureProofs
