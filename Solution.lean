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

Self-contained Mathlib-only Lean 4.36.0 proofs of:

1. **Written on the Wall II Conjecture 402** (`wow2Family_conjecture402_invariants`,
   `wow2_conjecture402_unbounded_violation`, `not_wow2_conjecture402`), using the infinite
   connected parametric family `wow2Family m` (`m ≥ 1`) with exact degree computations.
2. **TxGraffiti Conjecture 3** (`tx_graffiti_conjecture_3_deg_one`,
   `tx_graffiti_3_universal_ratio_bound`), using double counting between independent sets,
   maximal edge matchings, and their complements.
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
-- 1. Exact Degree & WOWII Conjecture 402 Invariants for `wow2Family m`
-- ============================================================================

private def wow2Hub (m : ℕ) : Wow2Vert m := Sum.inl ()

private def wow2TriVert (m : ℕ) (p : Fin m × Bool) : Wow2Vert m := Sum.inr (Sum.inl p)

private def wow2BridgeVert (m : ℕ) (j : Fin 3) : Wow2Vert m := Sum.inr (Sum.inr (Sum.inl j))

private def wow2InnerVert (m : ℕ) (r : Fin (2 * m + 1)) : Wow2Vert m := Sum.inr (Sum.inr (Sum.inr r))

private lemma wow2Family_card (m : ℕ) :
    Fintype.card (Wow2Vert m) = 4 * m + 5 := by
  simp [Wow2Vert]
  omega

private lemma wow2Family_degree_hub (m : ℕ) :
    (wow2Family m).degree (Sum.inl ()) = 2 * m + 3 := by
  rw [← (wow2Family m).card_neighborFinset_eq_degree]
  let S : Finset (Wow2Vert m) :=
    (Finset.univ.image (wow2TriVert m)) ∪ (Finset.univ.image (wow2BridgeVert m))
  have heq : (wow2Family m).neighborFinset (Sum.inl ()) = S := by
    ext v
    rw [(wow2Family m).mem_neighborFinset]
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      wow2TriVert, wow2BridgeVert]
    rcases v with ⟨⟩ | p | j | r
    · simp [wow2FamilyAdj]
    · simp [wow2FamilyAdj]
    · simp [wow2FamilyAdj]
    · simp [wow2FamilyAdj]
  rw [heq]
  have hdisj : Disjoint (Finset.univ.image (wow2TriVert m))
      (Finset.univ.image (wow2BridgeVert m)) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx1 hx2
    rw [Finset.mem_image] at hx1 hx2
    obtain ⟨p, -, rfl⟩ := hx1
    obtain ⟨j, -, hj⟩ := hx2
    simp [wow2TriVert, wow2BridgeVert] at hj
  have hinj1 : Function.Injective (wow2TriVert m) := by
    intro a b h; simp [wow2TriVert] at h; exact h
  have hinj2 : Function.Injective (wow2BridgeVert m) := by
    intro a b h; simp [wow2BridgeVert] at h; exact h
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hinj1,
    Finset.card_image_of_injective _ hinj2]
  simp
  omega

private lemma wow2Family_degree_tri (m : ℕ) (p : Fin m × Bool) :
    (wow2Family m).degree (Sum.inr (Sum.inl p)) = 2 := by
  rw [← (wow2Family m).card_neighborFinset_eq_degree]
  let q : Fin m × Bool := (p.1, !p.2)
  have heq : (wow2Family m).neighborFinset (Sum.inr (Sum.inl p)) =
      ({Sum.inl (), Sum.inr (Sum.inl q)} : Finset (Wow2Vert m)) := by
    ext v
    rw [(wow2Family m).mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases p with ⟨pi, pb⟩
    rcases v with ⟨⟩ | ⟨vi, vb⟩ | j | r
    · simp [wow2FamilyAdj]
    · simp only [wow2FamilyAdj, ne_eq, Sum.inr.injEq, Sum.inl.injEq,
        Prod.mk.injEq, q, reduceCtorEq, false_or]
      constructor
      · rintro ⟨hne, hfst⟩
        refine ⟨hfst.symm, ?_⟩
        cases pb <;> cases vb <;> simp_all
      · rintro ⟨rfl, rfl⟩
        refine ⟨?_, rfl⟩
        cases pb <;> simp
    · simp [wow2FamilyAdj]
    · simp [wow2FamilyAdj]
  rw [heq, Finset.card_pair (by simp)]

private lemma wow2Family_degree_bridge (m : ℕ) (j : Fin 3) :
    (wow2Family m).degree (Sum.inr (Sum.inr (Sum.inl j))) = 2 * m + 4 := by
  rw [← (wow2Family m).card_neighborFinset_eq_degree]
  let S1 : Finset (Wow2Vert m) := {Sum.inl ()}
  let S2 : Finset (Wow2Vert m) := (Finset.univ.erase j).image (wow2BridgeVert m)
  let S3 : Finset (Wow2Vert m) := Finset.univ.image (wow2InnerVert m)
  have heq : (wow2Family m).neighborFinset (Sum.inr (Sum.inr (Sum.inl j))) =
      S1 ∪ (S2 ∪ S3) := by
    ext v
    rw [(wow2Family m).mem_neighborFinset]
    simp only [S1, S2, S3, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_erase, Finset.mem_univ, and_true, wow2BridgeVert, wow2InnerVert]
    rcases v with ⟨⟩ | p | j' | r
    · simp [wow2FamilyAdj]
    · simp [wow2FamilyAdj]
    · constructor
      · rintro ⟨hne, -⟩
        right; left
        refine ⟨j', ?_, rfl⟩
        intro hj; exact hne (by subst hj; rfl)
      · rintro (h | ⟨j'', hne, heqj⟩ | ⟨r, hr⟩)
        · simp at h
        · simp only [Sum.inr.injEq, Sum.inl.injEq] at heqj
          subst heqj
          exact ⟨by intro h; simp at h; exact hne h.symm, trivial⟩
        · simp at hr
    · simp [wow2FamilyAdj]
  rw [heq]
  have hd23 : Disjoint S2 S3 := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx2 hx3
    simp only [S2, S3, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hx2 hx3
    obtain ⟨j', -, rfl⟩ := hx2
    obtain ⟨r, -, hr⟩ := hx3
    simp [wow2BridgeVert, wow2InnerVert] at hr
  have hd1 : Disjoint S1 (S2 ∪ S3) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx1 hx23
    simp only [S1, Finset.mem_singleton] at hx1
    subst hx1
    simp only [S2, S3, Finset.mem_union, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
      and_true, wow2BridgeVert, wow2InnerVert] at hx23
    rcases hx23 with ⟨_, -, h⟩ | ⟨_, h⟩ <;> simp at h
  have hinjB : Function.Injective (wow2BridgeVert m) := by
    intro a b h; simp [wow2BridgeVert] at h; exact h
  have hinjI : Function.Injective (wow2InnerVert m) := by
    intro a b h; simp [wow2InnerVert] at h; exact h
  rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd23]
  simp only [S1, S2, S3, Finset.card_singleton, Finset.card_image_of_injective _ hinjB,
    Finset.card_image_of_injective _ hinjI, Finset.card_erase_of_mem (Finset.mem_univ j),
    Finset.card_fin]
  omega

private lemma wow2Family_degree_inner (m : ℕ) (r : Fin (2 * m + 1)) :
    (wow2Family m).degree (Sum.inr (Sum.inr (Sum.inr r))) = 2 * m + 3 := by
  rw [← (wow2Family m).card_neighborFinset_eq_degree]
  let S1 : Finset (Wow2Vert m) := Finset.univ.image (wow2BridgeVert m)
  let S2 : Finset (Wow2Vert m) := (Finset.univ.erase r).image (wow2InnerVert m)
  have heq : (wow2Family m).neighborFinset (Sum.inr (Sum.inr (Sum.inr r))) =
      S1 ∪ S2 := by
    ext v
    rw [(wow2Family m).mem_neighborFinset]
    simp only [S1, S2, Finset.mem_union, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
      true_and, and_true, wow2BridgeVert, wow2InnerVert]
    rcases v with ⟨⟩ | p | j | r'
    · simp [wow2FamilyAdj]
    · simp [wow2FamilyAdj]
    · simp [wow2FamilyAdj]
    · constructor
      · rintro ⟨hne, -⟩
        right
        refine ⟨r', ?_, rfl⟩
        intro hr; exact hne (by subst hr; rfl)
      · rintro (⟨j, hj⟩ | ⟨r'', hne, heqr⟩)
        · simp at hj
        · simp only [Sum.inr.injEq] at heqr
          subst heqr
          exact ⟨by intro h; simp at h; exact hne h.symm, trivial⟩
  rw [heq]
  have hdisj : Disjoint S1 S2 := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx1 hx2
    simp only [S1, S2, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, true_and,
      and_true] at hx1 hx2
    obtain ⟨j, rfl⟩ := hx1
    obtain ⟨r', -, hr⟩ := hx2
    simp [wow2BridgeVert, wow2InnerVert] at hr
  have hinjB : Function.Injective (wow2BridgeVert m) := by
    intro a b h; simp [wow2BridgeVert] at h; exact h
  have hinjI : Function.Injective (wow2InnerVert m) := by
    intro a b h; simp [wow2InnerVert] at h; exact h
  rw [Finset.card_union_of_disjoint hdisj]
  simp only [S1, S2, Finset.card_image_of_injective _ hinjB,
    Finset.card_image_of_injective _ hinjI, Finset.card_erase_of_mem (Finset.mem_univ r),
    Finset.card_fin]
  omega

private lemma wow2Family_minDegree (m : ℕ) (hm : 1 ≤ m) :
    (wow2Family m).minDegree = 2 := by
  let p0 : Fin m × Bool := (⟨0, by omega⟩, false)
  have hle : (wow2Family m).minDegree ≤ 2 := by
    calc (wow2Family m).minDegree
        ≤ (wow2Family m).degree (Sum.inr (Sum.inl p0)) := (wow2Family m).minDegree_le_degree _
      _ = 2 := wow2Family_degree_tri m p0
  have hge : 2 ≤ (wow2Family m).minDegree := by
    have : Nonempty (Wow2Vert m) := ⟨Sum.inl ()⟩
    obtain ⟨v, hv⟩ := (wow2Family m).exists_minimal_degree_vertex
    rw [hv]
    rcases v with ⟨⟩ | p | j | r
    · rw [wow2Family_degree_hub]; omega
    · rw [wow2Family_degree_tri]
    · rw [wow2Family_degree_bridge]; omega
    · rw [wow2Family_degree_inner]; omega
  omega

private lemma wow2Family_maxDegree (m : ℕ) (hm : 1 ≤ m) :
    (wow2Family m).maxDegree = 2 * m + 4 := by
  let j0 : Fin 3 := ⟨0, by omega⟩
  have hge : 2 * m + 4 ≤ (wow2Family m).maxDegree := by
    calc 2 * m + 4
        = (wow2Family m).degree (Sum.inr (Sum.inr (Sum.inl j0))) :=
          (wow2Family_degree_bridge m j0).symm
      _ ≤ (wow2Family m).maxDegree := (wow2Family m).degree_le_maxDegree _
  have hle : (wow2Family m).maxDegree ≤ 2 * m + 4 := by
    have : Nonempty (Wow2Vert m) := ⟨Sum.inl ()⟩
    obtain ⟨v, hv⟩ := (wow2Family m).exists_maximal_degree_vertex
    rw [hv]
    rcases v with ⟨⟩ | p | j | r
    · rw [wow2Family_degree_hub]; omega
    · rw [wow2Family_degree_tri]; omega
    · rw [wow2Family_degree_bridge]
    · rw [wow2Family_degree_inner]; omega
  omega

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
  have hcard : 2 < Fintype.card (Wow2Vert m) := by
    rw [wow2Family_card]; omega
  have hmin : (wow2Family m).minDegree = 2 := wow2Family_minDegree m hm
  have hmax : (wow2Family m).maxDegree = 2 * m + 4 := wow2Family_maxDegree m hm
  have hAd_mem : ∀ v : Wow2Vert m,
      (wow2Family m).degree v = (wow2Family m).minDegree ↔
        ∃ p : Fin m × Bool, v = Sum.inr (Sum.inl p) := by
    intro v
    rw [hmin]
    rcases v with ⟨⟩ | p | j | r
    · rw [wow2Family_degree_hub]; simp
    · rw [wow2Family_degree_tri]; simp
    · rw [wow2Family_degree_bridge]; simp
    · rw [wow2Family_degree_inner]; simp
  have hAd_zero :
      (let Ad := Finset.univ.filter fun v : Wow2Vert m =>
          (wow2Family m).degree v = (wow2Family m).minDegree
       (Ad.filter fun v => ∀ u ∈ Ad, ¬ (wow2Family m).Adj v u).card = 0) := by
    dsimp only
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨hv_deg, hv_iso⟩ := hv
    obtain ⟨⟨i, b⟩, rfl⟩ := (hAd_mem v).mp hv_deg
    let u : Wow2Vert m := Sum.inr (Sum.inl (i, !b))
    have hu_deg : (wow2Family m).degree u = (wow2Family m).minDegree :=
      (hAd_mem u).mpr ⟨(i, !b), rfl⟩
    have hadj : (wow2Family m).Adj (Sum.inr (Sum.inl (i, b))) u := by
      refine ⟨?_, rfl⟩
      cases b <;> simp [u]
    exact hv_iso u hu_deg hadj
  have hAD_eq : (Finset.univ.filter fun v : Wow2Vert m =>
      (wow2Family m).degree v = (wow2Family m).maxDegree) =
      Finset.univ.image (wow2BridgeVert m) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      wow2BridgeVert, hmax]
    rcases v with ⟨⟩ | p | j | r
    · rw [wow2Family_degree_hub]; simp
    · rw [wow2Family_degree_tri]; simp
    · rw [wow2Family_degree_bridge]; simp
    · rw [wow2Family_degree_inner]; simp
  have hAD_zero :
      (let AD := Finset.univ.filter fun v : Wow2Vert m =>
          (wow2Family m).degree v = (wow2Family m).maxDegree
       (Finset.univ.filter fun v => (AD.filter ((wow2Family m).Adj v)).card = 1).card = 0) := by
    dsimp only
    rw [hAD_eq, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have hinjB : Function.Injective (wow2BridgeVert m) := by
      intro a b h; simp [wow2BridgeVert] at h; exact h
    rcases v with ⟨⟩ | p | j | r
    · have hf : (Finset.univ.image (wow2BridgeVert m)).filter ((wow2Family m).Adj (Sum.inl ())) =
          Finset.univ.image (wow2BridgeVert m) := by
        refine Finset.filter_true_of_mem ?_
        intro x hx
        rw [Finset.mem_image] at hx
        obtain ⟨j, -, rfl⟩ := hx
        exact ⟨by simp [wow2BridgeVert], trivial⟩
      rw [hf, Finset.card_image_of_injective _ hinjB, Finset.card_fin] at hv
      omega
    · have hf : (Finset.univ.image (wow2BridgeVert m)).filter
          ((wow2Family m).Adj (Sum.inr (Sum.inl p))) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rw [Finset.mem_filter, Finset.mem_image] at hx
        obtain ⟨⟨j, -, rfl⟩, hadj⟩ := hx
        exact hadj.2
      rw [hf, Finset.card_empty] at hv
      omega
    · have hf : (Finset.univ.image (wow2BridgeVert m)).filter
          ((wow2Family m).Adj (Sum.inr (Sum.inr (Sum.inl j)))) =
          (Finset.univ.erase j).image (wow2BridgeVert m) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
          true_and, and_true]
        constructor
        · rintro ⟨⟨j', rfl⟩, hadj⟩
          exact ⟨j', fun hj' => hadj.1 (by subst hj'; rfl), rfl⟩
        · rintro ⟨j', hne, rfl⟩
          exact ⟨⟨j', rfl⟩, ⟨fun h => hne (by simp [wow2BridgeVert] at h; exact h.symm), trivial⟩⟩
      rw [hf, Finset.card_image_of_injective _ hinjB,
        Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin] at hv
      omega
    · have hf : (Finset.univ.image (wow2BridgeVert m)).filter
          ((wow2Family m).Adj (Sum.inr (Sum.inr (Sum.inr r)))) =
          Finset.univ.image (wow2BridgeVert m) := by
        refine Finset.filter_true_of_mem ?_
        intro x hx
        rw [Finset.mem_image] at hx
        obtain ⟨j, -, rfl⟩ := hx
        exact ⟨by simp [wow2BridgeVert], trivial⟩
      rw [hf, Finset.card_image_of_injective _ hinjB, Finset.card_fin] at hv
      omega
  have htd : totalDominationNumber (wow2Family m) ≤ 2 := by
    let T : Finset (Wow2Vert m) := {Sum.inl (), Sum.inr (Sum.inr (Sum.inl h0))}
    have hcardT : T.card = 2 := by
      rw [Finset.card_pair (by simp)]
    refine le_trans (Nat.sInf_le ⟨T, ?_, rfl⟩) (le_of_eq hcardT)
    intro v
    rcases v with ⟨⟩ | p | j | q
    · exact ⟨Sum.inr (Sum.inr (Sum.inl h0)),
        Finset.mem_coe.mpr (by simp [T]), ⟨by simp, trivial⟩⟩
    · exact ⟨Sum.inl (), Finset.mem_coe.mpr (by simp [T]), ⟨by simp, trivial⟩⟩
    · exact ⟨Sum.inl (), Finset.mem_coe.mpr (by simp [T]), ⟨by simp, trivial⟩⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inl h0)),
        Finset.mem_coe.mpr (by simp [T]), ⟨by simp, trivial⟩⟩
  have hk2 : m + 3 ≤ kDominationNumber (wow2Family m) 2 := by
    refine le_csInf ⟨Fintype.card (Wow2Vert m), Finset.univ,
      ⟨fun v hv => (hv (Finset.mem_univ v)).elim, Finset.card_univ⟩⟩ ?_
    rintro n ⟨D, hD, rfl⟩
    let H : Finset (Wow2Vert m) := {Sum.inl ()}
    let T : Finset (Wow2Vert m) := Finset.univ.image (wow2TriVert m)
    let K : Finset (Wow2Vert m) :=
      (Finset.univ.image (wow2BridgeVert m)) ∪ (Finset.univ.image (wow2InnerVert m))
    have hpart : (D ∩ H).card + (D ∩ T).card + (D ∩ K).card ≤ D.card := by
      have hdHT : Disjoint (D ∩ H) (D ∩ T) := by
        refine Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right ?_
        refine Finset.disjoint_left.mpr ?_
        intro x hxH hxT
        simp only [H, Finset.mem_singleton] at hxH
        subst hxH
        simp only [T, Finset.mem_image, wow2TriVert] at hxT
        obtain ⟨_, -, h⟩ := hxT; simp at h
      have hdHTK : Disjoint ((D ∩ H) ∪ (D ∩ T)) (D ∩ K) := by
        rw [← Finset.inter_union_distrib_left]
        refine Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right ?_
        refine Finset.disjoint_left.mpr ?_
        intro x hxHT hxK
        simp only [H, T, K, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
          wow2TriVert, wow2BridgeVert, wow2InnerVert] at hxHT hxK
        rcases hxHT with rfl | ⟨_, -, rfl⟩ <;>
          rcases hxK with ⟨_, -, h⟩ | ⟨_, -, h⟩ <;> simp at h
      have hsub : ((D ∩ H) ∪ (D ∩ T)) ∪ (D ∩ K) ⊆ D := by
        intro x hx
        simp only [Finset.mem_union, Finset.mem_inter] at hx
        rcases hx with (hx | hx) | hx <;> exact hx.1
      have hc : (((D ∩ H) ∪ (D ∩ T)) ∪ (D ∩ K)).card =
          (D ∩ H).card + (D ∩ T).card + (D ∩ K).card := by
        rw [Finset.card_union_of_disjoint hdHTK, Finset.card_union_of_disjoint hdHT]
      linarith [Finset.card_le_card hsub]
    have hK_ge2 : 2 ≤ (D ∩ K).card := by
      let r0 : Fin (2 * m + 1) := ⟨0, by omega⟩
      let r1 : Fin (2 * m + 1) := ⟨1, by omega⟩
      have hinner_in_K : ∀ r : Fin (2 * m + 1), wow2InnerVert m r ∈ K := fun r =>
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))
      have hnbr_in_K : ∀ (r : Fin (2 * m + 1)) (w : Wow2Vert m),
          (wow2Family m).Adj (wow2InnerVert m r) w → w ∈ K := by
        intro r w hadj
        rcases w with ⟨⟩ | p | j | r'
        · exact hadj.2.elim
        · exact hadj.2.elim
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
        · exact hinner_in_K r'
      by_cases hv0 : wow2InnerVert m r0 ∈ D
      · by_cases hv1 : wow2InnerVert m r1 ∈ D
        · have hne : wow2InnerVert m r0 ≠ wow2InnerVert m r1 := by
            intro h
            have := congrArg (fun x => match x with
              | Sum.inr (Sum.inr (Sum.inr r)) => r.val
              | _ => 99) h
            simp [wow2InnerVert, r0, r1] at this
          have hsub : ({wow2InnerVert m r0, wow2InnerVert m r1} : Finset (Wow2Vert m)) ⊆
              D ∩ K := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨hv0, hinner_in_K r0⟩
            · exact Finset.mem_inter.mpr ⟨hv1, hinner_in_K r1⟩
          calc 2 = ({wow2InnerVert m r0, wow2InnerVert m r1} : Finset (Wow2Vert m)).card :=
                (Finset.card_pair hne).symm
            _ ≤ (D ∩ K).card := Finset.card_le_card hsub
        · have hsub : D.filter ((wow2Family m).Adj (wow2InnerVert m r1)) ⊆ D ∩ K := by
            intro x hx
            rw [Finset.mem_filter] at hx
            exact Finset.mem_inter.mpr ⟨hx.1, hnbr_in_K r1 x hx.2⟩
          exact le_trans (hD _ hv1) (Finset.card_le_card hsub)
      · have hsub : D.filter ((wow2Family m).Adj (wow2InnerVert m r0)) ⊆ D ∩ K := by
          intro x hx
          rw [Finset.mem_filter] at hx
          exact Finset.mem_inter.mpr ⟨hx.1, hnbr_in_K r0 x hx.2⟩
        exact le_trans (hD _ hv0) (Finset.card_le_card hsub)
    by_cases hhub : (Sum.inl () : Wow2Vert m) ∈ D
    · have hH_ge1 : 1 ≤ (D ∩ H).card :=
        Finset.card_pos.mpr ⟨Sum.inl (), Finset.mem_inter.mpr ⟨hhub, Finset.mem_singleton_self _⟩⟩
      have htri : ∀ t : Fin m,
          wow2TriVert m (t, false) ∈ D ∨ wow2TriVert m (t, true) ∈ D := by
        intro t
        by_contra hnot
        have hnot1 : wow2TriVert m (t, false) ∉ D := fun h => hnot (Or.inl h)
        have hnot2 : wow2TriVert m (t, true) ∉ D := fun h => hnot (Or.inr h)
        have hle := hD (wow2TriVert m (t, false)) hnot1
        have hsub : D.filter ((wow2Family m).Adj (wow2TriVert m (t, false))) ⊆
            ({Sum.inl ()} : Finset (Wow2Vert m)) := by
          intro x hx
          rw [Finset.mem_filter] at hx
          rcases x with ⟨⟩ | ⟨qt, qb⟩ | j | r
          · exact Finset.mem_singleton_self _
          · have hteq : t = qt := hx.2.2
            subst hteq
            cases qb
            · exact (hx.2.1 rfl).elim
            · exact (hnot2 hx.1).elim
          · exact hx.2.2.elim
          · exact hx.2.2.elim
        have hc := le_trans hle (Finset.card_le_card hsub)
        simp at hc
      let pickTri : Fin m → Wow2Vert m := fun t =>
        if wow2TriVert m (t, false) ∈ D then wow2TriVert m (t, false)
        else wow2TriVert m (t, true)
      have hpick_mem : ∀ t : Fin m, pickTri t ∈ D ∩ T := by
        intro t
        dsimp [pickTri]
        split_ifs with htf
        · exact Finset.mem_inter.mpr ⟨htf, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
        · exact Finset.mem_inter.mpr
            ⟨(htri t).resolve_left htf, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      have hpick_inj : Function.Injective pickTri := by
        intro t₁ t₂ heq
        dsimp [pickTri, wow2TriVert] at heq
        by_cases h1 : (Sum.inr (Sum.inl (t₁, false)) : Wow2Vert m) ∈ D <;>
          by_cases h2 : (Sum.inr (Sum.inl (t₂, false)) : Wow2Vert m) ∈ D <;>
          simp [h1, h2] at heq <;> exact heq
      have hT_gem : m ≤ (D ∩ T).card := by
        have hsub : Finset.univ.image pickTri ⊆ D ∩ T := by
          intro x hx
          rw [Finset.mem_image] at hx
          obtain ⟨t, -, rfl⟩ := hx
          exact hpick_mem t
        calc m = (Finset.univ : Finset (Fin m)).card := (Finset.card_fin m).symm
          _ = (Finset.univ.image pickTri).card := (Finset.card_image_of_injective _ hpick_inj).symm
          _ ≤ (D ∩ T).card := Finset.card_le_card hsub
      omega
    · have hT_sub : T ⊆ D ∩ T := by
        intro x hxT
        refine Finset.mem_inter.mpr ⟨?_, hxT⟩
        rw [Finset.mem_image] at hxT
        obtain ⟨⟨t, b⟩, -, rfl⟩ := hxT
        by_contra hnot
        have hle := hD (wow2TriVert m (t, b)) hnot
        have hsub : D.filter ((wow2Family m).Adj (wow2TriVert m (t, b))) ⊆
            ({wow2TriVert m (t, !b)} : Finset (Wow2Vert m)) := by
          intro y hy
          rw [Finset.mem_filter] at hy
          rcases y with ⟨⟩ | ⟨yt, yb⟩ | j | r
          · exact (hhub hy.1).elim
          · have hteq : t = yt := hy.2.2
            subst hteq
            have hbeq : yb = !b := by
              have hne : (Sum.inr (Sum.inl (t, b)) : Wow2Vert m) ≠ Sum.inr (Sum.inl (t, yb)) :=
                hy.2.1
              cases b <;> cases yb <;> simp_all
            subst hbeq
            exact Finset.mem_singleton_self _
          · exact hy.2.2.elim
          · exact hy.2.2.elim
        have hc := le_trans hle (Finset.card_le_card hsub)
        simp at hc
      have hinjT : Function.Injective (wow2TriVert m) := by
        intro a b h; simp [wow2TriVert] at h; exact h
      have hT_ge2m : 2 * m ≤ (D ∩ T).card := by
        calc 2 * m = T.card := by
              simp [T, Finset.card_image_of_injective _ hinjT, Nat.mul_comm]
          _ ≤ (D ∩ T).card := Finset.card_le_card hT_sub
      omega
  exact ⟨hconn, hcard, hAd_zero, hAD_zero, htd, hk2⟩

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
  let m : ℕ := N + 2
  obtain ⟨hconn, hcard, hAd, hAD, htd, hk2⟩ := wow2Family_conjecture402_invariants m (by omega)
  refine ⟨Wow2Vert m, inferInstance, inferInstance, wow2Family m, inferInstance,
    hconn, hcard, ?_⟩
  dsimp only at hAd hAD ⊢
  have hAd_eq :
      @Finset.card (Wow2Vert m)
        (@Finset.filter (Wow2Vert m)
          (fun v => ∀ u ∈ @Finset.filter (Wow2Vert m)
            (fun w => (wow2Family m).degree w = (wow2Family m).minDegree) _ Finset.univ,
            ¬ (wow2Family m).Adj v u) _
          (@Finset.filter (Wow2Vert m)
            (fun w => (wow2Family m).degree w = (wow2Family m).minDegree) _ Finset.univ)) = 0 := by
    rw [← hAd]
  have hAD_eq :
      @Finset.card (Wow2Vert m)
        (@Finset.filter (Wow2Vert m)
          (fun v => (@Finset.filter (Wow2Vert m) ((wow2Family m).Adj v) _
            (@Finset.filter (Wow2Vert m)
              (fun w => (wow2Family m).degree w = (wow2Family m).maxDegree) _ Finset.univ)).card = 1)
          _ Finset.univ) = 0 := by
    rw [← hAD]
  have hEqAd :
      (Finset.univ.filter (fun v : Wow2Vert m =>
        (wow2Family m).degree v = (wow2Family m).minDegree) |>.filter
        (fun v => ∀ u ∈ Finset.univ.filter (fun w : Wow2Vert m =>
          (wow2Family m).degree w = (wow2Family m).minDegree),
          ¬ (wow2Family m).Adj v u)).card = 0 := by
    convert hAd_eq
  have hEqAD :
      (Finset.univ.filter fun v : Wow2Vert m =>
        ((Finset.univ.filter fun w : Wow2Vert m =>
          (wow2Family m).degree w = (wow2Family m).maxDegree).filter
          ((wow2Family m).Adj v)).card = 1).card = 0 := by
    convert hAD_eq
  have hstep :
      (Finset.univ.filter fun v : Wow2Vert m =>
        ((Finset.univ.filter fun w : Wow2Vert m =>
          (wow2Family m).degree w = (wow2Family m).maxDegree).filter
          ((wow2Family m).Adj v)).card = 1).card = 0 ∧
      ((Finset.univ.filter fun v : Wow2Vert m =>
        (wow2Family m).degree v = (wow2Family m).minDegree).filter
        (fun v => ∀ u ∈ Finset.univ.filter (fun w : Wow2Vert m =>
          (wow2Family m).degree w = (wow2Family m).minDegree),
          ¬ (wow2Family m).Adj v u)).card = 0 := ⟨hEqAD, hEqAd⟩
  have hlt_core : 2 * (0 + 0 + totalDominationNumber (wow2Family m)) + N <
      kDominationNumber (wow2Family m) 2 := by
    omega
  rw [hstep.2, hstep.1]
  exact hlt_core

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
  intro hConj
  obtain ⟨α, _, _, G, _, hconn, hcard, hlt⟩ := wow2_conjecture402_unbounded_violation 0
  have hle := hConj α G hconn hcard
  dsimp only at hlt hle
  omega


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
  have hedge_in_M : ∀ u v : V, G.Adj u v → s(u, v) ∈ M := by
    intro u v huv
    by_contra hnot
    have honly : ∀ x y : V, G.Adj x y → (u ∈ s(x, y) ∨ v ∈ s(x, y)) → s(x, y) = s(u, v) := by
      intro x y hxy hmem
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

end OpenConjectureProofs
