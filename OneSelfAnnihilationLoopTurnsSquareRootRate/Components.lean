/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OneSelfAnnihilationLoopTurnsSquareRootRate.Setting
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith

/-!
# The parts of a star-loop forest

A choice of one centre in every star component turns a star-loop forest into four kinds of vertices: centres
(`Z`), leaves (`L z` for the centre `z`), vertices with a lone loop (`O`) and isolated vertices (`I`). The
numbers of centres and of lone loops are `starCount` and `loopCount`, and a sum over all vertices splits
accordingly (`exists_parts`).
-/

@[expose] public section

open Finset

namespace OneSelfAnnihilationLoopTurnsSquareRootRate

/-! ## Star-loop forests -/

/-- The connected component of the vertex `i`: all vertices that a path of edges joins to `i`, and `i`
itself. -/
def LoopGraph.component {d : ℕ} (G : LoopGraph d) (i : Fin d) : Set (Fin d) :=
  {j | Relation.ReflTransGen G.Adj i j}

/-- The set `s` of vertices is a connected component of the graph. -/
def LoopGraph.IsComponent {d : ℕ} (G : LoopGraph d) (s : Set (Fin d)) : Prop :=
  ∃ i, s = G.component i

/-- On the vertices in `s` the graph is a loopless star: there is a centre `z` in `s`, there is at least
one other vertex in `s` (a leaf), and two vertices of `s` are adjacent exactly when one of them is `z` and
the other one is not. One edge with its two ends is a star with one leaf. -/
def LoopGraph.IsStar {d : ℕ} (G : LoopGraph d) (s : Set (Fin d)) : Prop :=
  ∃ z ∈ s, (∃ i ∈ s, i ≠ z) ∧
    ∀ i ∈ s, ∀ j ∈ s, G.Adj i j ↔ (i = z ∧ j ≠ z) ∨ (i ≠ z ∧ j = z)

/-- The set `s` consists of one vertex, and this vertex has a loop. -/
def LoopGraph.IsLoneLoop {d : ℕ} (G : LoopGraph d) (s : Set (Fin d)) : Prop :=
  ∃ i, s = {i} ∧ G.Adj i i

/-- The set `s` consists of one vertex, and this vertex has no loop. -/
def LoopGraph.IsIsolated {d : ℕ} (G : LoopGraph d) (s : Set (Fin d)) : Prop :=
  ∃ i, s = {i} ∧ ¬ G.Adj i i

/-- A star-loop forest: every connected component is a loopless star with at least one leaf, a single
vertex with a loop, or a single vertex without a loop. -/
def LoopGraph.IsStarLoopForest {d : ℕ} (G : LoopGraph d) : Prop :=
  ∀ s, G.IsComponent s → G.IsStar s ∨ G.IsLoneLoop s ∨ G.IsIsolated s

/-- The number `p` of connected components that are stars. The vertex set is finite, so `Set.ncard` is the
true number of these sets. -/
noncomputable def LoopGraph.starCount {d : ℕ} (G : LoopGraph d) : ℕ :=
  {s | G.IsComponent s ∧ G.IsStar s}.ncard

/-- The number `l` of connected components that are single vertices with a loop. As in `starCount`, the sets
counted are finitely many. -/
noncomputable def LoopGraph.loopCount {d : ℕ} (G : LoopGraph d) : ℕ :=
  {s | G.IsComponent s ∧ G.IsLoneLoop s}.ncard

/-! ## The parts -/

variable {d : ℕ}

/-- The parts of a star-loop forest `G`. The centre of a leaf `i` is `ctr i`. -/
structure LoopGraph.Parts (G : LoopGraph d) where
  Z : Finset (Fin d)
  O : Finset (Fin d)
  I : Finset (Fin d)
  L : Fin d → Finset (Fin d)
  ctr : Fin d → Fin d
  card_Z : Z.card = G.starCount
  card_O : O.card = G.loopCount
  leaves : ∀ z ∈ Z, (L z).Nonempty
  adj_centre : ∀ z ∈ Z, ∀ j, G.Adj z j ↔ j ∈ L z
  adj_leaf : ∀ z ∈ Z, ∀ i ∈ L z, ∀ j, G.Adj i j ↔ j = z
  adj_loop : ∀ i ∈ O, ∀ j, G.Adj i j ↔ j = i
  adj_isolated : ∀ i ∈ I, ∀ j, ¬ G.Adj i j
  ctr_leaf : ∀ z, ∀ i ∈ L z, ctr i = z
  centre_notMem : ∀ z ∈ Z, z ∉ O ∧ z ∉ I
  leaf_notMem : ∀ z, ∀ i ∈ L z, i ∉ Z ∧ i ∉ O ∧ i ∉ I
  disj : Disjoint O I
  sum_eq : ∀ F : Fin d → ℝ, ∑ i, F i = ∑ z ∈ Z, (F z + ∑ i ∈ L z, F i) + (∑ i ∈ O, F i + ∑ i ∈ I, F i)

theorem LoopGraph.mem_component_self (G : LoopGraph d) (i : Fin d) : i ∈ G.component i :=
  Relation.ReflTransGen.refl

theorem LoopGraph.component_eq_of_mem (G : LoopGraph d) {i j : Fin d} (h : j ∈ G.component i) :
    G.component j = G.component i := by
  have hs : ∀ {a b}, Relation.ReflTransGen G.Adj a b → Relation.ReflTransGen G.Adj b a := by
    intro a b hab
    induction hab with
    | refl => exact .refl
    | tail _ hbc ih => exact .head (G.symm _ _ hbc) ih
  ext l
  exact ⟨fun hl => Relation.ReflTransGen.trans h hl, fun hl => (hs h).trans hl⟩

theorem LoopGraph.mem_component_of_adj (G : LoopGraph d) {i j : Fin d} (h : G.Adj i j) :
    j ∈ G.component i := Relation.ReflTransGen.single h

open Classical in
/-- The chosen centre of the component of `i` if it is a star, and `i` itself otherwise. -/
noncomputable def LoopGraph.hub (G : LoopGraph d) (i : Fin d) : Fin d :=
  if h : G.IsStar (G.component i) then h.choose else i

theorem LoopGraph.hub_spec (G : LoopGraph d) {i : Fin d} (h : G.IsStar (G.component i)) :
    G.hub i ∈ G.component i ∧ (∃ l ∈ G.component i, l ≠ G.hub i) ∧
      ∀ a ∈ G.component i, ∀ b ∈ G.component i,
        G.Adj a b ↔ (a = G.hub i ∧ b ≠ G.hub i) ∨ (a ≠ G.hub i ∧ b = G.hub i) := by
  have h1 := h.choose_spec
  have h2 : G.hub i = h.choose := by simp only [LoopGraph.hub, h, dite_true]
  rw [h2]
  exact h1

theorem LoopGraph.hub_eq_of_component (G : LoopGraph d) {i j : Fin d}
    (hij : G.component j = G.component i) (h : G.IsStar (G.component i)) : G.hub j = G.hub i := by
  have h' : G.IsStar (G.component j) := hij ▸ h
  simp only [LoopGraph.hub, h, h', dite_true]
  congr 1
  funext z
  rw [hij]

open Classical in
theorem LoopGraph.IsStarLoopForest.exists_parts {G : LoopGraph d} (hG : G.IsStarLoopForest) :
    Nonempty G.Parts := by
  let st : Fin d → Prop := fun i => G.IsStar (G.component i)
  have hub_mem : ∀ {i}, st i → G.hub i ∈ G.component i := fun h => (G.hub_spec h).1
  have comp_hub : ∀ {i}, st i → G.component (G.hub i) = G.component i := fun h =>
    G.component_eq_of_mem (hub_mem h)
  have st_hub : ∀ {i}, st i → st (G.hub i) := fun {i} h => by
    show G.IsStar _; rw [comp_hub h]; exact h
  have hub_hub : ∀ {i}, st i → G.hub (G.hub i) = G.hub i := fun h =>
    G.hub_eq_of_component (comp_hub h) h
  have single : ∀ {i}, ¬ st i → G.component i = {i} := by
    intro i hi
    have h1 := G.mem_component_self i
    rcases hG _ ⟨i, rfl⟩ with h | ⟨j, hj, -⟩ | ⟨j, hj, -⟩
    · exact absurd h hi
    all_goals
      rw [hj] at h1 ⊢
      rw [Set.mem_singleton_iff.1 h1]
  have star_no_loop : ∀ {i}, st i → ¬ G.Adj i i := by
    intro i hi h
    have h1 := ((G.hub_spec hi).2.2 i (G.mem_component_self i) i (G.mem_component_self i)).1 h
    rcases h1 with h1 | h1
    · exact h1.2 h1.1
    · exact h1.1 h1.2
  let Z : Finset (Fin d) := {i | st i ∧ G.hub i = i}
  let O : Finset (Fin d) := {i | ¬ st i ∧ G.Adj i i}
  let I : Finset (Fin d) := {i | ¬ st i ∧ ¬ G.Adj i i}
  let L : Fin d → Finset (Fin d) := fun z => {i | st i ∧ G.hub i = z ∧ i ≠ z}
  have mZ : ∀ {i}, i ∈ Z ↔ st i ∧ G.hub i = i := by simp [Z]
  have mO : ∀ {i}, i ∈ O ↔ ¬ st i ∧ G.Adj i i := by simp [O]
  have mI : ∀ {i}, i ∈ I ↔ ¬ st i ∧ ¬ G.Adj i i := by simp [I]
  have mL : ∀ {z i}, i ∈ L z ↔ st i ∧ G.hub i = z ∧ i ≠ z := by simp [L]
  have mL' : ∀ {z i}, z ∈ Z → (i ∈ L z ↔ i ∈ G.component z ∧ i ≠ z) := by
    intro z i hz
    obtain ⟨hz1, hz2⟩ := mZ.1 hz
    rw [mL]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨?_, h3⟩
      rw [← h2, comp_hub h1]
      exact G.mem_component_self i
    · rintro ⟨h1, h2⟩
      have h3 := G.component_eq_of_mem h1
      refine ⟨by show G.IsStar _; rw [h3]; exact hz1, ?_, h2⟩
      rw [G.hub_eq_of_component h3 hz1, hz2]
  refine ⟨⟨Z, O, I, L, G.hub, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have h1 : {s | G.IsComponent s ∧ G.IsStar s} = G.component '' (Z : Set (Fin d)) := by
      ext s
      constructor
      · rintro ⟨⟨i, rfl⟩, h⟩
        exact ⟨G.hub i, mem_coe.2 (mZ.2 ⟨st_hub h, hub_hub h⟩), comp_hub h⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨z, rfl⟩, (mZ.1 (mem_coe.1 hz)).1⟩
    rw [LoopGraph.starCount, h1, Set.InjOn.ncard_image, Set.ncard_coe_finset]
    intro z hz z' hz' h
    have h2 := mZ.1 (mem_coe.1 hz)
    have h3 := mZ.1 (mem_coe.1 hz')
    rw [← h2.2, ← h3.2]
    exact G.hub_eq_of_component h h3.1
  · have h1 : {s | G.IsComponent s ∧ G.IsLoneLoop s} = G.component '' (O : Set (Fin d)) := by
      ext s
      constructor
      · rintro ⟨⟨i, rfl⟩, j, hj, hl⟩
        have h2 : i = j := by
          have := G.mem_component_self i
          rwa [hj, Set.mem_singleton_iff] at this
        subst h2
        exact ⟨i, mem_coe.2 (mO.2 ⟨fun h => star_no_loop h hl, hl⟩), rfl⟩
      · rintro ⟨i, hi, rfl⟩
        have h2 := mO.1 (mem_coe.1 hi)
        exact ⟨⟨i, rfl⟩, i, single h2.1, h2.2⟩
    rw [LoopGraph.loopCount, h1, Set.InjOn.ncard_image, Set.ncard_coe_finset]
    intro i hi j hj h
    rw [single (mO.1 (mem_coe.1 hi)).1, single (mO.1 (mem_coe.1 hj)).1] at h
    exact Set.singleton_eq_singleton_iff.1 h
  · intro z hz
    obtain ⟨hz1, hz2⟩ := mZ.1 hz
    obtain ⟨-, ⟨l, hl, hne⟩, -⟩ := G.hub_spec hz1
    rw [hz2] at hne
    exact ⟨l, (mL' hz).2 ⟨hl, hne⟩⟩
  · intro z hz j
    obtain ⟨hz1, hz2⟩ := mZ.1 hz
    have h1 := (G.hub_spec hz1).2.2 z (G.mem_component_self z) j
    rw [hz2] at h1
    rw [mL' hz]
    constructor
    · intro h
      have h2 := G.mem_component_of_adj h
      refine ⟨h2, fun h3 => ?_⟩
      subst h3
      exact star_no_loop hz1 h
    · rintro ⟨h2, h3⟩
      exact (h1 h2).2 (.inl ⟨rfl, h3⟩)
  · intro z hz i hi j
    obtain ⟨hz1, hz2⟩ := mZ.1 hz
    obtain ⟨h1, h2⟩ := (mL' hz).1 hi
    have h3 := (G.hub_spec hz1).2.2 i h1 j
    rw [hz2] at h3
    constructor
    · intro h
      have h4 : j ∈ G.component z := Relation.ReflTransGen.tail h1 h
      rcases (h3 h4).1 h with h5 | h5
      · exact absurd h5.1 h2
      · exact h5.2
    · intro h
      subst h
      exact (h3 (G.mem_component_self _)).2 (.inr ⟨h2, rfl⟩)
  · intro i hi j
    obtain ⟨h1, h2⟩ := mO.1 hi
    constructor
    · intro h
      have := G.mem_component_of_adj h
      rwa [single h1, Set.mem_singleton_iff] at this
    · rintro rfl; exact h2
  · intro i hi j h
    obtain ⟨h1, h2⟩ := mI.1 hi
    have := G.mem_component_of_adj h
    rw [single h1, Set.mem_singleton_iff] at this
    exact h2 (this ▸ h)
  · intro z i hi
    exact (mL.1 hi).2.1
  · intro z hz
    exact ⟨fun h => (mO.1 h).1 (mZ.1 hz).1, fun h => (mI.1 h).1 (mZ.1 hz).1⟩
  · intro z i hi
    obtain ⟨h1, h2, h3⟩ := mL.1 hi
    exact ⟨fun h => h3 (((mZ.1 h).2).symm.trans h2), fun h => (mO.1 h).1 h1, fun h => (mI.1 h).1 h1⟩
  · rw [disjoint_left]
    exact fun i h1 h2 => (mI.1 h2).2 (mO.1 h1).2
  · intro F
    rw [← sum_filter_add_sum_filter_not univ st F]
    congr 1
    · rw [← sum_fiberwise_of_maps_to (s := univ.filter st) (t := Z) (g := G.hub)
        (fun i hi => mZ.2 ⟨st_hub (mem_filter.1 hi).2, hub_hub (mem_filter.1 hi).2⟩) F]
      refine sum_congr rfl fun z hz => ?_
      have hz' : z ∉ L z := fun h => (mL.1 h).2.2 rfl
      rw [← sum_insert hz']
      refine sum_congr ?_ fun _ _ => rfl
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_insert, mL]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases h3 : i = z
        · exact .inl h3
        · exact .inr ⟨h1, h2, h3⟩
      · rintro (rfl | ⟨h1, h2, -⟩)
        · exact mZ.1 hz
        · exact ⟨h1, h2⟩
    · rw [← sum_filter_add_sum_filter_not (univ.filter fun i => ¬ st i) (fun i => G.Adj i i) F,
        filter_filter, filter_filter]

end OneSelfAnnihilationLoopTurnsSquareRootRate
