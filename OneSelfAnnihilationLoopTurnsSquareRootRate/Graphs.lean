/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OneSelfAnnihilationLoopTurnsSquareRootRate.Slope
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Connected graphs that contain a pattern

The combinatorial part of Section 4 of the written proof. A connected graph with a loop and at least three
vertices contains `F5` or `F1` (`contains_of_loop`). A connected loopless graph that is not bipartite is
the triangle or contains `F4`, `F3` or `F2` (`contains_of_odd`).
-/

@[expose] public section

open Finset Filter

namespace OneSelfAnnihilationLoopTurnsSquareRootRate

variable {d : ℕ} {G : LoopGraph d}

/-- A connected graph has an edge that leaves a given set. -/
theorem LoopGraph.Connected.exit (hG : G.Connected) (s : Set (Fin d)) {x y : Fin d} (hx : x ∈ s)
    (hy : y ∉ s) : ∃ u ∈ s, ∃ w, w ∉ s ∧ G.Adj u w := by
  by_contra hcon
  push Not at hcon
  have h : ∀ z, Relation.ReflTransGen G.Adj x z → z ∈ s := fun z hz => by
    induction hz with
    | refl => exact hx
    | tail _ h2 ih => exact by_contra fun h3 => hcon _ ih _ h3 h2
  exact hy (h y (hG x y))

theorem exists_not_mem_of_card {s : Finset (Fin d)} (h : s.card < d) : ∃ y, y ∉ s := by
  by_contra hcon
  push Not at hcon
  have := Finset.card_eq_of_equiv_fin (Equiv.subtypeUnivEquiv hcon)
  omega

theorem contains_F5 {v a b : Fin d} (hv : G.Adj v v) (ha : G.Adj v a) (hb : G.Adj v b) (h1 : a ≠ v)
    (h2 : b ≠ v) (h3 : a ≠ b) : G.ContainsCopy patternF5 := by
  refine ⟨![a, v, b], ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · have := G.symm _ _ ha
    have := G.symm _ _ hb
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [patternF5, LoopGraph.ofEdges]

theorem contains_F1 {b a v : Fin d} (hv : G.Adj v v) (ha : G.Adj a v) (hb : G.Adj b a) (h1 : a ≠ v)
    (h2 : b ≠ v) (h3 : a ≠ b) : G.ContainsCopy patternF1 := by
  refine ⟨![b, a, v], ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · have := G.symm _ _ ha
    have := G.symm _ _ hb
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [patternF1, LoopGraph.ofEdges]

theorem contains_of_loop (hd : 3 ≤ d) (hG : G.Connected) {v : Fin d} (hv : G.Adj v v) :
    G.ContainsCopy patternF5 ∨ G.ContainsCopy patternF1 := by
  classical
  obtain ⟨y, hy⟩ := exists_not_mem_of_card (s := {v}) (by rw [card_singleton]; omega)
  obtain ⟨u, hu, a, ha, hua⟩ := hG.exit {v} (Set.mem_singleton v) (y := y) (by simpa using hy)
  rw [Set.mem_singleton_iff] at hu ha
  subst hu
  obtain ⟨z, hz⟩ := exists_not_mem_of_card (s := {u, a}) (lt_of_le_of_lt card_le_two (by omega))
  obtain ⟨t, ht, w, hw, htw⟩ := hG.exit {u, a} (Set.mem_insert u _) (y := z) (by simpa using hz)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht hw
  rcases ht with ht | ht
  · subst ht
    exact Or.inl (contains_F5 hv hua htw ha hw.1 (Ne.symm hw.2))
  · subst ht
    exact Or.inr (contains_F1 hv (G.symm _ _ hua) (G.symm _ _ htw) ha hw.1 (Ne.symm hw.2))

/-- Closed walks of length `n`, as sequences. -/
def ClosedWalk (G : LoopGraph d) (n : ℕ) : Prop :=
  ∃ w : ℕ → Fin d, w 0 = w n ∧ ∀ i < n, G.Adj (w i) (w (i + 1))

theorem exists_odd_closedWalk (hl : G.IsLoopless) (hb : ¬ G.IsBipartite) : ∃ n, Odd n ∧ ClosedWalk G n := by
  let H : SimpleGraph (Fin d) := { Adj := G.Adj, symm := ⟨G.symm⟩, loopless := ⟨hl⟩ }
  by_contra hcon
  push Not at hcon
  have h : H.Colorable 2 := by
    rw [SimpleGraph.two_colorable_iff_forall_loop_even]
    intro u w
    rw [← Nat.not_odd_iff_even]
    exact fun ho => hcon _ ho ⟨w.getVert, by simp, fun i hi => w.adj_getVert_succ hi⟩
  obtain ⟨c⟩ := h
  refine hb ⟨fun v => decide (c v = 0), fun i j hij h => ?_⟩
  have h1 : c i ≠ c j := c.valid hij
  rw [decide_eq_decide] at h
  omega

/-- A shortest odd closed walk has no repeated vertex. -/
theorem shortest_injOn {n : ℕ} (hn : Odd n) (hmin : ∀ m < n, Odd m → ¬ ClosedWalk G m) {w : ℕ → Fin d}
    (h0 : w 0 = w n) (hw : ∀ i < n, G.Adj (w i) (w (i + 1))) {i j : ℕ} (hij : i < j) (hj : j < n) :
    w i ≠ w j := by
  intro h
  rcases Nat.even_or_odd (j - i) with he | ho
  · refine hmin (n - (j - i)) (by omega) (Nat.Odd.sub_even (by omega) hn he)
      ⟨fun l => if l ≤ i then w l else w (l + (j - i)), ?_, fun l hl => ?_⟩
    · have : ¬ n - (j - i) ≤ i := by omega
      simp only [Nat.zero_le, ite_true, this, ite_false]
      rw [h0]; congr 1; omega
    · rcases lt_trichotomy l i with h1 | h1 | h1
      · have h2 : l + 1 ≤ i := h1
        simp only [h1.le, h2, ite_true]
        exact hw l (by omega)
      · subst h1
        have h2 : ¬ l + 1 ≤ l := by omega
        simp only [le_refl, h2, ite_true, ite_false]
        rw [h]
        have := hw j hj
        convert this using 2; omega
      · have h2 : ¬ l + 1 ≤ i := by omega
        simp only [not_le.2 h1, h2, ite_false]
        have := hw (l + (j - i)) (by omega)
        convert this using 2; omega
  · refine hmin (j - i) (by omega) ho ⟨fun l => w (i + l), ?_, fun l hl => ?_⟩
    · simp only [Nat.add_zero, h]; congr 1; omega
    · exact hw (i + l) (by omega)

theorem contains_F4 {x y z t : Fin d} (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x)
    (hzt : G.Adj z t) (h1 : x ≠ y) (h2 : y ≠ z) (h3 : x ≠ z) (h4 : t ≠ x) (h5 : t ≠ y) (h6 : t ≠ z) :
    G.ContainsCopy patternF4 := by
  refine ⟨![x, y, z, t], ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · have := G.symm _ _ hxy
    have := G.symm _ _ hyz
    have := G.symm _ _ hzx
    have := G.symm _ _ hzt
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [patternF4, LoopGraph.ofEdges]

/-- The case of a triangle. -/
theorem contains_of_triangle (hl : G.IsLoopless) (hG : G.Connected) {x y z : Fin d} (hxy : G.Adj x y)
    (hyz : G.Adj y z) (hzx : G.Adj z x) : G.IsTriangle ∨ G.ContainsCopy patternF4 := by
  classical
  have ne : ∀ {u v}, G.Adj u v → u ≠ v := fun {u v} h e => hl u (e ▸ h)
  have hcard : ({x, y, z} : Finset (Fin d)).card = 3 :=
    card_eq_three.2 ⟨x, y, z, ne hxy, (ne hzx).symm, ne hyz, rfl⟩
  have hyx := G.symm _ _ hxy
  have hzy := G.symm _ _ hyz
  have hxz := G.symm _ _ hzx
  by_cases hall : ∀ v, v ∈ ({x, y, z} : Finset (Fin d))
  · left
    have hd : d = 3 := by
      have : ({x, y, z} : Finset (Fin d)) = univ := eq_univ_iff_forall.2 hall
      rw [this, card_univ, Fintype.card_fin] at hcard
      exact hcard
    refine ⟨hd, fun i j => ⟨ne, fun hij => ?_⟩⟩
    have hi := hall i
    have hj := hall j
    simp only [mem_insert, mem_singleton] at hi hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
      first | exact absurd rfl hij | assumption
  · right
    push Not at hall
    obtain ⟨v, hv⟩ := hall
    obtain ⟨u, hu, t, ht, hut⟩ := hG.exit {x, y, z} (Set.mem_insert x _) (y := v) (by simpa using hv)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu ht
    obtain ⟨t1, t2, t3⟩ := ht
    rcases hu with rfl | rfl | rfl
    · exact contains_F4 hyz hzx hxy hut (ne hyz) (ne hzx) (ne hyx) t2 t3 t1
    · exact contains_F4 hzx hxy hyz hut (ne hzx) (ne hxy) (ne hzy) t3 t1 t2
    · exact contains_F4 hxy hyz hzx hut (ne hxy) (ne hyz) (ne hxz) t1 t2 t3

theorem contains_of_odd (hl : G.IsLoopless) (hG : G.Connected) (hb : ¬ G.IsBipartite) :
    G.IsTriangle ∨ G.ContainsCopy patternF4 ∨ G.ContainsCopy patternF3 ∨ G.ContainsCopy patternF2 := by
  classical
  have hex := exists_odd_closedWalk hl hb
  obtain ⟨hn, w, h0, hw⟩ := Nat.find_spec hex
  have hmin : ∀ m < Nat.find hex, Odd m → ¬ ClosedWalk G m := fun m hm ho hc =>
    Nat.find_min hex hm ⟨ho, hc⟩
  generalize Nat.find hex = n at hn h0 hw hmin
  have hne : ∀ i j, i < n → j < n → w i = w j → i = j := fun i j hi hj h => by
    rcases lt_trichotomy i j with h1 | h1 | h1
    · exact absurd h (shortest_injOn hn hmin h0 hw h1 hj)
    · exact h1
    · exact absurd h.symm (shortest_injOn hn hmin h0 hw h1 hi)
  obtain ⟨r, hr⟩ := hn
  have hr0 : r ≠ 0 := fun h => by
    have h1 := hw 0 (by omega)
    have h2 : n = 0 + 1 := by omega
    rw [← h2, ← h0] at h1
    exact hl _ h1
  rcases Nat.lt_or_ge r 3 with h3 | h3
  · have : r = 1 ∨ r = 2 := by omega
    rcases this with h | h
    · have h4 : n = 3 := by omega
      subst h4
      have := contains_of_triangle hl hG (hw 0 (by omega)) (hw 1 (by omega))
        (by have := hw 2 (by omega); rwa [← h0] at this)
      tauto
    · have h4 : n = 5 := by omega
      subst h4
      refine Or.inr (Or.inr (Or.inl ⟨fun i => w i, fun i j h => Fin.ext (hne _ _ i.2 j.2 h), ?_⟩))
      have a0 := hw 0 (by omega)
      have a1 := hw 1 (by omega)
      have a2 := hw 2 (by omega)
      have a3 := hw 3 (by omega)
      have a4 := hw 4 (by omega)
      rw [← h0] at a4
      have b0 := G.symm _ _ a0
      have b1 := G.symm _ _ a1
      have b2 := G.symm _ _ a2
      have b3 := G.symm _ _ a3
      have b4 := G.symm _ _ a4
      intro i j h
      fin_cases i <;> fin_cases j <;> first | assumption | (exfalso; revert h; unfold patternF3; decide)
  · refine Or.inr (Or.inr (Or.inr ⟨fun i => w i,
      fun i j h => Fin.ext (hne _ _ (by omega) (by omega) h), ?_⟩))
    have a0 := hw 0 (by omega)
    have a1 := hw 1 (by omega)
    have a2 := hw 2 (by omega)
    have a3 := hw 3 (by omega)
    have a4 := hw 4 (by omega)
    have b0 := G.symm _ _ a0
    have b1 := G.symm _ _ a1
    have b2 := G.symm _ _ a2
    have b3 := G.symm _ _ a3
    have b4 := G.symm _ _ a4
    intro i j h
    fin_cases i <;> fin_cases j <;> first | assumption | (exfalso; revert h; unfold patternF2; decide)

/-! ## Consequences for the undercount -/

theorem grows_of_loop (hd : 3 ≤ d) (hG : G.Connected) {v : Fin d} (hv : G.Adj v v) :
    GrowsAt (1 / 6728) G := by
  rcases contains_of_loop hd hG hv with h | h
  · exact grows_F5 h
  · exact (grows_F1 h).mono (by norm_num)

theorem grows_star_loop {m : ℕ} (hm : 2 ≤ m) (v : Fin (m + 1)) :
    GrowsAt (1 / 6728) ((star m).addLoop v) := by
  refine grows_of_loop (v := v) (by omega) (fun i j => ?_) (Or.inr ⟨rfl, rfl⟩)
  have h0 : ∀ i : Fin (m + 1), Relation.ReflTransGen ((star m).addLoop v).Adj i 0 := fun i => by
    by_cases h : i = 0
    · rw [h]
    · exact Relation.ReflTransGen.single (Or.inl (Or.inr ⟨rfl, h⟩))
  have h1 : ∀ i : Fin (m + 1), Relation.ReflTransGen ((star m).addLoop v).Adj 0 i := fun i => by
    by_cases h : i = 0
    · rw [h]
    · exact Relation.ReflTransGen.single (Or.inl (Or.inl ⟨rfl, h⟩))
  exact (h0 i).trans (h1 j)

theorem grows_star_leaf {m : ℕ} (hm : 2 ≤ m) {v : Fin (m + 1)} (hv : v ≠ 0) :
    GrowsAt (1 / 3) ((star m).addLoop v) := by
  classical
  obtain ⟨u, hu⟩ := exists_not_mem_of_card (s := {v, 0}) (lt_of_le_of_lt card_le_two (by omega))
  simp only [mem_insert, mem_singleton, not_or] at hu
  exact grows_F1 (contains_F1 (b := u) (a := 0) (v := v) (Or.inr ⟨rfl, rfl⟩) (Or.inl (Or.inl ⟨rfl, hv⟩))
    (Or.inl (Or.inr ⟨rfl, hu.2⟩)) (Ne.symm hv) hu.1 (Ne.symm hu.2))

/-- Theorem 3 of the written proof. -/
theorem graphs_of_not_linear (hG : G.Connected)
    (h : ¬ ∃ c : ℝ, 0 < c ∧ ∀ᶠ K : ℝ in atTop, c ≤ worstUndercount G K / K) :
    d ≤ 2 ∨ G.IsTriangle ∨ (G.IsLoopless ∧ G.IsBipartite ∧ ¬ G.ContainsCopy patternF2) := by
  have h3 : ¬ GrowsAt (1 / 3) G := fun h1 => h (h1.exists_pos (by norm_num))
  rcases Nat.lt_or_ge 2 d with hd | hd
  · right
    have hl : G.IsLoopless := fun v hv => h ((grows_of_loop hd hG hv).exists_pos (by norm_num))
    by_cases hb : G.IsBipartite
    · exact Or.inr ⟨hl, hb, fun h2 => h3 (grows_F2 h2)⟩
    · rcases contains_of_odd hl hG hb with h1 | h1 | h1 | h1
      · exact Or.inl h1
      · exact absurd (grows_F4 h1) h3
      · exact absurd (grows_F3 h1) h3
      · exact absurd (grows_F2 h1) h3
  · exact Or.inl hd

end OneSelfAnnihilationLoopTurnsSquareRootRate
