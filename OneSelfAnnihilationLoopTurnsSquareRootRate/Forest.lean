/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OneSelfAnnihilationLoopTurnsSquareRootRate.Components
public import OneSelfAnnihilationLoopTurnsSquareRootRate.Existence
public import OneSelfAnnihilationLoopTurnsSquareRootRate.StarLower
public import OneSelfAnnihilationLoopTurnsSquareRootRate.Steady

/-!
# Star-loop forests

Let `G` be a star-loop forest with `p` stars and `l` lone loops, and let `K` be the total synthesis rate.
`LoopGraph.Parts.upper` adds the bounds for the components by the Cauchy–Schwarz inequality: every network
supported exactly on `G` has `E[T] - T_ode ≤ √(p K / π) + 202 p + l`. If `p ≥ 1`,
`LoopGraph.Parts.exists_lower` gives for every `K > 0` such a network with `E[T] - T_ode` at least
`√(p K / π) - 3 p - 1`. In that network all stars have the same total synthesis rate, half of it
at the centre and half of it shared equally by the leaves, and the vertices outside the stars together have a
total rate of at most `1`.
-/

@[expose] public section

open Finset

namespace OneSelfAnnihilationLoopTurnsSquareRootRate

variable {d : ℕ} {G : LoopGraph d}

theorem Net.SupportedOn.eq_zero {S : Net d} (hS : S.SupportedOn G) {i j : Fin d} (h : ¬ G.Adj i j) :
    S.c i j = 0 :=
  le_antisymm (not_lt.1 fun h1 => h ((hS i j).1 h1)) (S.c_nonneg i j)

namespace LoopGraph.Parts

variable (P : G.Parts) {S : Net d} (hS : S.SupportedOn G)
include hS

theorem isStarAt {z : Fin d} (hz : z ∈ P.Z) : S.IsStarAt z (P.L z) where
  notMem h := (P.leaf_notMem z z h).1 hz
  centre j hj := hS.eq_zero fun h => hj ((P.adj_centre z hz j).1 h)
  leaf i hi j hj := hS.eq_zero fun h => hj ((P.adj_leaf z hz i hi j).1 h)

variable {p : State d → ℝ} (hp : IsStationary S p) {x : Fin d → ℝ} (hx : IsSteady S x)

omit hS in
include hp in
/-- The undercount as a sum over the components. -/
theorem undercount_split : meanTotal p - odeTotal x
    = ∑ z ∈ P.Z, ((Ex p (fun n => (n z : ℝ)) + ∑ i ∈ P.L z, Ex p (fun n => (n i : ℝ)))
        - (x z + ∑ i ∈ P.L z, x i))
      + (∑ i ∈ P.O, (Ex p (fun n => (n i : ℝ)) - x i) + ∑ i ∈ P.I, (Ex p (fun n => (n i : ℝ)) - x i)) := by
  rw [hp.meanTotal_eq, odeTotal, ← sum_sub_distrib, P.sum_eq fun i => Ex p (fun n => (n i : ℝ)) - x i]
  congr 1
  exact sum_congr rfl fun z _ => by rw [sum_sub_distrib]; ring

include hp hx in
/-- **The upper bound of Theorem F** of the written proof. -/
theorem upper : meanTotal p - odeTotal x
    ≤ √((P.Z.card : ℝ) * S.K / Real.pi) + 202 * (P.Z.card : ℝ) + (P.O.card : ℝ) := by
  rw [P.undercount_split hp]
  have h1 : ∑ i ∈ P.O, (Ex p (fun n => (n i : ℝ)) - x i) ≤ P.O.card := by
    have := sum_le_card_nsmul P.O (fun i => Ex p (fun n => (n i : ℝ)) - x i) 1 fun i hi =>
      mean_loop_le hp hx fun j hj => hS.eq_zero fun h => hj ((P.adj_loop i hi j).1 h)
    simpa using this
  have h2 : ∑ i ∈ P.I, (Ex p (fun n => (n i : ℝ)) - x i) = 0 := sum_eq_zero fun i hi => by
    rw [mean_isolated hp hx fun j => hS.eq_zero (P.adj_isolated i hi j), sub_self]
  let κ : Fin d → ℝ := fun z => (S.k z + ∑ i ∈ P.L z, S.k i) / Real.pi
  have hκ : ∀ z, 0 ≤ κ z := fun z =>
    div_nonneg (add_nonneg (S.k_pos z).le (sum_nonneg fun i _ => (S.k_pos i).le)) Real.pi_pos.le
  have h3 := sum_le_sum fun z hz => (P.isStarAt hS hz).upper hp hx
  have h4 : ∑ z ∈ P.Z, (√(κ z) + 202) = ∑ z ∈ P.Z, √(κ z) + 202 * (P.Z.card : ℝ) := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]; ring
  have h5 : ∑ z ∈ P.Z, √(κ z) ≤ √((P.Z.card : ℝ) * S.K / Real.pi) := by
    have h6 := Real.sum_sqrt_mul_sqrt_le P.Z (f := fun _ => 1) (g := κ) (fun _ => zero_le_one) hκ
    simp only [Real.sqrt_one, one_mul, sum_const, nsmul_eq_mul, mul_one] at h6
    refine h6.trans ?_
    rw [← Real.sqrt_mul (Nat.cast_nonneg _), mul_div_assoc]
    refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    simp only [κ]
    rw [← sum_div]
    refine div_le_div_of_nonneg_right ?_ Real.pi_pos.le
    rw [Net.K, P.sum_eq S.k]
    have h7 : 0 ≤ ∑ i ∈ P.O, S.k i := sum_nonneg fun i _ => (S.k_pos i).le
    have h8 : 0 ≤ ∑ i ∈ P.I, S.k i := sum_nonneg fun i _ => (S.k_pos i).le
    linarith
  have h9 : ∑ z ∈ P.Z, ((Ex p (fun n => (n z : ℝ)) + ∑ i ∈ P.L z, Ex p (fun n => (n i : ℝ)))
        - (x z + ∑ i ∈ P.L z, x i)) ≤ ∑ z ∈ P.Z, (√(κ z) + 202) := h3
  rw [h2]
  linarith

end LoopGraph.Parts

/-- Each rate-equation value is at most the synthesis rate. -/
theorem IsSteady.le_rate {S : Net d} {x : Fin d → ℝ} (hx : IsSteady S x) (i : Fin d) : x i ≤ S.k i := by
  have h1 : 0 ≤ ∑ j, (if i = j then 2 else 1) * S.c i j * x j := sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (by split_ifs <;> norm_num) (S.c_nonneg i j)) (hx.pos j).le
  have h2 := mul_nonneg (hx.pos i).le h1
  rw [hx.eq i]
  linarith

open Classical in
/-- The network of Section A6 of the written proof, but with pair-removal rate `100 κ` on all edges, loops
included. A centre is made at rate `κ`, the leaves of one star share the rate `κ` equally, and every vertex in `W` is made at rate `ω`. It is used with `W` the set of
all vertices outside the stars. -/
noncomputable def LoopGraph.Parts.balancedNet (P : G.Parts) (W : Finset (Fin d)) {κ ω : ℝ} (hκ : 0 < κ)
    (hω : 0 < ω) : Net d where
  k i := if i ∈ W then ω else if i ∈ P.Z then κ else κ / max 1 ((P.L (P.ctr i)).card : ℝ)
  c i j := if G.Adj i j then 100 * κ else 0
  k_pos i := by
    have : (0 : ℝ) < max 1 ((P.L (P.ctr i)).card : ℝ) := lt_max_of_lt_left one_pos
    split_ifs <;> positivity
  c_nonneg i j := by split_ifs <;> positivity
  c_symm i j := by
    have : G.Adj i j ↔ G.Adj j i := ⟨G.symm i j, G.symm j i⟩
    simp only [this]

/-- **The lower bound of Theorem F** of the written proof, for every `K > 0` and with smaller constants. -/
theorem LoopGraph.Parts.exists_lower (P : G.Parts) (hZ : 1 ≤ P.Z.card) {K : ℝ} (hK : 0 < K) :
    ∃ r ∈ undercounts G K, √((P.Z.card : ℝ) * K / Real.pi) - 3 * (P.Z.card : ℝ) - 1 ≤ r := by
  classical
  set q : ℝ := (P.Z.card : ℝ) with hq
  have hq1 : 1 ≤ q := by rw [hq]; exact_mod_cast hZ
  set W := P.O ∪ P.I with hW
  -- the total rate `w` outside the stars
  obtain ⟨w, ω, hw0, hw1, hwK, hω, hwω⟩ : ∃ w ω : ℝ, 0 ≤ w ∧ w ≤ 1 ∧ w < K ∧ 0 < ω ∧ W.card * ω = w := by
    rcases W.eq_empty_or_nonempty with h | h
    · exact ⟨0, 1, le_rfl, zero_le_one, hK, one_pos, by simp [h]⟩
    · have hc : (0 : ℝ) < W.card := by exact_mod_cast h.card_pos
      have hm : 0 < min 1 (K / 2) := lt_min one_pos (by linarith)
      exact ⟨min 1 (K / 2), min 1 (K / 2) / W.card, hm.le, min_le_left _ _,
        (min_le_right _ _).trans_lt (by linarith), by positivity, by field_simp⟩
  set κ := (K - w) / (2 * q) with hκdef
  have hκ : 0 < κ := div_pos (by linarith) (by linarith)
  have hκq : 2 * q * κ = K - w := by rw [hκdef]; field_simp
  let S := P.balancedNet W hκ hω
  have hS : S.SupportedOn G := fun i j =>
    ⟨fun h => by_contra fun h1 => h.ne' (ite_eq_right h1),
      fun h => by show 0 < ite _ _ _; rw [ite_eq_left h]; positivity⟩
  have hkW : ∀ i ∈ W, S.k i = ω := fun i hi => ite_eq_left hi
  have hkZ : ∀ z ∈ P.Z, S.k z = κ := fun z hz => by
    have h1 : z ∉ W := by
      rw [hW, mem_union, not_or]; exact P.centre_notMem z hz
    show ite _ _ _ = _
    rw [ite_eq_right h1, ite_eq_left hz]
  have hkL : ∀ z ∈ P.Z, ∑ i ∈ P.L z, S.k i = κ := fun z hz => by
    have hc : (1 : ℝ) ≤ (P.L z).card := by exact_mod_cast (P.leaves z hz).card_pos
    have h1 : ∀ i ∈ P.L z, S.k i = κ / (P.L z).card := fun i hi => by
      obtain ⟨h2, h3⟩ := P.leaf_notMem z i hi
      have h4 : i ∉ W := by rw [hW, mem_union, not_or]; exact h3
      show ite _ _ _ = _
      rw [ite_eq_right h4, ite_eq_right h2, P.ctr_leaf z i hi, max_eq_right hc]
    rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]
    field_simp
  have hsumW : ∑ i ∈ P.O, S.k i + ∑ i ∈ P.I, S.k i = w := by
    rw [← sum_union P.disj, ← hW, sum_congr rfl hkW, sum_const, nsmul_eq_mul, hwω]
  have hSK : S.K = K := by
    rw [Net.K, P.sum_eq S.k, hsumW, sum_congr rfl fun z hz => by rw [hkZ z hz, hkL z hz], sum_const,
      nsmul_eq_mul]
    linarith
  obtain ⟨p, hp⟩ := exists_isStationary S
  obtain ⟨x, hx⟩ := exists_isSteady S
  refine ⟨_, ⟨S, p, x, hSK, hS, hp, hx, rfl⟩, ?_⟩
  rw [P.undercount_split hp]
  have hrest : ∀ i, -S.k i ≤ Ex p (fun n => (n i : ℝ)) - x i := fun i => by
    linarith [hx.le_rate i, hp.Ex_coord_nonneg i]
  have h1 := sum_le_sum fun i (_ : i ∈ P.O) => hrest i
  have h2 := sum_le_sum fun i (_ : i ∈ P.I) => hrest i
  rw [sum_neg_distrib] at h1 h2
  have h3 := sum_le_sum fun z (hz : z ∈ P.Z) => (P.isStarAt hS hz).lower (hkZ z hz) (hkL z hz)
    (fun i hi => ite_eq_left ((P.adj_centre z hz i).2 hi)) hp hx
  rw [sum_const, nsmul_eq_mul, ← hq] at h3
  -- `q √(2 κ / π) = √(q (K - w) / π) ≥ √(q K / π) - q`
  have h4 : √(q * K / Real.pi) - q ≤ q * √(2 * κ / Real.pi) := by
    have h5 : q * √(2 * κ / Real.pi) = √(q * (K - w) / Real.pi) := by
      have h6 : q * (K - w) / Real.pi = q ^ 2 * (2 * κ / Real.pi) := by rw [← hκq]; ring
      rw [h6, Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq (by linarith)]
    have h7 : q * K / Real.pi = q * (K - w) / Real.pi + q * w / Real.pi := by ring
    have h8 : √(q * w / Real.pi) ≤ q := by
      refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
      rw [div_le_iff₀ Real.pi_pos]
      have h9 : q * w ≤ q ^ 2 := by nlinarith
      have h10 : q ^ 2 * 1 ≤ q ^ 2 * Real.pi :=
        mul_le_mul_of_nonneg_left (by linarith [Real.pi_gt_three]) (sq_nonneg q)
      linarith
    have h12 : 0 ≤ q * (K - w) / Real.pi :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) Real.pi_pos.le
    have h13 : 0 ≤ q * w / Real.pi := div_nonneg (mul_nonneg (by linarith) hw0) Real.pi_pos.le
    have h11 : √(q * (K - w) / Real.pi + q * w / Real.pi)
        ≤ √(q * (K - w) / Real.pi) + √(q * w / Real.pi) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have h14 := mul_nonneg (Real.sqrt_nonneg (q * (K - w) / Real.pi))
        (Real.sqrt_nonneg (q * w / Real.pi))
      rw [add_sq, Real.sq_sqrt h12, Real.sq_sqrt h13]
      linarith
    rw [h5, h7]
    linarith
  linarith

end OneSelfAnnihilationLoopTurnsSquareRootRate
