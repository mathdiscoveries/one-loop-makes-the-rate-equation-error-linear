/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OneSelfAnnihilationLoopTurnsSquareRootRate.Profile
public import OneSelfAnnihilationLoopTurnsSquareRootRate.StarGen

/-!
# The upper bound for one star inside a network

Let `z` and `L` form a star that is separate from the rest of a network. Under the stationary law of the
whole network, the mean number of molecules in this star exceeds its rate-equation value by at most
`√(K' / π) + 202`, where `K'` is the total synthesis rate of the star (`Net.IsStarAt.upper`). For a star that
is the whole network this is Theorem S of the written proof. For other networks the independence of the
components is not needed, since the test function depends only on the copy numbers in the star.
-/

@[expose] public section

open Finset

namespace OneSelfAnnihilationLoopTurnsSquareRootRate

variable {d : ℕ}

namespace Net.IsStarAt

variable {S : Net d} {z : Fin d} {L : Finset (Fin d)} (h : S.IsStarAt z L)
include h

theorem ne_centre {i : Fin d} (hi : i ∈ L) : i ≠ z := fun e => h.notMem (e ▸ hi)

/-- The rate equation of the centre. -/
theorem steady_centre {x : Fin d → ℝ} (hx : IsSteady S x) :
    S.k z = x z * (1 + ∑ i ∈ L, S.c z i * x i) := by
  rw [hx.eq z]
  congr 2
  rw [← sum_subset (subset_univ L) fun j _ hj => by rw [h.centre j hj]; ring]
  exact sum_congr rfl fun j hj => by rw [ite_eq_right (h.ne_centre hj).symm, one_mul]

/-- The rate equation of a leaf. -/
theorem steady_leaf {x : Fin d → ℝ} (hx : IsSteady S x) {i : Fin d} (hi : i ∈ L) :
    S.k i = x i * (1 + S.c z i * x z) := by
  rw [hx.eq i]
  congr 2
  rw [sum_eq_single z (fun j _ hj => by rw [h.leaf i hi j hj]; ring) (by simp),
    ite_eq_right (h.ne_centre hi), one_mul, S.c_symm]

/-- The first step of Lemma A.1: pair removals do not change `n z - ∑ i ∈ L, n i`. -/
theorem mean_sub {p : State d → ℝ} (hp : IsStationary S p) :
    Ex p (fun n => (n z : ℝ)) - ∑ i ∈ L, Ex p (fun n => (n i : ℝ)) = S.k z - ∑ i ∈ L, S.k i := by
  have h1 : S.gen (fun n => lead z L (fun _ => 1) n)
      = fun n => (S.k z - ∑ i ∈ L, S.k i) - lead z L (fun _ => 1) n := by
    funext n
    rw [h.gen_lead (fun _ => 1) (fun D => D) n]
    simp only [lead, add_sub_cancel_left, mul_one, mul_neg, sum_neg_distrib, one_mul, sub_self, neg_zero,
      mul_zero, sum_const_zero]
    ring
  have h2 := hp.Ex_gen (lead_tame z L fun _ => 1)
  have h3 : Ex p (lead z L fun _ => 1)
      = Ex p (fun n => (n z : ℝ)) - ∑ i ∈ L, Ex p (fun n => (n i : ℝ)) := by
    have h4 : lead z L (fun _ => 1) = fun n : State d => (n z : ℝ) - ∑ i ∈ L, (n i : ℝ) := by
      funext n; simp [lead]
    rw [h4, hp.Ex_sub (Tame.coord z) (Tame.sum _ fun i => Tame.coord i),
      hp.Ex_sum _ fun i => Tame.coord i]
  have h5 : S.gen (lead z L fun _ => 1) = S.gen (fun n => lead z L (fun _ => 1) n) := rfl
  rw [h5, h1, hp.Ex_sub (Tame.const _) (lead_tame z L _), hp.Ex_const, h3] at h2
  linarith

/-- **Lemma A.1** of the written proof, for the star inside the network. -/
theorem undercount_eq {p : State d → ℝ} (hp : IsStationary S p) {x : Fin d → ℝ} (hx : IsSteady S x) :
    (Ex p (fun n => (n z : ℝ)) + ∑ i ∈ L, Ex p (fun n => (n i : ℝ))) - (x z + ∑ i ∈ L, x i)
      = 2 * (Ex p (fun n => (n z : ℝ)) - x z) := by
  have h1 := h.mean_sub hp
  have h2 := h.steady_centre hx
  have h3 : ∑ i ∈ L, S.k i = ∑ i ∈ L, x i + x z * ∑ i ∈ L, S.c z i * x i := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i hi => by rw [h.steady_leaf hx hi]; ring
  rw [h3, h2] at h1
  linarith

/-- The bound of Proposition A.6 of the written proof for any test function, with the constant `40` in place of
`33`. -/
theorem mean_centre_le {p : State d → ℝ} (hp : IsStationary S p) {x : Fin d → ℝ} (hx : IsSteady S x)
    {B ω : ℝ} {φ φr : ℝ → ℝ} (hφ : IsTest (S.k z) (x z) B ω φ φr) :
    Ex p (fun n => (n z : ℝ)) - x z ≤ B + 40 := by
  have hX := hx.pos z
  set X := x z with hXdef
  let θ : Fin d → ℝ := fun i => S.c z i * X / (1 + S.c z i * X)
  have hcX : ∀ i, 0 ≤ S.c z i * X := fun i => mul_nonneg (S.c_nonneg z i) hX.le
  have hθ0 : ∀ i, 0 ≤ θ i := fun i => div_nonneg (hcX i) (by linarith [hcX i])
  have hθ1 : ∀ i, θ i ≤ 1 := fun i => (div_le_one (by linarith [hcX i])).2 (by linarith)
  have hcθ : ∀ i, S.c z i * (1 - θ i) = θ i / X := fun i => by
    have : 1 + S.c z i * X ≠ 0 := by linarith [hcX i]
    simp only [θ]; field_simp; ring
  -- the sum in (A.1) of the written proof
  have hkθ : ∑ i ∈ L, S.k i * θ i = S.k z - X := by
    rw [h.steady_centre hx, ← hXdef]
    have : ∀ i ∈ L, S.k i * θ i = X * (S.c z i * x i) := fun i hi => by
      have h1 : 1 + S.c z i * X ≠ 0 := by linarith [hcX i]
      rw [h.steady_leaf hx hi, ← hXdef]
      simp only [θ]; field_simp
    rw [sum_congr rfl this, ← mul_sum]; ring
  let G : ℝ → ℝ := fun D => ∫ t in (0 : ℝ)..D, φ t
  have hGt : Tame fun n => G (lead z L θ n) := (lead_tame z L θ).mono fun n => by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := lead z L θ n) (C := 1)
      (f := φ) fun t _ => by
        rw [Real.norm_eq_abs, abs_of_pos (hφ.pos t)]; exact hφ.le_one t
    simpa using this
  have key : ∀ n, S.gen (fun n => G (lead z L θ n)) n ≤ (B + 40 + X) - (n z : ℝ) := by
    intro n
    rw [h.gen_lead θ G n]
    set D := lead z L θ n with hD
    obtain ⟨M', hM0, hM, hb⟩ := hφ.exists_slope (S.k_pos z) hX D
    have T : ∀ Δ, |Δ| ≤ 1 → G (D + Δ) - G D ≤ φ D * Δ + M' / 2 * Δ ^ 2 := fun Δ hΔ =>
      taylor_le hφ.cont hφ.deriv hΔ hM
    set a : ℝ := (n z : ℝ) with ha
    set b : ℝ := ∑ i ∈ L, θ i * (n i : ℝ) with hbdef
    have ha0 : 0 ≤ a := Nat.cast_nonneg _
    have hb0 : 0 ≤ b := sum_nonneg fun i _ => mul_nonneg (hθ0 i) (Nat.cast_nonneg _)
    have hfin := hb a b ha0 hb0 rfl
    have hsq : ∀ i, θ i ^ 2 ≤ θ i := fun i => by nlinarith [hθ0 i, hθ1 i]
    have t1 : S.k z * (G (D + 1) - G D) ≤ S.k z * (φ D + M' / 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (S.k_pos z).le
      have := T 1 (by simp)
      linarith
    have t2 : ∑ i ∈ L, S.k i * (G (D + -θ i) - G D) ≤ (M' / 2 - φ D) * (S.k z - X) := by
      rw [← hkθ, mul_sum]
      refine sum_le_sum fun i _ => ?_
      have h1 := T (-θ i) (by rw [abs_neg, abs_of_nonneg (hθ0 i)]; exact hθ1 i)
      have h2 : G (D + -θ i) - G D ≤ (M' / 2 - φ D) * θ i := by
        have := mul_le_mul_of_nonneg_left (hsq i) (by linarith : 0 ≤ M' / 2)
        nlinarith
      have := mul_le_mul_of_nonneg_left h2 (S.k_pos i).le
      linarith
    have t3 : a * (G (D + -1) - G D) ≤ a * (-φ D + M' / 2) := by
      refine mul_le_mul_of_nonneg_left ?_ ha0
      have := T (-1) (by simp)
      linarith
    have t4 : ∑ i ∈ L, (n i : ℝ) * (G (D + θ i) - G D) ≤ (φ D + M' / 2) * b := by
      rw [hbdef, mul_sum]
      refine sum_le_sum fun i _ => ?_
      have h1 := T (θ i) (by rw [abs_of_nonneg (hθ0 i)]; exact hθ1 i)
      have h2 : G (D + θ i) - G D ≤ (φ D + M' / 2) * θ i := by
        have := mul_le_mul_of_nonneg_left (hsq i) (by linarith : 0 ≤ M' / 2)
        nlinarith
      have := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (n i))
      linarith
    have t5 : ∑ i ∈ L, S.c z i * a * (n i : ℝ) * (G (D + -(1 - θ i)) - G D)
        ≤ (M' / 2 - φ D) * (a * b / X) := by
      have e : a * b / X = ∑ i ∈ L, a * (n i : ℝ) * (θ i / X) := by
        rw [hbdef, mul_sum, sum_div]
        exact sum_congr rfl fun i _ => by ring
      rw [e, mul_sum]
      refine sum_le_sum fun i _ => ?_
      have h0 : 0 ≤ 1 - θ i := by linarith [hθ1 i]
      have h1 := T (-(1 - θ i)) (by rw [abs_neg, abs_of_nonneg h0]; linarith [hθ0 i])
      have h2 : G (D + -(1 - θ i)) - G D ≤ (M' / 2 - φ D) * (1 - θ i) := by
        have h3 : (1 - θ i) ^ 2 ≤ 1 - θ i := by nlinarith [hθ0 i]
        have := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ M' / 2)
        nlinarith
      have h4 := mul_le_mul_of_nonneg_left h2
        (mul_nonneg (mul_nonneg (S.c_nonneg z i) ha0) (Nat.cast_nonneg (α := ℝ) (n i)))
      refine h4.trans (le_of_eq ?_)
      rw [← hcθ i]; ring
    have hDab : D = a - b := rfl
    have hMX : 0 ≤ M' / 2 * X := by positivity
    have hkz := S.k_pos z
    rw [hDab] at hfin t1 t2 t3 t4 t5 ⊢
    nlinarith
  have h1 := hp.nonneg_of_gen_le hGt ((Tame.const (B + 40 + X)).sub (Tame.coord z)) key
  rw [hp.Ex_sub (Tame.const _) (Tame.coord z), hp.Ex_const] at h1
  linarith

/-- **Theorem S** of the written proof, for a star inside a network. -/
theorem upper {p : State d → ℝ} (hp : IsStationary S p) {x : Fin d → ℝ} (hx : IsSteady S x) :
    (Ex p (fun n => (n z : ℝ)) + ∑ i ∈ L, Ex p (fun n => (n i : ℝ))) - (x z + ∑ i ∈ L, x i)
      ≤ √((S.k z + ∑ i ∈ L, S.k i) / Real.pi) + 202 := by
  rw [h.undercount_eq hp hx]
  have hX := hx.pos z
  set X := x z with hXdef
  set k := S.k z with hk
  set K := k + ∑ i ∈ L, S.k i with hK
  have hk0 : 0 < k := S.k_pos z
  have hsum0 : 0 ≤ ∑ i ∈ L, S.k i := sum_nonneg fun i _ => (S.k_pos i).le
  have hkK : k ≤ K := by linarith
  have hK0 : 0 < K := by linarith
  have hsqrt : 0 ≤ √(K / Real.pi) := Real.sqrt_nonneg _
  rcases le_total k 101 with hk1 | hk1
  · have := hp.Ex_coord_le z
    linarith
  -- inequality (1)
  have h1 : 2 * k ≤ K + X := by
    have h2 : k - X ≤ ∑ i ∈ L, S.k i := by
      have h3 := h.steady_centre hx
      rw [← hk, ← hXdef] at h3
      have h4 : k - X = ∑ i ∈ L, x i * (S.c z i * X) := by
        rw [h3, mul_add, mul_one, add_sub_cancel_left, mul_sum]
        exact sum_congr rfl fun i _ => by ring
      rw [h4]
      refine sum_le_sum fun i hi => ?_
      rw [h.steady_leaf hx hi]
      have := (hx.pos i).le
      nlinarith
    linarith
  set r := √k with hr
  have hr2 : r ^ 2 = k := Real.sq_sqrt hk0.le
  have hr10 : 10.049 < r := by
    refine Real.lt_sqrt_of_sq_lt ?_
    norm_num; linarith
  have hr0 : 0 < r := by linarith
  set u := √K with hu
  have hu2 : u ^ 2 = K := Real.sq_sqrt hK0.le
  have hru : r ≤ u := Real.sqrt_le_sqrt hkK
  set w := √Real.pi with hw
  have hw2 : w ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hw1 : 1 ≤ w := by nlinarith [Real.pi_gt_three]
  have hw3 : w ≤ 2 := by nlinarith [Real.pi_lt_d2]
  have hA : √(K / Real.pi) = u / w := Real.sqrt_div hK0.le _
  have hsg := sig_bounds
  have hc := c0_bounds
  have hcs := c0_mul_sig
  have hs2 := sig_sq
  set ξ := X / r with hξ
  have hξ0 : 0 < ξ := by positivity
  have hXr : X = r * ξ := by rw [hξ]; field_simp
  -- the bound with `C₀`
  have hC : X ≤ 4 * u → 2 * (c0 * r) ≤ u / w + 2 := by
    intro hX4
    have h2 : (2 * (c0 * r)) ^ 2 = 2 * k / Real.pi := by
      have h3 : c0 ^ 2 * (2 * Real.pi) = 1 := by
        rw [← hs2]; nlinarith
      rw [eq_div_iff Real.pi_pos.ne', ← hr2]
      linear_combination 2 * r ^ 2 * h3
    have h4 : (2 * (c0 * r)) ^ 2 ≤ (u / w + 2) ^ 2 := by
      rw [h2, ← hw2]
      have h5 : (u / w + 2) ^ 2 = (u + 2 * w) ^ 2 / w ^ 2 := by field_simp
      rw [h5]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      nlinarith [mul_nonneg (by linarith : 0 ≤ u) (by linarith : 0 ≤ w - 1)]
    have hc0 : 0 ≤ c0 := by linarith
    have h6 : 0 ≤ u / w := div_nonneg (by linarith) hw0
    exact (pow_le_pow_iff_left₀ (by positivity) (by linarith) two_ne_zero).1 h4
  rcases le_total ξ sig with h2 | h2
  · obtain ⟨f, fr, hf⟩ := exists_profile_small hξ0 h2
    have hsξ : sig * ξ ≤ 6.3 := by
      have h8 := mul_le_mul_of_nonneg_left h2 sig_pos.le
      have h9 := Real.pi_lt_d4
      linarith only [h8, h9, hs2]
    have ht := hf.isTest hξ0 hr0 sig_pos.le (by linarith only [hsg.2, hr10]) hsξ
    rw [hr2, ← hXr] at ht
    have h3 := h.mean_centre_le hp hx ht
    have h4 : 2 * (c0 * r) ≤ u / w + 2 := hC (by
      rw [hXr]
      have h8 := mul_le_mul_of_nonneg_left (h2.trans hsg.2.le) hr0.le
      linarith only [h8, hru, hr0])
    rw [hA]; linarith only [h3, h4]
  · obtain ⟨f, fr, hf⟩ := exists_profile_large h2
    have h5 : 1 / ξ ≤ c0 := by
      rw [div_le_iff₀ hξ0]
      have h8 := mul_le_mul_of_nonneg_left h2 (by linarith only [hc.1] : (0 : ℝ) ≤ c0)
      linarith only [h8, hcs]
    have ht := hf.isTest hξ0 hr0 (by positivity) (by linarith only [h5, hc.2, hr10])
      (by rw [one_div_mul_cancel hξ0.ne']; norm_num)
    rw [hr2, ← hXr] at ht
    have h3 := h.mean_centre_le hp hx ht
    rw [hA]
    rcases le_total X (4 * u) with h6 | h6
    · have h4 := hC h6
      have h7 := mul_le_mul_of_nonneg_right h5 hr0.le
      linarith only [h3, h4, h7]
    · have h7 : 1 / ξ * r ≤ u / 4 := by
        have h8 : 1 / ξ * r = k / X := by rw [hξ, ← hr2]; field_simp
        have h10 : 0 ≤ u := hr0.le.trans hru
        have h11 := mul_le_mul_of_nonneg_left h6 h10
        rw [h8, div_le_iff₀ hX]
        linarith only [h11, hu2, hkK]
      have h9 : u / 2 ≤ u / w :=
        div_le_div_of_nonneg_left (hr0.le.trans hru) (by linarith only [hw1]) hw3
      linarith only [h3, h7, h9]

end Net.IsStarAt

end OneSelfAnnihilationLoopTurnsSquareRootRate
