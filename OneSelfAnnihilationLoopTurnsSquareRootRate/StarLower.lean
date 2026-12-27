/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OneSelfAnnihilationLoopTurnsSquareRootRate.StarUpper

/-!
# The lower bound for a balanced star, and vertices without partners

`Net.IsStarAt.lower`: if the centre of a star inside a network is made at rate `k`, its leaves together at
rate `k`, and the pair-removal rate of the centre with each leaf is `100 k`, then the mean number of molecules in the star
exceeds its rate-equation value by at least `√(2 k / π) - 2`. The written proof uses the pair-removal rate `k`
and bounds the second-order error of the dilution terms by Theorem S. Here the test function is convex, so these terms have the right sign, and every `k > 0` is allowed.

For a species that is removed in pairs only with itself, the mean exceeds the rate-equation value by at most
`1` (`mean_loop_le`). For a species that is never removed in pairs, the two values are equal
(`mean_isolated`).
-/

@[expose] public section

open Finset Set

namespace OneSelfAnnihilationLoopTurnsSquareRootRate

variable {d : ℕ}

/-- The slope of the Mills branch depends only on `|s|`. -/
theorem millsFr_eq (s : ℝ) : millsFr s = c0 * (1 - |s| * mills |s|) := by
  rcases lt_or_ge s 0 with h | h
  · rw [millsFr, ite_eq_left h, abs_of_neg h]
  · rw [millsFr, ite_eq_right h.not_gt, abs_of_nonneg h]

theorem millsFr_nonneg (s : ℝ) : 0 ≤ millsFr s := by
  rw [millsFr_eq]
  exact mul_nonneg (by linarith [c0_bounds.1]) (by linarith [mul_mills_le_one (abs_nonneg s)])

/-- The Lipschitz bound for `y' = 2 f'` in Section A6 of the written proof, in terms of `f'`. -/
theorem millsFr_sub_le (s t : ℝ) : millsFr s - |t - s| / 2 ≤ millsFr t := by
  rw [millsFr_eq, millsFr_eq]
  have hc : 0 < c0 := by linarith [c0_bounds.1]
  have hs : √(2 * Real.pi) = sig := rfl
  have h1 : |t| - |s| ≤ |t - s| := abs_sub_abs_le_abs_sub t s
  rcases le_total |s| |t| with h | h
  · have h2 := (millsMoment_one_sub (abs_nonneg s) h).1
    have h3 := mul_le_mul_of_nonneg_left h2 hc.le
    rw [hs] at h3
    have h4 : c0 * (1 - |s| * mills |s| - sig / 2 * (|t| - |s|))
        = c0 * (1 - |s| * mills |s|) - (c0 * sig) * (|t| - |s|) / 2 := by ring
    rw [h4, c0_mul_sig] at h3
    linarith
  · have h2 := (millsMoment_one_sub (abs_nonneg t) h).2
    have h3 := mul_le_mul_of_nonneg_left h2 hc.le
    linarith [abs_nonneg (t - s)]

/-- The differential equation `y' - s y = √(2 / π) - |s|` for `y = 2 f - 1`. -/
theorem mills_equation (s : ℝ) : 2 * millsFr s - s * (2 * millsF s - 1) = 2 * c0 - |s| := by
  rcases lt_or_ge s 0 with h | h
  · rw [millsFr, millsF, ite_eq_left h, ite_eq_left h.le, abs_of_neg h]; ring
  · rw [millsFr, ite_eq_right h.not_gt, abs_of_nonneg h]
    rcases h.eq_or_lt with h1 | h1
    · subst h1; ring
    · rw [millsF, ite_eq_right h1.not_ge]; ring

theorem abs_millsF_le (s : ℝ) : |2 * millsF s - 1| ≤ 1 := by
  have hc : 0 < c0 := by linarith [c0_bounds.1]
  have aux : ∀ t, 0 ≤ t → 0 ≤ c0 * mills t ∧ c0 * mills t ≤ 1 / 2 := fun t ht => by
    have h1 : mills t ≤ sig / 2 := mills_le ht
    have h2 := mul_le_mul_of_nonneg_left h1 hc.le
    exact ⟨mul_nonneg hc.le (mills_pos ht).le, by linarith [c0_mul_sig]⟩
  rw [abs_le, millsF]
  split_ifs with h
  · have := aux (-s) (by linarith); constructor <;> linarith
  · have := aux s (by linarith); constructor <;> linarith

/-- **The lower bound for one balanced star**, Section A6 of the written proof. -/
theorem Net.IsStarAt.lower {S : Net d} {z : Fin d} {L : Finset (Fin d)} (h : S.IsStarAt z L) {k : ℝ}
    (hkz : S.k z = k) (hkL : ∑ i ∈ L, S.k i = k) (hcL : ∀ i ∈ L, S.c z i = 100 * k)
    {p : State d → ℝ} (hp : IsStationary S p) {x : Fin d → ℝ} (hx : IsSteady S x) :
    √(2 * k / Real.pi) - 2
      ≤ (Ex p (fun n => (n z : ℝ)) + ∑ i ∈ L, Ex p (fun n => (n i : ℝ))) - (x z + ∑ i ∈ L, x i) := by
  have hk0 : 0 < k := hkz ▸ S.k_pos z
  set r := √k with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hk0
  have hr2 : r ^ 2 = k := Real.sq_sqrt hk0.le
  -- the rate-equation total of the star is at most `1 / 5`
  have hx1 : x z + ∑ i ∈ L, x i ≤ 1 / 5 := by
    have h1 := h.steady_centre hx
    have h2 : k = (∑ i ∈ L, x i) * (1 + 100 * k * x z) := by
      rw [← hkL, sum_mul]
      refine sum_congr rfl fun i hi => ?_
      have h3 := hcL i hi
      rw [hkL, h.steady_leaf hx hi, h3]
    have h3 : ∑ i ∈ L, S.c z i * x i = 100 * k * ∑ i ∈ L, x i := by
      rw [mul_sum]; exact sum_congr rfl fun i hi => by rw [hcL i hi]
    rw [hkz, h3] at h1
    have h4 : x z = ∑ i ∈ L, x i := by linarith
    have hX := hx.pos z
    rw [← h4] at h2 ⊢
    have h5 : k * (100 * x z ^ 2) ≤ k * 1 := by nlinarith
    have h6 := le_of_mul_le_mul_left h5 hk0
    nlinarith
  -- the test function
  let φ : ℝ → ℝ := fun D => 2 * millsF (D / r) - 1
  let φr : ℝ → ℝ := fun D => 2 * millsFr (D / r) / r
  have hφc : Continuous φ := by
    have := millsF_spec.1
    show Continuous fun D => 2 * millsF (D / r) - 1
    fun_prop
  have hφr : ∀ t, HasDerivWithinAt φ (φr t) (Ici t) t := fun t => by
    have h1 : HasDerivWithinAt (fun D : ℝ => D / r) (1 / r) (Ici t) t :=
      ((hasDerivAt_id t).div_const r).hasDerivWithinAt
    have h2 := (((millsF_spec.2 (t / r)).comp t h1 fun u hu =>
      div_le_div_of_nonneg_right hu hr0.le).const_mul 2).sub_const 1
    refine h2.congr_deriv ?_
    simp only [φr]; ring
  have hφr0 : ∀ t, 0 ≤ φr t := fun t =>
    div_nonneg (mul_nonneg zero_le_two (millsFr_nonneg _)) hr0.le
  let G : ℝ → ℝ := fun D => ∫ t in (0 : ℝ)..D, φ t
  let ℓ : State d → ℝ := lead z L fun _ => 1
  have hGt : Tame fun n => G (ℓ n) := (lead_tame z L _).mono fun n => by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := ℓ n) (C := 1)
      (f := φ) fun t _ => abs_millsF_le _
    simpa using this
  have key : ∀ n, (2 * c0 * r - 1) - |ℓ n| ≤ S.gen (fun n => G (ℓ n)) n := by
    intro n
    rw [h.gen_lead (fun _ => 1) G n]
    set D := ℓ n with hD
    have hD' : lead z L (fun _ => 1) n = D := rfl
    rw [hD']
    set m := φr D - 1 / k with hm
    have hslope : ∀ t ∈ Icc (D - 1) (D + 1), m ≤ φr t := by
      intro t ht
      have h1 := millsFr_sub_le (D / r) (t / r)
      have h2 : |t / r - D / r| ≤ 1 / r := by
        rw [← sub_div, abs_div, abs_of_pos hr0]
        exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) hr0.le
      have h3 : 2 * millsFr (D / r) - 1 / r ≤ 2 * millsFr (t / r) := by linarith
      have h4 := div_le_div_of_nonneg_right h3 hr0.le
      have h5 : (2 * millsFr (D / r) - 1 / r) / r = m := by
        rw [hm, ← hr2]; simp only [φr]; field_simp
      rwa [h5] at h4
    have T : ∀ Δ, |Δ| ≤ 1 → φ D * Δ + m / 2 * Δ ^ 2 ≤ G (D + Δ) - G D := fun Δ hΔ =>
      le_taylor hφc hφr hΔ hslope
    have T0 : ∀ Δ, |Δ| ≤ 1 → φ D * Δ ≤ G (D + Δ) - G D := fun Δ hΔ => by
      have := le_taylor hφc hφr (D := D) (m := 0) hΔ fun t _ => hφr0 t
      simpa using this
    have t1 : k * (φ D + m / 2) ≤ S.k z * (G (D + 1) - G D) := by
      rw [hkz]
      refine mul_le_mul_of_nonneg_left ?_ hk0.le
      have := T 1 (by simp)
      linarith
    have t2 : k * (-φ D + m / 2) ≤ ∑ i ∈ L, S.k i * (G (D + -1) - G D) := by
      rw [← sum_mul, hkL]
      refine mul_le_mul_of_nonneg_left ?_ hk0.le
      have := T (-1) (by simp)
      linarith
    have t3 : (n z : ℝ) * -φ D ≤ n z * (G (D + -1) - G D) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have := T0 (-1) (by simp)
      linarith
    have t4 : (∑ i ∈ L, (n i : ℝ)) * φ D ≤ ∑ i ∈ L, (n i : ℝ) * (G (D + 1) - G D) := by
      rw [← sum_mul]
      have := T0 1 (by simp)
      exact mul_le_mul_of_nonneg_left (by linarith) (sum_nonneg fun _ _ => Nat.cast_nonneg _)
    have t5 : ∑ i ∈ L, S.c z i * (n z : ℝ) * n i * (G (D + -(1 - 1)) - G D) = 0 := by simp
    have hDn : D = (n z : ℝ) - ∑ i ∈ L, (n i : ℝ) := by simp [hD, ℓ, lead]
    rw [t5]
    have h6 : k * m = r * (2 * millsFr (D / r)) - 1 := by
      rw [hm, ← hr2]; simp only [φr]; field_simp
    have h7 := mills_equation (D / r)
    have h8 : r * (2 * millsFr (D / r)) - D * φ D = 2 * c0 * r - |D| := by
      have h9 : r * (D / r) = D := by field_simp
      have h10 : r * |D / r| = |D| := by rw [abs_div, abs_of_pos hr0]; field_simp
      simp only [φ]
      linear_combination r * h7 + (2 * millsF (D / r) - 1) * h9 - h10
    have h11 : D * φ D = (n z : ℝ) * φ D - (∑ i ∈ L, (n i : ℝ)) * φ D := by rw [hDn]; ring
    linarith
  have h1 := hp.nonpos_of_le_gen hGt ((Tame.const (2 * c0 * r - 1)).sub (lead_tame z L _).abs) key
  rw [hp.Ex_sub (Tame.const _) (lead_tame z L _).abs, hp.Ex_const] at h1
  have h2 : Ex p (fun n => |lead z L (fun _ => 1) n|)
      ≤ Ex p (fun n => (n z : ℝ)) + ∑ i ∈ L, Ex p (fun n => (n i : ℝ)) := by
    rw [← hp.Ex_sum _ fun i => Tame.coord i,
      ← hp.Ex_add (Tame.coord z) (Tame.sum _ fun i => Tame.coord i)]
    refine hp.Ex_mono (lead_tame z L _).abs ((Tame.coord z).add (Tame.sum _ fun i => Tame.coord i))
      fun n => ?_
    have h3 : (0 : ℝ) ≤ n z := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ ∑ i ∈ L, (n i : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    simp only [lead, one_mul]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h3 : √(2 * k / Real.pi) = 2 * c0 * r := by
    have h4 : c0 ^ 2 * (2 * Real.pi) = 1 := by
      rw [← sig_sq]; nlinarith [c0_mul_sig]
    have h5 : 2 * k / Real.pi = (2 * c0 * r) ^ 2 := by
      rw [div_eq_iff Real.pi_pos.ne', ← hr2]
      linear_combination (-2 * r ^ 2) * h4
    rw [h5, Real.sqrt_sq (by have := c0_bounds.1; positivity)]
  rw [h3]
  linarith

/-! ## Species without partners -/

section Single

variable {S : Net d} {p : State d → ℝ} (hp : IsStationary S p) {x : Fin d → ℝ} (hx : IsSteady S x)
include hp hx

/-- A species that is removed only by itself exceeds its rate-equation value by at most `1` on average. -/
theorem mean_loop_le {i : Fin d} (hi : ∀ j, j ≠ i → S.c i j = 0) :
    Ex p (fun n => (n i : ℝ)) - x i ≤ 1 := by
  have h1 := hp.balance_coord i
  rw [sum_eq_single i (fun j _ hj => by simp [Net.a, hi j hj]) (by simp)] at h1
  have h2 := hx.eq i
  rw [sum_eq_single i (fun j _ hj => by simp [hi j hj]) (by simp)] at h2
  simp only [ite_true] at h2
  have h3 : Ex p (pr i i) = Ex p (fun n => (n i : ℝ) ^ 2) - Ex p (fun n => (n i : ℝ)) := by
    rw [← hp.Ex_sub ((Tame.coord i).pow 2) (Tame.coord i)]
    congr 1; funext n; simp [pr]; ring
  have h4 := hp.Ex_sq_le (Tame.coord i)
  have h5 : S.a i i = 2 * S.c i i := by simp [Net.a]
  rw [h3, h5, h2] at h1
  set μ := Ex p fun n => (n i : ℝ) with hμ
  have hc := S.c_nonneg i i
  have hX := hx.pos i
  have hμ0 : 0 ≤ μ := hp.Ex_coord_nonneg i
  have h6 : μ + 2 * S.c i i * (μ ^ 2 - μ) ≤ x i * (1 + 2 * S.c i i * x i) := by
    have := mul_le_mul_of_nonneg_left (sub_le_sub_right h4 μ) (by linarith : 0 ≤ 2 * S.c i i)
    linarith
  by_contra hlt
  push Not at hlt
  have h7 : 0 ≤ S.c i i * ((μ - x i - 1) * (μ + x i)) := by
    refine mul_nonneg hc (mul_nonneg (by linarith) (by linarith))
  have h8 : 0 ≤ S.c i i * x i := mul_nonneg hc hX.le
  nlinarith

/-- A species that is never removed in pairs has the same mean as in the rate equation. -/
theorem mean_isolated {i : Fin d} (hi : ∀ j, S.c i j = 0) : Ex p (fun n => (n i : ℝ)) = x i := by
  have h1 := hp.balance_coord i
  have h2 := hx.eq i
  simp only [Net.a, hi, mul_zero, zero_mul, sum_const_zero, add_zero, mul_one] at h1 h2
  linarith

end Single

end OneSelfAnnihilationLoopTurnsSquareRootRate
