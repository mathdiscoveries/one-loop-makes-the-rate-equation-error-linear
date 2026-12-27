/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.PolynomialExp
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# The Mills ratio

`mills t = exp (t ^ 2 / 2) * ∫_t^∞ exp (-u ^ 2 / 2) du`, written with the half-line integral
`√(2 π) / 2` minus the integral from `0` to `t`. For `t ≥ 0` the integrals
`J n = ∫_0^∞ u ^ n * exp (-t u - u ^ 2 / 2) du` with `n = 0, 1, 2` equal `mills t`, `1 - t * mills t` and
`mills t - t * (1 - t * mills t)`. The bounds from (M1) to (M4) of the written proof that
the library uses, all for `t ≥ 0`, follow from the signs of such integrals and from the derivative
`t * mills t - 1` of `mills`.
-/

@[expose] public section

open Set MeasureTheory Filter Topology

namespace OneSelfAnnihilationLoopTurnsSquareRootRate

/-- The Mills ratio of the standard normal law. -/
noncomputable def mills (t : ℝ) : ℝ :=
  Real.exp (t ^ 2 / 2) * (√(2 * Real.pi) / 2 - ∫ u in (0 : ℝ)..t, Real.exp (-u ^ 2 / 2))

theorem mills_zero : mills 0 = √(2 * Real.pi) / 2 := by simp [mills]

theorem hasDerivAt_mills (t : ℝ) : HasDerivAt mills (t * mills t - 1) t := by
  have hc : Continuous fun u : ℝ => Real.exp (-u ^ 2 / 2) := by fun_prop
  have h1 : HasDerivAt (fun t : ℝ => ∫ u in (0 : ℝ)..t, Real.exp (-u ^ 2 / 2))
      (Real.exp (-t ^ 2 / 2)) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
    have := (hasDerivAt_pow 2 t).div_const 2
    convert this using 1; simp
  have h3 := h2.exp.mul (h1.const_sub (√(2 * Real.pi) / 2))
  refine h3.congr_deriv ?_
  have h4 : Real.exp (t ^ 2 / 2) * Real.exp (-t ^ 2 / 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  rw [show mills t = Real.exp (t ^ 2 / 2) * (√(2 * Real.pi) / 2
    - ∫ u in (0 : ℝ)..t, Real.exp (-u ^ 2 / 2)) from rfl]
  linear_combination -h4

theorem continuous_mills : Continuous mills :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_mills t).continuousAt

/-- The weight in the integrals `J n`. -/
noncomputable def millsWt (t u : ℝ) : ℝ := Real.exp (-t * u - u ^ 2 / 2)

theorem millsWt_pos (t u : ℝ) : 0 < millsWt t u := Real.exp_pos _

theorem continuous_millsWt (t : ℝ) : Continuous (millsWt t) := by unfold millsWt; fun_prop

theorem millsWt_le {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) : millsWt t u ≤ millsWt 0 u := by
  refine Real.exp_le_exp.2 ?_
  have := mul_nonneg ht hu
  linarith

theorem integrableOn_pow_millsWt {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    IntegrableOn (fun u => u ^ n * millsWt t u) (Ioi 0) := by
  have h := (integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := n)
    (by have : (0 : ℝ) ≤ n := n.cast_nonneg
        linarith)).integrableOn (s := Ioi 0)
  refine Integrable.mono' h
    (((continuous_id.pow n).mul (continuous_millsWt t)).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_)
  have hu0 : (0 : ℝ) ≤ u := le_of_lt hu
  have h1 : (0 : ℝ) ≤ u ^ n := pow_nonneg hu0 n
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 (millsWt_pos _ _).le), Real.rpow_natCast]
  have h2 := millsWt_le ht hu0
  have h3 : millsWt 0 u = Real.exp (-(1 / 2) * u ^ 2) := by unfold millsWt; congr 1; ring
  rw [← h3]
  exact mul_le_mul_of_nonneg_left h2 h1

/-- The integrals `J n`. -/
noncomputable def millsMoment (n : ℕ) (t : ℝ) : ℝ := ∫ u in Ioi (0 : ℝ), u ^ n * millsWt t u

theorem millsMoment_nonneg (n : ℕ) (t : ℝ) : 0 ≤ millsMoment n t :=
  setIntegral_nonneg measurableSet_Ioi fun u hu =>
    mul_nonneg (pow_nonneg (le_of_lt hu) n) (millsWt_pos t u).le

theorem millsMoment_zero (t : ℝ) : millsMoment 0 t = mills t := by
  have hi : Integrable fun u : ℝ => Real.exp (-u ^ 2 / 2) := by
    have := integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
    refine this.congr (Eventually.of_forall fun u => ?_)
    show Real.exp _ = Real.exp _
    congr 1; ring
  have h0 : ∫ u in Ioi (0 : ℝ), Real.exp (-u ^ 2 / 2) = √(2 * Real.pi) / 2 := by
    have := integral_gaussian_Ioi (1 / 2)
    rw [show Real.pi / (1 / 2) = 2 * Real.pi by ring] at this
    rw [← this]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    show Real.exp _ = Real.exp _
    congr 1; ring
  have h1 := intervalIntegral.integral_interval_add_Ioi (a := 0) (b := t)
    hi.integrableOn hi.integrableOn
  have h2 : ∫ u in Ioi (0 : ℝ), Real.exp (-(u + t) ^ 2 / 2) = ∫ u in Ioi t, Real.exp (-u ^ 2 / 2) := by
    have := (measurePreserving_add_right volume t).setIntegral_preimage_emb
      (MeasurableEquiv.addRight t).measurableEmbedding (fun u : ℝ => Real.exp (-u ^ 2 / 2)) (Ioi t)
    rw [← this]
    congr 2
    ext u; simp
  have h3 : ∀ u : ℝ, u ^ 0 * millsWt t u = Real.exp (t ^ 2 / 2) * Real.exp (-(u + t) ^ 2 / 2) := by
    intro u
    rw [pow_zero, one_mul, millsWt, ← Real.exp_add]; congr 1; ring
  rw [millsMoment]
  simp only [h3]
  rw [integral_const_mul, h2, mills, ← h0, ← h1]
  ring

theorem hasDerivAt_millsWt (t u : ℝ) : HasDerivAt (millsWt t) (-(t + u) * millsWt t u) u := by
  have h1 : HasDerivAt (fun u : ℝ => -t * u - u ^ 2 / 2) (-t - u) u := by
    have h2 := ((hasDerivAt_id u).const_mul (-t)).sub ((hasDerivAt_pow 2 u).div_const 2)
    refine h2.congr_deriv ?_
    norm_num
  refine h1.exp.congr_deriv ?_
  rw [show millsWt t u = Real.exp (-t * u - u ^ 2 / 2) from rfl]; ring

theorem tendsto_pow_millsWt {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    Tendsto (fun u => u ^ n * millsWt t u) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n)
  · filter_upwards [eventually_ge_atTop 0] with u hu
    exact mul_nonneg (pow_nonneg hu n) (millsWt_pos t u).le
  · filter_upwards [eventually_ge_atTop 2] with u hu
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have := mul_nonneg ht (by linarith : (0 : ℝ) ≤ u)
    nlinarith

theorem millsMoment_one {t : ℝ} (ht : 0 ≤ t) : millsMoment 1 t = 1 - t * mills t := by
  have h1 := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (f := millsWt t)
    (f' := fun u => -(t + u) * millsWt t u) (m := 0) (fun u _ => hasDerivAt_millsWt t u)
    (by
      have := ((integrableOn_pow_millsWt ht 0).const_mul (-t)).sub (integrableOn_pow_millsWt ht 1)
      refine this.congr (Eventually.of_forall fun u => ?_)
      simp only [Pi.sub_apply]; ring)
    (by simpa using tendsto_pow_millsWt ht 0)
  have h2 : ∫ u in Ioi (0 : ℝ), -(t + u) * millsWt t u = -t * millsMoment 0 t - millsMoment 1 t := by
    rw [millsMoment, millsMoment, ← integral_const_mul,
      ← integral_sub ((integrableOn_pow_millsWt ht 0).const_mul (-t)) (integrableOn_pow_millsWt ht 1)]
    congr 1; funext u; ring
  have h3 : millsWt t 0 = 1 := by simp [millsWt]
  rw [h2, h3, millsMoment_zero t] at h1
  linarith

theorem millsMoment_two {t : ℝ} (ht : 0 ≤ t) :
    millsMoment 2 t = mills t - t * (1 - t * mills t) := by
  have h1 := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (f := fun u => u * millsWt t u)
    (f' := fun u => 1 * millsWt t u + u * (-(t + u) * millsWt t u)) (m := 0)
    (fun u _ => (hasDerivAt_id u).mul (hasDerivAt_millsWt t u))
    (by
      have := ((integrableOn_pow_millsWt ht 0).sub ((integrableOn_pow_millsWt ht 1).const_mul t)).sub
        (integrableOn_pow_millsWt ht 2)
      refine this.congr (Eventually.of_forall fun u => ?_)
      simp only [Pi.sub_apply]; ring)
    (by simpa using tendsto_pow_millsWt ht 1)
  have h2 : ∫ u in Ioi (0 : ℝ), (1 * millsWt t u + u * (-(t + u) * millsWt t u))
      = millsMoment 0 t - t * millsMoment 1 t - millsMoment 2 t := by
    have h3 : IntegrableOn (fun u => u ^ 0 * millsWt t u - t * (u ^ 1 * millsWt t u)) (Ioi 0) :=
      (integrableOn_pow_millsWt ht 0).sub ((integrableOn_pow_millsWt ht 1).const_mul t)
    rw [millsMoment, millsMoment, millsMoment, ← integral_const_mul,
      ← integral_sub (integrableOn_pow_millsWt ht 0) ((integrableOn_pow_millsWt ht 1).const_mul t),
      ← integral_sub h3 (integrableOn_pow_millsWt ht 2)]
    congr 1; funext u; ring
  rw [h2, millsMoment_zero t, millsMoment_one ht] at h1
  linarith

theorem mills_pos {t : ℝ} (ht : 0 ≤ t) : 0 < mills t := by
  have h0 : 0 ≤ mills t := millsMoment_zero t ▸ millsMoment_nonneg 0 t
  refine h0.lt_of_ne fun h => ?_
  have h2 := millsMoment_two ht ▸ millsMoment_nonneg 2 t
  rw [← h] at h2
  have h1 : t = 0 := by nlinarith
  rw [h1, mills_zero] at h
  have := Real.sqrt_pos.2 (by positivity : 0 < 2 * Real.pi)
  linarith

/-- Part of (M1): `t R(t) ≤ 1`. -/
theorem mul_mills_le_one {t : ℝ} (ht : 0 ≤ t) : t * mills t ≤ 1 := by
  have := millsMoment_one ht ▸ millsMoment_nonneg 1 t
  linarith

/-- (M3) in the form `t (1 - t R(t)) ≤ R(t)`. -/
theorem mul_one_sub_mul_mills_le {t : ℝ} (ht : 0 ≤ t) : t * (1 - t * mills t) ≤ mills t := by
  have := millsMoment_two ht ▸ millsMoment_nonneg 2 t
  linarith

/-- (M1), upper bound for `1 - t R(t)`. It is the Cauchy-Schwarz inequality for the three integrals. -/
theorem one_sub_mul_mills_le_sq {t : ℝ} (ht : 0 ≤ t) : 1 - t * mills t ≤ mills t ^ 2 := by
  have hR := mills_pos ht
  set c := (1 - t * mills t) / mills t with hc
  have h1 : 0 ≤ millsMoment 2 t - 2 * c * millsMoment 1 t + c ^ 2 * millsMoment 0 t := by
    have h2 : millsMoment 2 t - 2 * c * millsMoment 1 t + c ^ 2 * millsMoment 0 t
        = ∫ u in Ioi (0 : ℝ), (u - c) ^ 2 * millsWt t u := by
      have h3 : IntegrableOn (fun u => u ^ 2 * millsWt t u - 2 * c * (u ^ 1 * millsWt t u)) (Ioi 0) :=
        (integrableOn_pow_millsWt ht 2).sub ((integrableOn_pow_millsWt ht 1).const_mul (2 * c))
      rw [millsMoment, millsMoment, millsMoment, ← integral_const_mul, ← integral_const_mul,
        ← integral_sub (integrableOn_pow_millsWt ht 2) ((integrableOn_pow_millsWt ht 1).const_mul _),
        ← integral_add h3 ((integrableOn_pow_millsWt ht 0).const_mul _)]
      congr 1; funext u; ring
    rw [h2]
    exact setIntegral_nonneg measurableSet_Ioi fun u _ => mul_nonneg (sq_nonneg _) (millsWt_pos t u).le
  rw [millsMoment_zero t, millsMoment_one ht, millsMoment_two ht] at h1
  have h3 : c * mills t = 1 - t * mills t := div_mul_cancel₀ _ hR.ne'
  have h4 : mills t * (mills t - t * (1 - t * mills t)) - (1 - t * mills t) ^ 2 ≥ 0 := by
    have h5 := mul_nonneg hR.le h1
    have h6 : mills t * (mills t - t * (1 - t * mills t) - 2 * c * (1 - t * mills t) + c ^ 2 * mills t)
        = mills t * (mills t - t * (1 - t * mills t)) - 2 * (c * mills t) * (1 - t * mills t)
          + (c * mills t) ^ 2 := by ring
    rw [h6, h3] at h5
    linarith
  nlinarith

theorem mills_le {t : ℝ} (ht : 0 ≤ t) : mills t ≤ √(2 * Real.pi) / 2 := by
  have : AntitoneOn mills (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) continuous_mills.continuousOn
      (fun u _ => (hasDerivAt_mills u).differentiableAt.differentiableWithinAt) fun u hu => ?_
    rw [interior_Ici] at hu
    rw [(hasDerivAt_mills u).deriv]
    linarith [mul_mills_le_one (le_of_lt hu)]
  rw [← mills_zero]
  exact this self_mem_Ici ht ht

/-- (M2): `1 / R(t) ≤ t + √(2 / π)`, multiplied out. -/
theorem mills_zero_mul_one_sub_le {t : ℝ} (ht : 0 ≤ t) :
    √(2 * Real.pi) / 2 * (1 - t * mills t) ≤ mills t := by
  have h1 : AntitoneOn (fun u => (mills u)⁻¹ - u) (Ici 0) := by
    have hd : ∀ u ∈ Ici (0 : ℝ),
        HasDerivAt (fun u => (mills u)⁻¹ - u) (-(u * mills u - 1) / mills u ^ 2 - 1) u :=
      fun u hu => ((hasDerivAt_mills u).inv (mills_pos hu).ne').sub (hasDerivAt_id u)
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt) fun u hu => ?_
    have hu' := interior_subset hu
    rw [(hd u hu').deriv, sub_nonpos, div_le_one (by have := mills_pos hu'; positivity)]
    linarith [one_sub_mul_mills_le_sq hu']
  have h2 := h1 self_mem_Ici ht ht
  simp only [sub_zero, mills_zero] at h2
  have hR := mills_pos ht
  have hs : 0 < √(2 * Real.pi) / 2 := mills_zero ▸ mills_pos le_rfl
  have h3 : (mills t)⁻¹ * mills t = 1 := inv_mul_cancel₀ hR.ne'
  have h4 : (√(2 * Real.pi) / 2)⁻¹ * (√(2 * Real.pi) / 2) = 1 := inv_mul_cancel₀ hs.ne'
  have h5 : 1 - t * mills t ≤ (√(2 * Real.pi) / 2)⁻¹ * mills t := by nlinarith
  calc √(2 * Real.pi) / 2 * (1 - t * mills t)
      ≤ √(2 * Real.pi) / 2 * ((√(2 * Real.pi) / 2)⁻¹ * mills t) := mul_le_mul_of_nonneg_left h5 hs.le
    _ = mills t := by rw [← mul_assoc, mul_comm (√(2 * Real.pi) / 2), h4, one_mul]

/-- The bound `f(s) - 1 / 2 ≤ C₀ s` for the Mills branch at `s ≥ 0`, before the factor `C₀` is multiplied in. -/
theorem sub_le_mills {t : ℝ} (ht : 0 ≤ t) : √(2 * Real.pi) / 2 - t ≤ mills t := by
  have h := (convex_Ici (0 : ℝ)).mul_sub_le_image_sub_of_le_deriv (f := mills)
    continuous_mills.continuousOn
    (fun u _ => (hasDerivAt_mills u).differentiableAt.differentiableWithinAt)
    (C := -1) (fun u hu => ?_) 0 self_mem_Ici t ht ht
  · rw [mills_zero] at h; linarith
  · rw [interior_Ici] at hu
    have hu0 : (0 : ℝ) ≤ u := le_of_lt hu
    rw [(hasDerivAt_mills u).deriv]
    linarith [mul_nonneg hu0 (mills_pos hu0).le]

/-- (M4) integrated: the function `t ↦ 1 - t R(t)` has a derivative between `-R(0)` and `0`. -/
theorem millsMoment_one_sub {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    1 - s * mills s - √(2 * Real.pi) / 2 * (t - s) ≤ 1 - t * mills t ∧
      1 - t * mills t ≤ 1 - s * mills s := by
  have hd : ∀ u, HasDerivAt (fun u => 1 - u * mills u) (-(mills u - u * (1 - u * mills u))) u := by
    intro u
    have := ((hasDerivAt_id u).mul (hasDerivAt_mills u)).const_sub 1
    refine this.congr_deriv ?_
    simp only [id_eq]; ring
  have hc : Continuous fun u => 1 - u * mills u := by have := continuous_mills; fun_prop
  constructor
  · have h := (convex_Ici (0 : ℝ)).mul_sub_le_image_sub_of_le_deriv (f := fun u => 1 - u * mills u)
      hc.continuousOn (fun u _ => (hd u).differentiableAt.differentiableWithinAt)
      (C := -(√(2 * Real.pi) / 2)) (fun u hu => ?_) s hs t (hs.trans hst) hst
    · linarith
    · rw [interior_Ici] at hu
      have hu0 : (0 : ℝ) ≤ u := le_of_lt hu
      rw [(hd u).deriv]
      have h1 := mul_nonneg hu0 (sub_nonneg.2 (mul_mills_le_one hu0))
      linarith [mills_le hu0]
  · have h : AntitoneOn (fun u => 1 - u * mills u) (Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hc.continuousOn
        (fun u _ => (hd u).differentiableAt.differentiableWithinAt) fun u hu => ?_
      rw [interior_Ici] at hu
      rw [(hd u).deriv]
      linarith [mul_one_sub_mul_mills_le (le_of_lt hu)]
    exact h hs (hs.trans hst) hst

end OneSelfAnnihilationLoopTurnsSquareRootRate
