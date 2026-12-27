/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.Linarith

/-!
# Second-order Taylor bounds with right derivatives

The test functions of the proof are primitives `D ↦ ∫_0^D φ` of continuous functions `φ` that have a right
derivative `φr` at every point. A bound for `φr` on `[D - 1, D + 1]` gives a second-order bound for the
increments of the primitive over steps of size at most `1`. The lemma `glue` joins two such functions `φ` at
one point.
-/

@[expose] public section

open Set MeasureTheory intervalIntegral

namespace OneSelfAnnihilationLoopTurnsSquareRootRate

section

variable {φ φr : ℝ → ℝ} (hc : Continuous φ) (hr : ∀ t, HasDerivWithinAt φ (φr t) (Ici t) t)
include hc hr

theorem sub_le_of_slope_le {a b M : ℝ} (hab : a ≤ b) (h : ∀ t ∈ Ico a b, φr t ≤ M) :
    φ b - φ a ≤ M * (b - a) := by
  have h1 := image_le_of_deriv_right_le_deriv_boundary (f := φ) (f' := φr) (a := a) (b := b)
    (B := fun t => φ a + M * (t - a)) (B' := fun _ => M) hc.continuousOn (fun t _ => hr t)
    (by simp) (by fun_prop) (fun t _ => ?_) h (right_mem_Icc.2 hab)
  · linarith
  · have := (((hasDerivAt_id t).sub_const a).const_mul M).const_add (φ a)
    simpa using this.hasDerivWithinAt

theorem le_sub_of_le_slope {a b m : ℝ} (hab : a ≤ b) (h : ∀ t ∈ Ico a b, m ≤ φr t) :
    m * (b - a) ≤ φ b - φ a := by
  have := sub_le_of_slope_le (φ := fun t => -φ t) (φr := fun t => -φr t) hc.neg
    (fun t => (hr t).neg) (M := -m) hab fun t ht => neg_le_neg (h t ht)
  linarith

/-- Upper Taylor bound for the primitive. -/
theorem taylor_le {D Δ M : ℝ} (hΔ : |Δ| ≤ 1) (h : ∀ t ∈ Icc (D - 1) (D + 1), φr t ≤ M) :
    (∫ t in (0 : ℝ)..(D + Δ), φ t) - (∫ t in (0 : ℝ)..D, φ t) ≤ φ D * Δ + M / 2 * Δ ^ 2 := by
  have hi : ∀ a b, IntervalIntegrable φ volume a b := fun a b => hc.intervalIntegrable a b
  have hl : ∀ a b, IntervalIntegrable (fun t => φ D + M * (t - D)) volume a b := fun a b =>
    (by fun_prop : Continuous fun t => φ D + M * (t - D)).intervalIntegrable a b
  have h0 : (∫ t in (0 : ℝ)..(D + Δ), φ t) - (∫ t in (0 : ℝ)..D, φ t) = ∫ t in D..(D + Δ), φ t :=
    integral_interval_sub_left (hi _ _) (hi _ _)
  have h1 : ∫ t in D..(D + Δ), (φ D + M * (t - D)) = φ D * Δ + M / 2 * Δ ^ 2 := by
    rw [intervalIntegral.integral_add (by simp) ((by fun_prop : Continuous fun t => M * (t - D)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (by simp) (by simp)]
    simp only [intervalIntegral.integral_const, integral_id, smul_eq_mul]
    ring
  rw [h0, ← h1]
  rw [abs_le] at hΔ
  rcases le_total 0 Δ with h2 | h2
  · refine integral_mono_on (by linarith) (hi _ _) (hl _ _) fun t ht => ?_
    have := sub_le_of_slope_le hc hr ht.1 fun s hs => h s
      ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩
    linarith
  · rw [integral_symm, integral_symm (D + Δ)]
    refine neg_le_neg (integral_mono_on (by linarith) (hl _ _) (hi _ _) fun t ht => ?_)
    have := sub_le_of_slope_le hc hr ht.2 fun s hs => h s
      ⟨by linarith [hs.1, ht.1], by linarith [hs.2]⟩
    linarith

/-- Lower Taylor bound for the primitive. -/
theorem le_taylor {D Δ m : ℝ} (hΔ : |Δ| ≤ 1) (h : ∀ t ∈ Icc (D - 1) (D + 1), m ≤ φr t) :
    φ D * Δ + m / 2 * Δ ^ 2 ≤ (∫ t in (0 : ℝ)..(D + Δ), φ t) - (∫ t in (0 : ℝ)..D, φ t) := by
  have := taylor_le (φ := fun t => -φ t) (φr := fun t => -φr t) hc.neg (fun t => (hr t).neg)
    (M := -m) hΔ fun t ht => neg_le_neg (h t ht)
  simp only [intervalIntegral.integral_neg] at this
  linarith

end

/-- Two functions with right derivatives, joined at `c`. -/
theorem glue {c : ℝ} {f₁ f₁r f₂ f₂r : ℝ → ℝ} (h1 : ContinuousOn f₁ (Iic c)) (h2 : ContinuousOn f₂ (Ici c))
    (h12 : f₁ c = f₂ c) (d1 : ∀ s < c, HasDerivWithinAt f₁ (f₁r s) (Ici s) s)
    (d2 : ∀ s, c ≤ s → HasDerivWithinAt f₂ (f₂r s) (Ici s) s) :
    Continuous (fun s => if s ≤ c then f₁ s else f₂ s) ∧
      ∀ s, HasDerivWithinAt (fun s => if s ≤ c then f₁ s else f₂ s)
        (if s < c then f₁r s else f₂r s) (Ici s) s := by
  refine ⟨continuous_if_le continuous_id continuous_const h1 h2 fun s hs => ?_, fun s => ?_⟩
  · rw [show s = c from hs, h12]
  · rcases lt_or_ge s c with hs | hs
    · rw [ite_eq_left hs]
      refine (d1 s hs).congr_of_eventuallyEq ?_ (ite_eq_left hs.le)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs)] with t ht
      exact ite_eq_left (le_of_lt ht)
    · rw [ite_eq_right hs.not_gt]
      have h3 : ∀ t ∈ Ici s, (if t ≤ c then f₁ t else f₂ t) = f₂ t := by
        intro t ht
        by_cases htc : t ≤ c
        · rw [ite_eq_left htc, le_antisymm htc (hs.trans ht), h12]
        · exact ite_eq_right htc
      exact (d2 s hs).congr h3 (h3 s self_mem_Ici)

end OneSelfAnnihilationLoopTurnsSquareRootRate
