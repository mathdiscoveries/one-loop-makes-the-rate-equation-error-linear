/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OneSelfAnnihilationLoopTurnsSquareRootRate.Mills
public import OneSelfAnnihilationLoopTurnsSquareRootRate.Pointwise
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.NormNum

/-!
# The scalar inequality for the four test functions

After division of `x` and `D` by `√k`, the choice of the test function in the written proof depends only on
`ξ = x / √k`. This module
defines the branches, proves for each of them the scalar inequality of Lemma A.4 and the side conditions of
Lemma A.5 at every point (`Good`), and joins the branches (`exists_profile_small` for
`0 < ξ ≤ √(2 π)`, with the bound `C₀ = 1 / √(2 π)`, and `exists_profile_large` for `ξ ≥ √(2 π)`, with the
bound `1 / ξ`). `IsProfile.isTest` scales a joined function back when `√k` is large enough for the
side conditions of `IsTest`.
-/

@[expose] public section

open Set

namespace OneSelfAnnihilationLoopTurnsSquareRootRate

/-- `σ = √(2 π)`. In the written proof `C₀ = 1 / σ` and `b = σ / 4`. -/
noncomputable def sig : ℝ := √(2 * Real.pi)

/-- `C₀ = 1 / √(2 π)`. -/
noncomputable def c0 : ℝ := sig⁻¹

theorem sig_sq : sig * sig = 2 * Real.pi := Real.mul_self_sqrt (by positivity)

theorem sig_bounds : 2.5066 < sig ∧ sig < 2.5067 := by
  have h0 : 0 ≤ sig := Real.sqrt_nonneg _
  have h1 := sig_sq
  have h2 := Real.pi_gt_d6
  have h3 := Real.pi_lt_d6
  constructor <;> nlinarith

theorem sig_pos : 0 < sig := by linarith [sig_bounds.1]

theorem c0_mul_sig : c0 * sig = 1 := inv_mul_cancel₀ sig_pos.ne'

theorem c0_bounds : 0.3989 < c0 ∧ c0 < 0.39895 := by
  have h1 := sig_bounds
  have h2 := c0_mul_sig
  have h3 : 0 < c0 := inv_pos.2 sig_pos
  constructor <;> nlinarith

/-- The scalar inequality and the side conditions at one point `s`, for the value `y` and the slope `y'` of
a test function. In the last part `a` and `b` stand for `N₀ / √k` and `M / √k`, so that `a - b = s`. -/
structure Good (ξ β W s y y' : ℝ) : Prop where
  pos : 0 < y
  le_one : y ≤ 1
  slope_nonneg : 0 ≤ y'
  slope_le : y' ≤ W * y ^ 2
  abs_mul_slope : |s| * y' ≤ 1
  main : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a - b = s → y' + a - ξ - y * (s - ξ + a * b / ξ) ≤ β

/-! ## The branches -/

/-- Mills branch for `s ≤ 0`, with `t = -s`, in Case 1. -/
theorem good_mills_left {ξ t : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ c0) (ht : 0 ≤ t) :
    Good ξ c0 sig (-t) (c0 * mills t) (c0 * (1 - t * mills t)) := by
  have hR := mills_pos ht
  have hc := c0_bounds
  have hs := sig_bounds
  have hcs := c0_mul_sig
  have h1 := mul_mills_le_one ht
  have h2 := one_sub_mul_mills_le_sq ht
  have h3 := mul_one_sub_mul_mills_le ht
  have h4 : mills t ≤ sig / 2 := mills_le ht
  have h5 : sig / 2 * (1 - t * mills t) ≤ mills t := mills_zero_mul_one_sub_le ht
  have hc0 : 0 < c0 := by linarith
  have hy : c0 * mills t ≤ 1 / 2 := by nlinarith
  refine ⟨by positivity, by linarith, mul_nonneg hc0.le (by linarith), ?_, ?_, ?_⟩
  · have e : sig * (c0 * mills t) ^ 2 = c0 * mills t ^ 2 * (c0 * sig) := by ring
    rw [e, hcs, mul_one]
    exact mul_le_mul_of_nonneg_left h2 hc0.le
  · rw [abs_neg, abs_of_nonneg ht]
    have : t * (c0 * (1 - t * mills t)) = c0 * (t * (1 - t * mills t)) := by ring
    rw [this]
    nlinarith
  · intro a b ha _ hab
    obtain rfl : b = t + a := by linarith
    set y := c0 * mills t with hy0
    have hypos : 0 < y := by positivity
    have e1 : c0 * (1 - t * mills t) = c0 - t * y := by rw [hy0]; ring
    have h6 : ξ - y * t ≤ ξ * (2 * y) := by
      have h7 : 1 - t * mills t ≤ 2 * y := by
        have h8 := mul_le_mul_of_nonneg_left h5 hc0.le
        have h9 : c0 * (sig / 2 * (1 - t * mills t)) = (c0 * sig) / 2 * (1 - t * mills t) := by ring
        rw [h9, hcs] at h8
        linarith
      have h10 : ξ * (t * mills t) ≤ c0 * (t * mills t) :=
        mul_le_mul_of_nonneg_right hξ1 (by positivity)
      have h11 := mul_le_mul_of_nonneg_left h7 hξ.le
      have h12 : y * t = c0 * (t * mills t) := by rw [hy0]; ring
      rw [h12]; linarith
    have h13 : ξ * a - ξ ^ 2 * (1 - y) - y * a * t - y * a ^ 2 ≤ 0 := by
      have h14 := mul_le_mul_of_nonneg_left h6 ha
      nlinarith [mul_nonneg hypos.le (sq_nonneg (a - ξ)), mul_nonneg (sq_nonneg ξ) (by linarith : 0 ≤ 1 - 2 * y)]
    have h15 : a - ξ * (1 - y) - y * (a * (t + a) / ξ) ≤ 0 := by
      have e2 : a - ξ * (1 - y) - y * (a * (t + a) / ξ)
          = (ξ * a - ξ ^ 2 * (1 - y) - y * a * t - y * a ^ 2) / ξ := by field_simp; ring
      rw [e2]; exact div_nonpos_of_nonpos_of_nonneg h13 hξ.le
    rw [e1]
    linarith

/-- Mills branch for `s ≥ 0`, in Cases 1 and 2. -/
theorem good_mills_right {ξ s : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ sig / 4) (hs0 : 0 ≤ s) :
    Good ξ c0 sig s (1 - c0 * mills s) (c0 * (1 - s * mills s)) := by
  have hR := mills_pos hs0
  have hc := c0_bounds
  have hs := sig_bounds
  have hcs := c0_mul_sig
  have h1 := mul_mills_le_one hs0
  have h3 := mul_one_sub_mul_mills_le hs0
  have h4 : mills s ≤ sig / 2 := mills_le hs0
  have h5 : sig / 2 - s ≤ mills s := sub_le_mills hs0
  have hc0 : 0 < c0 := by linarith
  set v := c0 * mills s with hv
  have hv0 : 0 < v := by positivity
  have hv1 : v ≤ 1 / 2 := by nlinarith
  refine ⟨by linarith, by linarith, mul_nonneg hc0.le (by linarith), ?_, ?_, ?_⟩
  · have e : c0 * (1 - s * mills s) ≤ c0 * 1 :=
      mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hs0 hR.le]) hc0.le
    have e1 : (1 / 2 : ℝ) ^ 2 ≤ (1 - v) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    nlinarith
  · rw [abs_of_nonneg hs0]
    have : s * (c0 * (1 - s * mills s)) = c0 * (s * (1 - s * mills s)) := by ring
    rw [this]
    nlinarith
  · intro a b _ hb hab
    obtain rfl : a = s + b := by linarith
    have e1 : c0 * (1 - s * mills s) = c0 - s * v := by rw [hv]; ring
    have h6 : ξ * (1 - 2 * v) ≤ s / 2 := by
      have h7 : 1 - 2 * v ≤ 2 * c0 * s := by
        have := mul_le_mul_of_nonneg_left h5 hc0.le
        rw [← hv] at this
        nlinarith
      have h8 : ξ * (1 - 2 * v) ≤ sig / 4 * (1 - 2 * v) :=
        mul_le_mul_of_nonneg_right hξ1 (by linarith)
      have h9 : sig / 4 * (1 - 2 * v) ≤ sig / 4 * (2 * c0 * s) :=
        mul_le_mul_of_nonneg_left h7 (by linarith)
      have h10 : sig / 4 * (2 * c0 * s) = (c0 * sig) * s / 2 := by ring
      rw [h10, hcs] at h9
      linarith
    have h11 : s / 2 ≤ (1 - v) * s := by nlinarith
    have h13 : ξ * b - ξ ^ 2 * v - (1 - v) * b * s - (1 - v) * b ^ 2 ≤ 0 := by
      have h14 := mul_le_mul_of_nonneg_left (h6.trans h11) hb
      nlinarith [mul_nonneg hv0.le (sq_nonneg (b - ξ)),
        mul_nonneg (sq_nonneg b) (by linarith : 0 ≤ 1 - 2 * v)]
    have h15 : b - ξ * v - (1 - v) * ((s + b) * b / ξ) ≤ 0 := by
      have e2 : b - ξ * v - (1 - v) * ((s + b) * b / ξ)
          = (ξ * b - ξ ^ 2 * v - (1 - v) * b * s - (1 - v) * b ^ 2) / ξ := by field_simp; ring
      rw [e2]; exact div_nonpos_of_nonpos_of_nonneg h13 hξ.le
    rw [e1]
    linarith

/-- The rational branch of Case 2 for `s ≤ 0`, with `t = -s`. -/
theorem good_rational_left {ξ t : ℝ} (hξ : c0 ≤ ξ) (hξ1 : ξ ≤ sig / 4) (ht : 0 ≤ t) :
    Good ξ c0 sig (-t) (sig / 4 / (sig / 2 + t)) (sig / 4 / (sig / 2 + t) ^ 2) := by
  have hc := c0_bounds
  have hs := sig_bounds
  have hcs := c0_mul_sig
  have hp : 0 < sig / 2 + t := by linarith
  have hc0 : 0 < c0 := by linarith
  have hξ0 : 0 < ξ := by linarith
  set y := sig / 4 / (sig / 2 + t) with hy
  have hy0 : 0 < y := by have := sig_pos; positivity
  have hyt : y * (sig / 2 + t) = sig / 4 := div_mul_cancel₀ _ hp.ne'
  have hy1 : y ≤ 1 / 2 := by
    rw [hy, div_le_iff₀ hp]; linarith
  have e1 : sig / 4 / (sig / 2 + t) ^ 2 = 4 * c0 * y ^ 2 := by
    have : y ^ 2 = (sig / 4) ^ 2 / (sig / 2 + t) ^ 2 := by rw [hy, div_pow]
    rw [this, mul_div_assoc', div_left_inj' (by positivity)]
    linear_combination (-(sig / 4)) * hcs
  rw [e1]
  refine ⟨hy0, by linarith, by positivity, ?_, ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg y)
  · rw [abs_neg, abs_of_nonneg ht]
    have h1 : t * y ≤ sig / 4 := by nlinarith
    have h2 : t * (4 * c0 * y ^ 2) = 4 * c0 * y * (t * y) := by ring
    rw [h2]
    have h3 : 4 * c0 * y * (t * y) ≤ 4 * c0 * (1 / 2) * (sig / 4) := by gcongr
    nlinarith
  · intro a b ha _ hab
    obtain rfl : b = t + a := by linarith
    set q := a / ξ with hq
    have hq0 : 0 ≤ q := by positivity
    have ha' : a = ξ * q := by rw [hq]; field_simp
    have hg : t * y = sig / 4 * (1 - 2 * y) := by linarith
    have hg0 : 0 ≤ 1 - 2 * y := by linarith
    have h1 : (sig / 4 - ξ) * (1 - 2 * y) * (1 - q) ≤ c0 * (1 - 2 * y) := by
      have h2 : (sig / 4 - ξ) * (1 - 2 * y) * (1 - q) ≤ (sig / 4 - ξ) * (1 - 2 * y) * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) hg0)
      have h3 : (sig / 4 - ξ) * (1 - 2 * y) ≤ c0 * (1 - 2 * y) :=
        mul_le_mul_of_nonneg_right (by linarith) hg0
      linarith
    have h4 : 0 ≤ ξ * y * (1 - q) ^ 2 := by positivity
    have h5 : 0 ≤ c0 * ((1 - 2 * y) * (2 * y)) := by
      have : 0 ≤ c0 := by linarith
      positivity
    have e2 : a * (t + a) / ξ = q * t + ξ * q ^ 2 := by
      rw [ha']; field_simp
    rw [e2, ha']
    have e3 : 4 * c0 * y ^ 2 + ξ * q - ξ - y * (-t - ξ + (q * t + ξ * q ^ 2)) - c0
        = (sig / 4 - ξ) * (1 - 2 * y) * (1 - q) - c0 * (1 - 2 * y) - ξ * y * (1 - q) ^ 2
          - c0 * ((1 - 2 * y) * (2 * y)) := by
      linear_combination (1 - q) * hg
    linarith

/-- The branch `ξ / (2 ξ - s)` for `s ≤ ξ`, used in Case 3 for `s ≤ 0` and in Case 4. -/
theorem good_hyperbola {ξ s β W : ℝ} (hξ : 0 < ξ) (hs : s ≤ ξ) (hβ : ξ / (2 * ξ - s) ^ 2 ≤ β)
    (hW : 1 / ξ ≤ W) : Good ξ β W s (ξ / (2 * ξ - s)) (ξ / (2 * ξ - s) ^ 2) := by
  have hp : 0 < 2 * ξ - s := by linarith
  refine ⟨by positivity, (div_le_one hp).2 (by linarith), by positivity, ?_, ?_, ?_⟩
  · have e : ξ / (2 * ξ - s) ^ 2 = 1 / ξ * (ξ / (2 * ξ - s)) ^ 2 := by field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right hW (sq_nonneg _)
  · rw [mul_div_assoc', div_le_one (by positivity)]
    rcases abs_cases s with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> nlinarith
  · intro a b _ _ hab
    have h1 : a - ξ ≤ ξ / (2 * ξ - s) * (s - ξ + a * b / ξ) := by
      have e : ξ / (2 * ξ - s) * (s - ξ + a * b / ξ) = (ξ * (s - ξ) + a * b) / (2 * ξ - s) := by
        field_simp
      rw [e, le_div_iff₀ hp]
      subst hab
      nlinarith [sq_nonneg (a - ξ)]
    linarith

/-- The value `1`, used in Case 4 for `s ≥ ξ`. -/
theorem good_one_large {ξ s β W : ℝ} (hξ : 0 < ξ) (hs : ξ ≤ s) (hβ : 0 ≤ β) (hW : 0 ≤ W) :
    Good ξ β W s 1 0 := by
  refine ⟨one_pos, le_rfl, le_rfl, by simpa using hW, by simp, fun a b _ hb hab => ?_⟩
  have h1 : b ≤ a * b / ξ := by
    rw [le_div_iff₀ hξ]; nlinarith
  linarith

/-- The value `1`, used in Case 3 for `s ≥ 5 / 3`. -/
theorem good_one_middle {ξ s : ℝ} (hξ : sig / 4 ≤ ξ) (hξ1 : ξ ≤ sig) (hs : 5 / 3 ≤ s) :
    Good ξ c0 sig s 1 0 := by
  have hc := c0_bounds
  have hsg := sig_bounds
  have hξ0 : 0 < ξ := by linarith
  refine ⟨one_pos, le_rfl, le_rfl, by simpa using sig_pos.le, by simp, fun a b _ hb hab => ?_⟩
  obtain rfl : a = s + b := by linarith
  set q := b / ξ with hq
  have hq0 : 0 ≤ q := by positivity
  have hb' : b = ξ * q := by rw [hq]; field_simp
  have e : (s + b) * b / ξ = s * q + ξ * q ^ 2 := by rw [hb']; field_simp
  rw [e, hb']
  have h1 : 5 / 3 * q ≤ s * q := mul_le_mul_of_nonneg_right hs hq0
  have h2 : 0 ≤ c0 + ξ * q ^ 2 - ξ * q + 5 / 3 * q := by
    rcases le_total ξ (5 / 3) with h3 | h3
    · have := mul_nonneg (sub_nonneg.2 h3) hq0
      nlinarith [mul_nonneg hξ0.le (sq_nonneg q)]
    · have h4 : 5 / 3 * q ^ 2 ≤ ξ * q ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg q)
      have h5 : ξ * q ≤ 2.5067 * q := mul_le_mul_of_nonneg_right (by linarith) hq0
      nlinarith [sq_nonneg (q - 0.252)]
  linarith

/-- The quadratic in `q = μ / ξ` behind the linear piece of Case 3, at the two ends of a range that contains
`[b, 4 b]`. The coefficients in the proofs are those of Bernstein expansions. -/
theorem linear_piece_ends {s q : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 5 / 3) (hq : 0 ≤ q) :
    0 ≤ 0.0989 - s * (1 / 2 - 0.3 * s) + (1 / 2 + 0.3 * s) * q * s
        + 0.6266 * ((1 / 2 - 0.3 * s) - q + (1 / 2 + 0.3 * s) * q ^ 2) ∧
    0 ≤ 0.0989 - s * (1 / 2 - 0.3 * s) + (1 / 2 + 0.3 * s) * q * s
        + 2.5067 * ((1 / 2 - 0.3 * s) - q + (1 / 2 + 0.3 * s) * q ^ 2) := by
  have hy : 0 < 1 / 2 + 0.3 * s := by positivity
  have hr : 0 ≤ 5 / 3 - s := by linarith
  -- a positive leading coefficient and a nonpositive discriminant give a nonnegative quadratic
  have key : ∀ ξ : ℝ, 0 < ξ →
      0 ≤ 4 * ξ * (1 / 2 + 0.3 * s) * (0.0989 - s * (1 / 2 - 0.3 * s) + ξ * (1 / 2 - 0.3 * s))
        - (ξ - (1 / 2 + 0.3 * s) * s) ^ 2 →
      0 ≤ 0.0989 - s * (1 / 2 - 0.3 * s) + (1 / 2 + 0.3 * s) * q * s
        + ξ * ((1 / 2 - 0.3 * s) - q + (1 / 2 + 0.3 * s) * q ^ 2) := by
    intro ξ hξ h
    have h1 : 0 ≤ 4 * ξ * (1 / 2 + 0.3 * s) *
        (0.0989 - s * (1 / 2 - 0.3 * s) + (1 / 2 + 0.3 * s) * q * s
          + ξ * ((1 / 2 - 0.3 * s) - q + (1 / 2 + 0.3 * s) * q ^ 2)) := by
      have h2 := sq_nonneg (2 * ξ * (1 / 2 + 0.3 * s) * q - (ξ - (1 / 2 + 0.3 * s) * s))
      linarith
    exact nonneg_of_mul_nonneg_right h1 (by positivity)
  constructor
  · rcases le_total s 0.8351 with h1 | h1
    · refine key 0.6266 (by norm_num) ?_
      have hr' : 0 ≤ 0.8351 - s := by linarith
      have e : 4 * 0.6266 * (1 / 2 + 0.3 * s)
            * (0.0989 - s * (1 / 2 - 0.3 * s) + 0.6266 * (1 / 2 - 0.3 * s))
          - (0.6266 - (1 / 2 + 0.3 * s) * s) ^ 2
          = (3098537 / 25000000 * (s ^ 0 * (0.8351 - s) ^ 4)
            + 697335047461 / 1250000000000 * (s ^ 1 * (0.8351 - s) ^ 3)
            + 57451575944754599 / 62500000000000000 * (s ^ 2 * (0.8351 - s) ^ 2)
            + 77158536136291443 / 125000000000000000 * (s ^ 3 * (0.8351 - s) ^ 1)
            + 88197626537992351 / 1000000000000000000 * (s ^ 4 * (0.8351 - s) ^ 0)) / 0.8351 ^ 4 := by ring
      rw [e]; positivity
    · have h2 : 0.6266 ≤ (1 / 2 + 0.3 * s) * s := by nlinarith
      have h3 : 0 ≤ 0.0989 - s * (1 / 2 - 0.3 * s) + 0.6266 * (1 / 2 - 0.3 * s) := by
        nlinarith [sq_nonneg (s - 1.1466)]
      have h4 := mul_nonneg hq (sub_nonneg.2 h2)
      have h5 := mul_nonneg hy.le (sq_nonneg q)
      linarith
  · refine key 2.5067 (by norm_num) ?_
    have e : 4 * 2.5067 * (1 / 2 + 0.3 * s)
          * (0.0989 - s * (1 / 2 - 0.3 * s) + 2.5067 * (1 / 2 - 0.3 * s))
        - (2.5067 - (1 / 2 + 0.3 * s) * s) ^ 2
        = (24791263 / 50000000 * (s ^ 0 * (5 / 3 - s) ^ 4)
          + 24791263 / 10000000 * (s ^ 1 * (5 / 3 - s) ^ 3)
          + 299208841 / 180000000 * (s ^ 2 * (5 / 3 - s) ^ 2)
          + 37091771 / 56250000 * (s ^ 3 * (5 / 3 - s) ^ 1)
          + 257395067 / 900000000 * (s ^ 4 * (5 / 3 - s) ^ 0)) / (5 / 3) ^ 4 := by ring
    rw [e]; positivity

/-- The linear piece `1 / 2 + 0.3 s` of Case 3, for `0 ≤ s ≤ 5 / 3`. -/
theorem good_linear {ξ s : ℝ} (hξ : sig / 4 ≤ ξ) (hξ1 : ξ ≤ sig) (hs : 0 ≤ s) (hs1 : s ≤ 5 / 3) :
    Good ξ c0 sig s (1 / 2 + 0.3 * s) 0.3 := by
  have hc := c0_bounds
  have hsg := sig_bounds
  have hξ0 : 0 < ξ := by linarith
  refine ⟨by positivity, by linarith, by norm_num, ?_, ?_, fun a b _ hb hab => ?_⟩
  · have : (1 / 2 : ℝ) ^ 2 ≤ (1 / 2 + 0.3 * s) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    nlinarith
  · rw [abs_of_nonneg hs]; linarith
  obtain rfl : a = s + b := by linarith
  set q := b / ξ with hq
  have hq0 : 0 ≤ q := by positivity
  have hb' : b = ξ * q := by rw [hq]; field_simp
  have e : (s + b) * b / ξ = s * q + ξ * q ^ 2 := by rw [hb']; field_simp
  obtain ⟨h1, h2⟩ := linear_piece_ends hs hs1 hq0
  rw [e, hb']
  set P := (1 / 2 - 0.3 * s) - q + (1 / 2 + 0.3 * s) * q ^ 2 with hP
  set A := 0.0989 - s * (1 / 2 - 0.3 * s) + (1 / 2 + 0.3 * s) * q * s with hA
  have h3 : 0 ≤ A + ξ * P := by
    rcases le_total 0 P with h4 | h4
    · have := mul_le_mul_of_nonneg_right (by linarith : 0.6266 ≤ ξ) h4
      linarith
    · have := mul_le_mul_of_nonpos_right (by linarith : ξ ≤ 2.5067) h4
      linarith
  have h5 : 0.3 + (s + ξ * q) - ξ - (1 / 2 + 0.3 * s) * (s - ξ + (s * q + ξ * q ^ 2))
      = 0.3989 - (A + ξ * P) := by rw [hA, hP]; ring
  rw [h5]; linarith

/-! ## The joined functions -/

/-- `f` with the right derivative `fr` is a scaled test function for `ξ` with the bound `β`. -/
structure IsProfile (ξ β W : ℝ) (f fr : ℝ → ℝ) : Prop where
  cont : Continuous f
  deriv : ∀ s, HasDerivWithinAt f (fr s) (Ici s) s
  good : ∀ s, Good ξ β W s (f s) (fr s)

/-- The Mills branch on the whole line. -/
noncomputable def millsF (s : ℝ) : ℝ := if s ≤ 0 then c0 * mills (-s) else 1 - c0 * mills s

/-- The derivative of the Mills branch. -/
noncomputable def millsFr (s : ℝ) : ℝ :=
  if s < 0 then c0 * (1 - -s * mills (-s)) else c0 * (1 - s * mills s)

theorem hasDerivAt_mills_neg (s : ℝ) :
    HasDerivAt (fun s => c0 * mills (-s)) (c0 * (1 - -s * mills (-s))) s := by
  have h := ((hasDerivAt_mills (-s)).comp s (hasDerivAt_neg s)).const_mul c0
  refine h.congr_deriv ?_
  ring

theorem hasDerivAt_one_sub_mills (s : ℝ) :
    HasDerivAt (fun s => 1 - c0 * mills s) (c0 * (1 - s * mills s)) s := by
  have h := ((hasDerivAt_mills s).const_mul c0).const_sub 1
  refine h.congr_deriv ?_
  ring

theorem c0_mul_mills_zero : c0 * mills 0 = 1 / 2 := by
  have h : mills 0 = sig / 2 := mills_zero
  rw [h]; linarith [c0_mul_sig]

theorem millsF_spec : Continuous millsF ∧ ∀ s, HasDerivWithinAt millsF (millsFr s) (Ici s) s :=
  glue (c := 0) (f₁ := fun s => c0 * mills (-s)) (f₂ := fun s => 1 - c0 * mills s)
    (f₁r := fun s => c0 * (1 - -s * mills (-s))) (f₂r := fun s => c0 * (1 - s * mills s))
    (fun s _ => (hasDerivAt_mills_neg s).continuousAt.continuousWithinAt)
    (fun s _ => (hasDerivAt_one_sub_mills s).continuousAt.continuousWithinAt)
    (by simp only [neg_zero, c0_mul_mills_zero]; norm_num)
    (fun s _ => (hasDerivAt_mills_neg s).hasDerivWithinAt)
    (fun s _ => (hasDerivAt_one_sub_mills s).hasDerivWithinAt)

theorem hasDerivAt_hyperbola {p r s : ℝ} (h : 2 * r - s ≠ 0) :
    HasDerivAt (fun s => p / (2 * r - s)) (p / (2 * r - s) ^ 2) s := by
  have h1 := ((hasDerivAt_id s).const_sub (2 * r)).inv h
  refine (h1.const_mul p).congr_deriv ?_ |>.congr_of_eventuallyEq ?_
  · simp only [id]; ring
  · exact Filter.Eventually.of_forall fun t => by simp [div_eq_mul_inv]

/-- **Cases 1 to 3**, with the bound `C₀`. -/
theorem exists_profile_small {ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ sig) :
    ∃ f fr, IsProfile ξ c0 sig f fr := by
  have hc := c0_bounds
  have hs := sig_bounds
  rcases le_total ξ (sig / 4) with h1 | h1
  · rcases le_total ξ c0 with h2 | h2
    · refine ⟨millsF, millsFr, millsF_spec.1, millsF_spec.2, fun s => ?_⟩
      rcases lt_or_ge s 0 with h3 | h3
      · have := good_mills_left hξ h2 (by linarith : 0 ≤ -s)
        rw [neg_neg] at this
        rw [millsF, millsFr, ite_eq_left h3.le, ite_eq_left h3]
        exact this
      · have h4 := good_mills_right hξ h1 h3
        rw [millsFr, ite_eq_right h3.not_gt]
        rcases h3.eq_or_lt with h5 | h5
        · subst h5
          have h6 : millsF 0 = 1 - c0 * mills 0 := by
            rw [millsF, ite_eq_left le_rfl, neg_zero, c0_mul_mills_zero]; norm_num
          rw [h6]; exact h4
        · rw [millsF, ite_eq_right h5.not_ge]; exact h4
    · have hne : ∀ s ≤ (0 : ℝ), 2 * (sig / 4) - s ≠ 0 := fun s h => by linarith
      have hg := glue (c := 0) (f₁ := fun s => sig / 4 / (2 * (sig / 4) - s))
        (f₂ := fun s => 1 - c0 * mills s)
        (f₁r := fun s => sig / 4 / (2 * (sig / 4) - s) ^ 2) (f₂r := fun s => c0 * (1 - s * mills s))
        (fun s h => (hasDerivAt_hyperbola (hne s h)).continuousAt.continuousWithinAt)
        (fun s _ => (hasDerivAt_one_sub_mills s).continuousAt.continuousWithinAt)
        (by simp only [c0_mul_mills_zero, sub_zero]
            have := sig_pos
            field_simp; norm_num)
        (fun s h => (hasDerivAt_hyperbola (hne s h.le)).hasDerivWithinAt)
        (fun s _ => (hasDerivAt_one_sub_mills s).hasDerivWithinAt)
      refine ⟨_, _, hg.1, hg.2, fun s => ?_⟩
      have e : ∀ s : ℝ, 2 * (sig / 4) - s = sig / 2 + -s := fun s => by ring
      rcases lt_or_ge s 0 with h3 | h3
      · have := good_rational_left h2 h1 (by linarith : 0 ≤ -s)
        rw [neg_neg, ← e] at this
        rw [ite_eq_left h3.le, ite_eq_left h3]
        exact this
      · have h4 := good_mills_right hξ h1 h3
        rw [ite_eq_right h3.not_gt]
        rcases h3.eq_or_lt with h5 | h5
        · subst h5
          have h6 : sig / 4 / (2 * (sig / 4) - 0) = 1 - c0 * mills 0 := by
            rw [c0_mul_mills_zero, sub_zero]
            have := sig_pos
            field_simp; norm_num
          rw [ite_eq_left le_rfl, h6]; exact h4
        · rw [ite_eq_right h5.not_ge]; exact h4
  · have hne : ∀ s ≤ (0 : ℝ), 2 * ξ - s ≠ 0 := fun s h => by linarith
    have hl : ∀ s : ℝ, HasDerivAt (fun s : ℝ => 1 / 2 + 0.3 * s) 0.3 s := fun s => by
      simpa using ((hasDerivAt_id s).const_mul (0.3 : ℝ)).const_add (1 / 2)
    have hg := glue (c := 0) (f₁ := fun s => ξ / (2 * ξ - s)) (f₂ := fun s => 1 / 2 + 0.3 * s)
      (f₁r := fun s => ξ / (2 * ξ - s) ^ 2) (f₂r := fun _ => 0.3)
      (fun s h => (hasDerivAt_hyperbola (hne s h)).continuousAt.continuousWithinAt)
      (fun s _ => (hl s).continuousAt.continuousWithinAt)
      (by simp only [sub_zero, mul_zero, add_zero]; field_simp)
      (fun s h => (hasDerivAt_hyperbola (hne s h.le)).hasDerivWithinAt)
      (fun s _ => (hl s).hasDerivWithinAt)
    have hg2 := glue (c := 5 / 3) (f₂ := fun _ => 1) (f₂r := fun _ => 0) hg.1.continuousOn
      continuousOn_const (by norm_num) (fun s _ => hg.2 s) (fun s _ => hasDerivWithinAt_const _ _ _)
    refine ⟨_, _, hg2.1, hg2.2, fun s => ?_⟩
    rcases lt_or_ge s (5 / 3) with h3 | h3
    · rw [ite_eq_left h3.le, ite_eq_left h3]
      rcases lt_or_ge s 0 with h4 | h4
      · rw [ite_eq_left h4.le, ite_eq_left h4]
        have h5 : 1 / ξ ≤ 4 * c0 := by
          rw [div_le_iff₀ hξ]
          nlinarith [c0_mul_sig]
        refine good_hyperbola hξ (by linarith) ?_ (by linarith)
        have h6 : ξ / (2 * ξ - s) ^ 2 ≤ ξ / (2 * ξ) ^ 2 := by
          refine div_le_div_of_nonneg_left hξ.le (by positivity) ?_
          exact pow_le_pow_left₀ (by positivity) (by linarith) 2
        have h7 : ξ / (2 * ξ) ^ 2 = 1 / ξ / 4 := by field_simp; norm_num
        linarith
      · have h5 := good_linear h1 hξ1 h4 h3.le
        rw [ite_eq_right h4.not_gt]
        rcases h4.eq_or_lt with h6 | h6
        · subst h6
          have h7 : ξ / (2 * ξ - 0) = 1 / 2 + 0.3 * 0 := by
            rw [sub_zero, mul_zero, add_zero]; field_simp
          rw [ite_eq_left le_rfl, h7]; exact h5
        · rw [ite_eq_right h6.not_ge]; exact h5
    · have h5 := good_one_middle h1 hξ1 h3
      rw [ite_eq_right h3.not_gt]
      rcases h3.eq_or_lt with h6 | h6
      · subst h6
        have h7 : (1 / 2 + 0.3 * (5 / 3) : ℝ) = 1 := by norm_num
        rw [ite_eq_left le_rfl, ite_eq_right (by norm_num), h7]; exact h5
      · rw [ite_eq_right h6.not_ge]; exact h5

/-- **Case 4**, with the bound `1 / ξ`. -/
theorem exists_profile_large {ξ : ℝ} (hξ1 : sig ≤ ξ) : ∃ f fr, IsProfile ξ (1 / ξ) (1 / ξ) f fr := by
  have hs := sig_bounds
  have hξ : 0 < ξ := by linarith
  have hne : ∀ s ≤ ξ, 2 * ξ - s ≠ 0 := fun s h => by linarith
  have hg := glue (c := ξ) (f₁ := fun s => ξ / (2 * ξ - s)) (f₂ := fun _ => 1)
    (f₁r := fun s => ξ / (2 * ξ - s) ^ 2) (f₂r := fun _ => 0)
    (fun s h => (hasDerivAt_hyperbola (hne s h)).continuousAt.continuousWithinAt)
    continuousOn_const (by simp only [two_mul, add_sub_cancel_right]; exact div_self hξ.ne')
    (fun s h => (hasDerivAt_hyperbola (hne s h.le)).hasDerivWithinAt)
    (fun s _ => hasDerivWithinAt_const _ _ _)
  refine ⟨_, _, hg.1, hg.2, fun s => ?_⟩
  have hb : (0 : ℝ) ≤ 1 / ξ := by positivity
  rcases lt_or_ge s ξ with h3 | h3
  · rw [ite_eq_left h3.le, ite_eq_left h3]
    refine good_hyperbola hξ h3.le ?_ le_rfl
    have h6 : ξ / (2 * ξ - s) ^ 2 ≤ ξ / ξ ^ 2 := by
      refine div_le_div_of_nonneg_left hξ.le (by positivity) ?_
      exact pow_le_pow_left₀ hξ.le (by linarith) 2
    have h7 : ξ / ξ ^ 2 = 1 / ξ := by field_simp
    linarith
  · rw [ite_eq_right h3.not_gt]
    have h5 := good_one_large hξ h3 hb hb
    rcases h3.eq_or_lt with h6 | h6
    · subst h6
      have h7 : ξ / (2 * ξ - ξ) = 1 := by rw [two_mul, add_sub_cancel_right]; exact div_self hξ.ne'
      rw [ite_eq_left le_rfl, h7]; exact h5
    · rw [ite_eq_right h6.not_ge]; exact h5

/-- The scaling `φ(D) = f(D / r)` with `r = √k`. -/
theorem IsProfile.isTest {ξ β W r : ℝ} {f fr : ℝ → ℝ} (h : IsProfile ξ β W f fr) (hξ : 0 < ξ)
    (hr : 0 < r) (hW0 : 0 ≤ W) (hW : W ≤ r / 4) (hWξ : W * ξ ≤ 6.3) :
    IsTest (r ^ 2) (r * ξ) (β * r) (W / r) (fun D => f (D / r)) (fun D => fr (D / r) / r) where
  cont := h.cont.comp (continuous_id.div_const r)
  deriv := fun t => by
    have h1 : HasDerivWithinAt (fun D : ℝ => D / r) (1 / r) (Ici t) t :=
      ((hasDerivAt_id t).div_const r).hasDerivWithinAt
    have h2 := (h.deriv (t / r)).comp t h1 fun u hu => div_le_div_of_nonneg_right hu hr.le
    refine h2.congr_deriv ?_
    ring
  pos := fun t => (h.good _).pos
  le_one := fun t => (h.good _).le_one
  slope_nonneg := fun t => div_nonneg (h.good _).slope_nonneg hr.le
  slope_le := fun t => by
    have := div_le_div_of_nonneg_right (h.good (t / r)).slope_le hr.le
    refine this.trans (le_of_eq ?_)
    ring
  abs_mul_slope := fun t => by
    have := (h.good (t / r)).abs_mul_slope
    rw [abs_div, abs_of_pos hr] at this
    refine le_trans (le_of_eq ?_) this
    ring
  omega_nonneg := div_nonneg hW0 hr.le
  omega_mul := by
    have : W / r * (r * ξ) = W * ξ := by field_simp
    rwa [this]
  omega_le := by rw [div_le_iff₀ hr]; linarith
  main := fun a b ha hb => by
    have h1 := (h.good ((a - b) / r)).main (a / r) (b / r) (by positivity) (by positivity)
      (by ring)
    have h2 := mul_le_mul_of_nonneg_right h1 hr.le
    refine le_trans (le_of_eq ?_) h2
    field_simp

end OneSelfAnnihilationLoopTurnsSquareRootRate
