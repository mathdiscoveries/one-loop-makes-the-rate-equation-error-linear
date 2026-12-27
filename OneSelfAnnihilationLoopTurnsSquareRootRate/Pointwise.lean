/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OneSelfAnnihilationLoopTurnsSquareRootRate.Taylor
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# From a test function to a bound at every state

A test function for given `k, x > 0` and a bound `B` is a continuous function `φ` with values in `(0, 1]` and
a right derivative `φr ≥ 0` at every point. It satisfies the scalar inequality of Lemma A.4 of the written
proof, here written before the maximum over `μ = min (N₀, M)` is taken, and the side conditions
`φr ≤ ω φ ^ 2`, `|D| φr(D) ≤ 1`, `0 ≤ ω ≤ 1 / 4` and `ω x ≤ 6.3`, which come from Lemma A.5. For such a function
and every `D` there is a number `M' ≥ 0` that bounds `φr` from above on `[D - 1, D + 1]` and for which the
right side of inequality (A.3) of the written proof plus `N₀ - x` is at most `B + 40`, for all `N₀, M ≥ 0` with
`N₀ - M = D` (`IsTest.exists_slope`). This takes the place of the inequalities (A.4) and (A.5) in the proof of
Proposition A.6.
-/

@[expose] public section

open Set

namespace OneSelfAnnihilationLoopTurnsSquareRootRate

/-- `φ` with the right derivative `φr` is a test function for `k`, `x` and the bound `B`. In the field `main`,
`a` and `b` stand for `N₀` and `M`. -/
structure IsTest (k x B ω : ℝ) (φ φr : ℝ → ℝ) : Prop where
  cont : Continuous φ
  deriv : ∀ t, HasDerivWithinAt φ (φr t) (Ici t) t
  pos : ∀ t, 0 < φ t
  le_one : ∀ t, φ t ≤ 1
  slope_nonneg : ∀ t, 0 ≤ φr t
  slope_le : ∀ t, φr t ≤ ω * φ t ^ 2
  abs_mul_slope : ∀ t, |t| * φr t ≤ 1
  omega_nonneg : 0 ≤ ω
  omega_mul : ω * x ≤ 6.3
  omega_le : ω ≤ 1 / 4
  main : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
    k * φr (a - b) + a - x - φ (a - b) * (a - b - x + a * b / x) ≤ B

namespace IsTest

variable {k x B ω : ℝ} {φ φr : ℝ → ℝ} (h : IsTest k x B ω φ φr)
include h

theorem mono : Monotone φ := fun a b hab => by
  have := le_sub_of_le_slope h.cont h.deriv hab fun t _ => h.slope_nonneg t
  linarith

/-- The function `1 / φ` decreases at rate at most `ω`. -/
theorem inv_sub_le {a b : ℝ} (hab : a ≤ b) : φ b - φ a ≤ ω * (b - a) * (φ a * φ b) := by
  have hi : ∀ t, HasDerivWithinAt (fun t => (φ t)⁻¹) (-φr t / φ t ^ 2) (Ici t) t := fun t =>
    (h.deriv t).inv (h.pos t).ne'
  have h1 := le_sub_of_le_slope (h.cont.inv₀ fun t => (h.pos t).ne') hi (m := -ω) hab fun t _ => by
    rw [neg_div, neg_le_neg_iff, div_le_iff₀ (pow_pos (h.pos t) 2)]
    exact h.slope_le t
  simp only [Pi.inv_apply] at h1
  have ha := h.pos a
  have hb := h.pos b
  have h2 : φ b - φ a = ((φ a)⁻¹ - (φ b)⁻¹) * (φ a * φ b) := by field_simp
  rw [h2]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem near_le {D t : ℝ} (h2 : t ≤ D + 1) : φ t ≤ 4 / 3 * φ D := by
  rcases le_total t D with ht | ht
  · have := h.mono ht
    linarith [h.pos D]
  · have h3 := h.inv_sub_le ht
    have hD := h.pos D
    have ht0 := h.pos t
    have h4 : ω * (t - D) ≤ 1 / 4 := by
      have := mul_le_mul h.omega_le (by linarith : t - D ≤ 1) (by linarith) (by norm_num)
      linarith
    have h5 : ω * (t - D) * (φ D * φ t) ≤ 1 / 4 * (1 * φ t) :=
      mul_le_mul h4 (mul_le_mul_of_nonneg_right (h.le_one D) ht0.le) (by positivity) (by norm_num)
    linarith

theorem abs_sub_le {D t : ℝ} (h1 : D - 1 ≤ t) (h2 : t ≤ D + 1) :
    |φ t - φ D| ≤ 4 / 3 * ω * φ D ^ 2 := by
  have hD := h.pos D
  have ht0 := h.pos t
  have hω := h.omega_nonneg
  rcases le_total t D with ht | ht
  · have h3 := h.inv_sub_le ht
    have h4 := h.mono ht
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    have h5 : ω * (D - t) * (φ t * φ D) ≤ ω * 1 * (φ D * φ D) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hω)
        (mul_le_mul_of_nonneg_right h4 hD.le) (by positivity) (by positivity)
    nlinarith [mul_nonneg hω (sq_nonneg (φ D))]
  · have h3 := h.inv_sub_le ht
    have h4 := h.mono ht
    rw [abs_of_nonneg (by linarith)]
    have h5 : ω * (t - D) * (φ D * φ t) ≤ ω * 1 * (φ D * (4 / 3 * φ D)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hω)
        (mul_le_mul_of_nonneg_left (h.near_le h2) hD.le) (by positivity) (by positivity)
    nlinarith

/-- The left side of the scalar inequality without the slope term, at `N₀ = max D 0 + μ` and
`M = max (-D) 0 + μ`. -/
noncomputable def val (x : ℝ) (φ : ℝ → ℝ) (D μ : ℝ) : ℝ :=
  max D 0 + μ - x - φ D * (D - x + μ * (μ + |D|) / x)

omit h in
theorem prod_eq (D μ : ℝ) : (max D 0 + μ) * (max (-D) 0 + μ) = μ * (μ + |D|) := by
  rcases le_total 0 D with hD | hD
  · rw [max_eq_left hD, max_eq_right (by linarith), abs_of_nonneg hD]; ring
  · rw [max_eq_right hD, max_eq_left (by linarith), abs_of_nonpos hD]; ring

omit h in
theorem max_sub_max_neg (D : ℝ) : max D 0 - max (-D) 0 = D := by
  rcases le_total 0 D with hD | hD
  · rw [max_eq_left hD, max_eq_right (by linarith)]; ring
  · rw [max_eq_right hD, max_eq_left (by linarith)]; ring

theorem slope_add_val_le (t : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) : k * φr t + val x φ t μ ≤ B := by
  have h1 := h.main (max t 0 + μ) (max (-t) 0 + μ) (by positivity) (by positivity)
  have h2 : max t 0 + μ - (max (-t) 0 + μ) = t := by linarith [max_sub_max_neg t]
  rw [h2, prod_eq] at h1
  rw [val]; linarith

/-- The step from the largest slope on `[D - 1, D + 1]` to the slope at one point, for the values of `μ`
that matter. -/
theorem slope_add_val_near (hx : 0 < x) {D t μ : ℝ} (h1 : D - 1 ≤ t) (h2 : t ≤ D + 1) (hμ : 0 ≤ μ)
    (hs : |D| * |φ t - φ D| ≤ 5 / 4) (hp : φ D * μ ≤ x / 2) (hq : φ D * |D| * μ ≤ x * μ) :
    k * φr t + val x φ D μ ≤ B + 19 := by
  have h3 := h.slope_add_val_le t hμ
  have hD := h.pos D
  have ht0 := h.pos t
  have hω := h.omega_nonneg
  have hd := h.abs_sub_le h1 h2
  have hωx := h.omega_mul
  -- the terms of the difference
  have e1 : max D 0 - max t 0 ≤ 1 := by
    have := abs_max_sub_max_le_abs D t 0
    have h4 : |D - t| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith [le_abs_self (max D 0 - max t 0)]
  have e2 : φ t * t - φ D * D ≤ 1 + 5 / 4 := by
    have h4 : (φ t - φ D) * D ≤ 5 / 4 := by
      refine le_trans ?_ hs
      rw [← abs_mul, mul_comm]; exact le_abs_self _
    have h5 : φ t * (t - D) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (by linarith : t - D ≤ 1) ht0.le
      linarith [h.le_one t]
    linarith
  have hsq : φ D ^ 2 ≤ 1 := pow_le_one₀ hD.le (h.le_one D)
  have e3 : x * (φ D - φ t) ≤ 8.4 := by
    have h4 : φ D - φ t ≤ 4 / 3 * ω * φ D ^ 2 := by
      rw [abs_sub_comm] at hd; exact (le_abs_self _).trans hd
    have h5 : x * (4 / 3 * ω * φ D ^ 2) ≤ x * (4 / 3 * ω * 1) := by gcongr
    have h6 := mul_le_mul_of_nonneg_left h4 hx.le
    nlinarith
  have hP : 0 ≤ μ * (μ + |D|) := by positivity
  have e4 : (φ t * (μ * (μ + |t|)) - φ D * (μ * (μ + |D|))) / x ≤ 6.3 + 2 / 3 := by
    rw [div_le_iff₀ hx]
    have h4 : |t| - |D| ≤ 1 := by
      have := abs_sub_abs_le_abs_sub t D
      have h5 : |t - D| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      linarith
    have h5 : (φ t - φ D) * (μ * (μ + |D|)) ≤ 4 / 3 * ω * φ D ^ 2 * (μ * (μ + |D|)) :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans hd) hP
    have h6 : φ D ^ 2 * (μ * (μ + |D|)) ≤ 3 / 4 * x ^ 2 := by
      have h7 : (φ D * μ) ^ 2 ≤ (x / 2) ^ 2 := pow_le_pow_left₀ (by positivity) hp 2
      have h8 : φ D * (φ D * |D| * μ) ≤ φ D * (x * μ) := mul_le_mul_of_nonneg_left hq hD.le
      have h9 : x * (φ D * μ) ≤ x * (x / 2) := mul_le_mul_of_nonneg_left hp hx.le
      nlinarith
    have h10 : 4 / 3 * ω * φ D ^ 2 * (μ * (μ + |D|)) ≤ 6.3 * x := by
      have h11 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 4 / 3 * ω)
      have h12 := mul_le_mul_of_nonneg_right hωx hx.le
      nlinarith
    have h13 : φ t * (μ * (|t| - |D|)) ≤ 2 / 3 * x := by
      have h14 : φ t * (μ * (|t| - |D|)) ≤ φ t * (μ * 1) := by gcongr
      have h15 := mul_le_mul_of_nonneg_right (h.near_le h2) hμ
      nlinarith
    nlinarith
  have h16 : val x φ D μ - val x φ t μ = (max D 0 - max t 0) + (φ t * t - φ D * D) + x * (φ D - φ t)
      + (φ t * (μ * (μ + |t|)) - φ D * (μ * (μ + |D|))) / x := by
    rw [val, val]; ring
  linarith

/-- The maximum over `μ`, with the terms from the second-order part of the generator. -/
theorem val_add_le (hx : 0 < x) (D : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) :
    ∃ ν, 0 ≤ ν ∧ φ D * ν ≤ x / 2 ∧ φ D * |D| * ν ≤ x * ν ∧
      2 * ω * φ D ^ 2 * μ + ω * φ D ^ 2 * (μ * (μ + |D|)) / x + val x φ D μ ≤ val x φ D ν + 20 := by
  have hD := h.pos D
  have hD1 := h.le_one D
  have hω := h.omega_nonneg
  have hωx := h.omega_mul
  have hω4 := h.omega_le
  set f := φ D with hf
  set X := x / f with hX
  set q := f * μ / x with hq
  set w := f * |D| / x with hw
  have hX0 : 0 < X := by positivity
  have hq0 : 0 ≤ q := by positivity
  have hw0 : 0 ≤ w := by positivity
  have ha0 : 0 ≤ ω * x := by positivity
  have hXa : 4 * (ω * x) ≤ X := by
    rw [hX, le_div_iff₀ hD]
    have : ω * f ≤ 1 / 4 * 1 := mul_le_mul hω4 hD1 hD.le (by norm_num)
    nlinarith
  have hv : ∀ ν, val x φ D ν = val x φ D 0 + X * (f * ν / x - (f * ν / x) ^ 2 - f * ν / x * w) := by
    intro ν
    rw [val, val, ← hf, hX, hw]
    field_simp
    ring
  have h1 : 2 * ω * f ^ 2 * μ ≤ 2 * (ω * x) * q := by
    have h2 : 2 * ω * f ^ 2 * μ = 2 * (ω * x) * q * f := by rw [hq]; field_simp
    rw [h2]
    exact mul_le_of_le_one_right (by positivity) hD1
  have h3 : ω * f ^ 2 * (μ * (μ + |D|)) / x = ω * x * (q ^ 2 + q * w) := by
    rw [hq, hw]; field_simp
  rcases le_total w 1 with hw1 | hw1
  · refine ⟨(1 - w) / 2 * X, by have := sub_nonneg.2 hw1; positivity, ?_, ?_, ?_⟩
    · have : f * ((1 - w) / 2 * X) = (1 - w) / 2 * x := by rw [hX]; field_simp
      rw [this]; nlinarith
    · refine mul_le_mul_of_nonneg_right ?_ (by have := sub_nonneg.2 hw1; positivity)
      rwa [hw, div_le_one hx] at hw1
    · have h4 : f * ((1 - w) / 2 * X) / x = (1 - w) / 2 := by rw [hX]; field_simp
      rw [hv μ, hv ((1 - w) / 2 * X), h4, ← hq, h3]
      have h5 : X * (q - q ^ 2 - q * w) - X * ((1 - w) / 2 - ((1 - w) / 2) ^ 2 - (1 - w) / 2 * w)
          = -(X * (q - (1 - w) / 2) ^ 2) := by ring
      have h6 : 4 * (ω * x) * (q - (1 - w) / 2) ^ 2 ≤ X * (q - (1 - w) / 2) ^ 2 :=
        mul_le_mul_of_nonneg_right hXa (sq_nonneg _)
      have h7 : 2 * q + q ^ 2 + q * w - 4 * (q - (1 - w) / 2) ^ 2 ≤ 3.1 := by
        nlinarith [sq_nonneg (q - 1), sq_nonneg (q - (1 - w)), mul_nonneg hq0 hw0,
          mul_nonneg hw0 (sub_nonneg.2 hw1), sq_nonneg (3 * q - 3 + w), sq_nonneg (6 * q - 6 + 3 * w)]
      have h8 := mul_le_mul_of_nonneg_left h7 ha0
      nlinarith
  · refine ⟨0, le_rfl, by simp; positivity, by simp, ?_⟩
    rw [hv μ, ← hq, h3]
    have h5 : X * (q - q ^ 2 - q * w) ≤ 4 * (ω * x) * (q - q ^ 2 - q * w) := by
      refine mul_le_mul_of_nonpos_right hXa ?_
      nlinarith [mul_nonneg hq0 (sub_nonneg.2 hw1), sq_nonneg q]
    have h7 : 2 * q + q ^ 2 + q * w + 4 * (q - q ^ 2 - q * w) ≤ 3.1 := by
      nlinarith [mul_nonneg hq0 (sub_nonneg.2 hw1), sq_nonneg (q - 1 / 2)]
    have h8 := mul_le_mul_of_nonneg_left h7 ha0
    nlinarith

/-- The bound for the generator at one value of `D`, for all `a = N₀` and `b = M` with difference `D`. -/
theorem exists_slope (hk : 0 < k) (hx : 0 < x) (D : ℝ) :
    ∃ M', 0 ≤ M' ∧ (∀ t ∈ Icc (D - 1) (D + 1), φr t ≤ M') ∧ ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a - b = D →
      -φ D * (D - x + a * b / x) + M' / 2 * (2 * k + a + b + a * b / x) + a - x ≤ B + 40 := by
  have hD := h.pos D
  have hω := h.omega_nonneg
  have hne : (φr '' Icc (D - 1) (D + 1)).Nonempty := ⟨φr D, D, ⟨by linarith, by linarith⟩, rfl⟩
  have b1 : ∀ t ∈ Icc (D - 1) (D + 1), φr t ≤ 2 * ω * φ D ^ 2 := by
    intro t ht
    have h1 := h.slope_le t
    have h2 : φ t ^ 2 ≤ (4 / 3 * φ D) ^ 2 := pow_le_pow_left₀ (h.pos t).le (h.near_le ht.2) 2
    have h3 := mul_le_mul_of_nonneg_left h2 hω
    nlinarith [mul_nonneg hω (sq_nonneg (φ D))]
  have hbdd : BddAbove (φr '' Icc (D - 1) (D + 1)) := ⟨2 * ω * φ D ^ 2, by rintro _ ⟨t, ht, rfl⟩; exact b1 t ht⟩
  set M' := sSup (φr '' Icc (D - 1) (D + 1)) with hM'
  have hle : ∀ t ∈ Icc (D - 1) (D + 1), φr t ≤ M' := fun t ht => le_csSup hbdd ⟨t, ht, rfl⟩
  have hM0 : 0 ≤ M' := (h.slope_nonneg D).trans (hle D ⟨by linarith, by linarith⟩)
  have hM1 : M' ≤ 2 * ω * φ D ^ 2 := csSup_le hne (by rintro _ ⟨t, ht, rfl⟩; exact b1 t ht)
  have hM2 : |D| * M' ≤ 5 / 4 := by
    rcases (abs_nonneg D).eq_or_lt with h0 | h0
    · rw [← h0]; norm_num
    · rw [mul_comm, ← le_div_iff₀ h0]
      refine csSup_le hne ?_
      rintro _ ⟨t, ht, rfl⟩
      rw [le_div_iff₀ h0]
      have h1 := h.abs_mul_slope t
      have h2 : |D| ≤ |t| + 1 := by
        have h3 := abs_sub_abs_le_abs_sub D t
        have h4 : |D - t| ≤ 1 := abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
        linarith
      have h3 : φr t ≤ 1 / 4 := by
        have h4 := h.slope_le t
        have h5 : φ t ^ 2 ≤ 1 := pow_le_one₀ (h.pos t).le (h.le_one t)
        nlinarith [h.omega_le]
      nlinarith [h.slope_nonneg t]
  have hM3 : ∀ t ∈ Icc (D - 1) (D + 1), |D| * |φ t - φ D| ≤ 5 / 4 := by
    intro t ht
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg D)) hM2
    rcases le_total t D with h1 | h1
    · have h2 := sub_le_of_slope_le h.cont h.deriv h1 (M := M') fun s hs =>
        hle s ⟨by linarith [hs.1, ht.1], by linarith [hs.2]⟩
      have h3 := h.mono h1
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      nlinarith [ht.1]
    · have h2 := sub_le_of_slope_le h.cont h.deriv h1 (M := M') fun s hs =>
        hle s ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩
      have h3 := h.mono h1
      rw [abs_of_nonneg (by linarith)]
      nlinarith [ht.2]
  refine ⟨M', hM0, hle, fun a b ha hb hab => ?_⟩
  -- the smaller of the two numbers
  obtain ⟨μ, hμ, rfl, rfl⟩ : ∃ μ, 0 ≤ μ ∧ a = max D 0 + μ ∧ b = max (-D) 0 + μ := by
    rcases le_total 0 D with h1 | h1
    · exact ⟨b, hb, by rw [max_eq_left h1]; linarith, by rw [max_eq_right (by linarith)]; ring⟩
    · exact ⟨a, ha, by rw [max_eq_right h1]; ring, by rw [max_eq_left (by linarith)]; linarith⟩
  rw [prod_eq]
  have hsum : max D 0 + μ + (max (-D) 0 + μ) = |D| + 2 * μ := by
    rcases le_total 0 D with h1 | h1
    · rw [max_eq_left h1, max_eq_right (by linarith), abs_of_nonneg h1]; ring
    · rw [max_eq_right h1, max_eq_left (by linarith), abs_of_nonpos h1]; ring
  obtain ⟨ν, hν, hν1, hν2, hν3⟩ := h.val_add_le hx D hμ
  have h1 : k * M' + val x φ D ν ≤ B + 19 := by
    have h2 : M' ≤ (B + 19 - val x φ D ν) / k := by
      refine csSup_le hne ?_
      rintro _ ⟨t, ht, rfl⟩
      rw [le_div_iff₀ hk]
      have := h.slope_add_val_near hx ht.1 ht.2 hν (hM3 t ht) hν1 hν2
      linarith
    rw [le_div_iff₀ hk] at h2
    linarith
  have h3 : M' * μ ≤ 2 * ω * φ D ^ 2 * μ := mul_le_mul_of_nonneg_right hM1 hμ
  have hP : 0 ≤ μ * (μ + |D|) / x := by positivity
  have h4 : M' / 2 * (μ * (μ + |D|) / x) ≤ ω * φ D ^ 2 * (μ * (μ + |D|)) / x := by
    have := mul_le_mul_of_nonneg_right hM1 hP
    have h5 : ω * φ D ^ 2 * (μ * (μ + |D|)) / x = ω * φ D ^ 2 * (μ * (μ + |D|) / x) := by ring
    rw [h5]; linarith
  have h6 : -φ D * (D - x + μ * (μ + |D|) / x)
      + M' / 2 * (2 * k + (max D 0 + μ) + (max (-D) 0 + μ) + μ * (μ + |D|) / x) + (max D 0 + μ) - x
      = k * M' + |D| * M' / 2 + M' * μ + M' / 2 * (μ * (μ + |D|) / x) + val x φ D μ := by
    rw [val]
    linear_combination (M' / 2) * hsum
  rw [h6]
  linarith

end IsTest

end OneSelfAnnihilationLoopTurnsSquareRootRate
