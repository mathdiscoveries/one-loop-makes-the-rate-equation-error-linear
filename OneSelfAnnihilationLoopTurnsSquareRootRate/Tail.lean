/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OneSelfAnnihilationLoopTurnsSquareRootRate.SymmGen
public import OneSelfAnnihilationLoopTurnsSquareRootRate.Perturb

/-!
# The tail of the total copy number

`IsStationary.Ex_tail_le` bounds `E[T² ; T > 2K]` by `90` for `K ≥ 1`. It takes the place of the comparison
with a Poisson variable in (1.1) of the written proof. It follows from the balances of the second and the
fourth power of `max (T - K) 0`.
-/

@[expose] public section

open Finset

namespace OneSelfAnnihilationLoopTurnsSquareRootRate

variable {d : ℕ}

theorem Net.gen_count_mono (S : Net d) {φ : ℕ → ℝ} (hφ : Monotone φ) (n : State d) :
    S.gen (fun n => φ (count n)) n
      ≤ S.K * (φ (count n + 1) - φ (count n)) - count n * (φ (count n) - φ (count n - 1)) := by
  rw [S.gen_symm]
  have h1 : ∑ i, S.k i * (φ (count (n + e i)) - φ (count n)) = S.K * (φ (count n + 1) - φ (count n)) := by
    simp only [count_add, count_e]; rw [← sum_mul]; rfl
  have h2 : ∑ i, (n i : ℝ) * (φ (count (n - e i)) - φ (count n))
      = -(count n * (φ (count n) - φ (count n - 1))) := by
    have h3 : ∀ i, (n i : ℝ) * (φ (count (n - e i)) - φ (count n))
        = n i * (φ (count n - 1) - φ (count n)) := fun i => by
      rcases Nat.eq_zero_or_pos (n i) with h | h
      · simp [h]
      · rw [← count_sub_e h, Nat.add_sub_cancel]
    rw [sum_congr rfl fun i _ => h3 i, ← sum_mul]
    have h4 : ∑ i, (n i : ℝ) = count n := by simp [count]
    rw [h4]; ring
  have h3 : ∑ i, ∑ j, S.a i j * pr i j n * (φ (count (n - e i - e j)) - φ (count n)) ≤ 0 :=
    sum_nonpos fun i _ => sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (S.a_nonneg i j) (pr_nonneg i j n))
      (sub_nonpos.2 (hφ (count_mono fun l => (Nat.sub_le _ _).trans (Nat.sub_le _ _))))
  rw [h1, h2]; linarith

/-- The excess `max (T - K) 0`. -/
noncomputable def exc (K : ℝ) (m : ℕ) : ℝ := max ((m : ℝ) - K) 0

theorem exc_nonneg (K : ℝ) (m : ℕ) : 0 ≤ exc K m := le_max_right _ _

theorem exc_mono (K : ℝ) : Monotone (exc K) := fun _ _ h =>
  max_le_max_right _ (sub_le_sub_right (Nat.cast_le.2 h) _)

theorem exc_tame (K : ℝ) : Tame fun n : State d => exc K (count n) :=
  (Tame.total.sub (Tame.const K)).max (Tame.const 0)

/-- For a positive even power of the excess, the birth and dilution terms are at most those of steps of `+1` and
`-1` from the present excess, with the dilution rate `K + exc K m`. -/
theorem exc_step {K : ℝ} (hK : 0 ≤ K) {j : ℕ} (hj : j ≠ 0) (hj2 : Even j) (m : ℕ) :
    K * (exc K (m + 1) ^ j - exc K m ^ j) - m * (exc K m ^ j - exc K (m - 1) ^ j)
      ≤ K * ((exc K m + 1) ^ j - exc K m ^ j)
        - (K + exc K m) * (exc K m ^ j - (exc K m - 1) ^ j) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have e1 : exc K (m + 1) ≤ exc K m + 1 := by
    unfold exc; push_cast
    rcases le_total ((m : ℝ) - K) 0 with h | h
    · rw [max_eq_right h]; exact max_le (by linarith) (by linarith)
    · rw [max_eq_left h]; exact max_le (by linarith) (by linarith)
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exc_nonneg K (m + 1)) e1 j) hK
  rcases le_total ((m : ℝ) - K) 0 with h | h
  · have h0 : exc K m = 0 := max_eq_right h
    have h2 : exc K (m - 1) = 0 := le_antisymm (h0 ▸ exc_mono K (Nat.sub_le m 1)) (exc_nonneg K _)
    rw [h0] at h1 ⊢
    rw [h2, zero_pow hj]
    have h3 : (0 - 1 : ℝ) ^ j = 1 := by rw [zero_sub, hj2.neg_one_pow]
    rw [h3]
    linarith
  · have h0 : exc K m = (m : ℝ) - K := max_eq_left h
    have h2 : (m : ℝ) * exc K (m - 1) ^ j ≤ m * (exc K m - 1) ^ j := by
      rcases Nat.eq_zero_or_pos m with hm | hm
      · simp [hm]
      · refine mul_le_mul_of_nonneg_left ?_ hm0
        have h3 : exc K (m - 1) = max (exc K m - 1) 0 := by
          rw [h0]; unfold exc; rw [Nat.cast_sub hm]; push_cast; ring_nf
        rw [h3]
        rcases le_total (exc K m - 1) 0 with h4 | h4
        · rw [max_eq_right h4, zero_pow hj]; exact hj2.pow_nonneg _
        · rw [max_eq_left h4]
    have h3 : K + exc K m = m := by rw [h0]; ring
    rw [h3]
    linarith

section

variable {S : Net d} {p : State d → ℝ} (hp : IsStationary S p)
include hp

theorem IsStationary.Ex_exc_sq (hK : 1 ≤ S.K) : Ex p (fun n => exc S.K (count n) ^ 2) ≤ 5 / 3 * S.K := by
  have ht := (exc_tame (d := d) S.K).pow 2
  have h := hp.nonneg_of_gen_le (f := fun n => exc S.K (count n) ^ 2)
    (g := fun n => (2 * S.K + 1 / 2) - 3 / 2 * exc S.K (count n) ^ 2) ht
    ((Tame.const _).sub ((Tame.const _).mul ht)) fun n => by
      refine (S.gen_count_mono (φ := fun m => exc S.K m ^ 2)
        (fun a b h => pow_le_pow_left₀ (exc_nonneg _ _) (exc_mono _ h) 2) n).trans ?_
      refine (exc_step S.K_nonneg two_ne_zero even_two (count n)).trans ?_
      nlinarith [sq_nonneg (exc S.K (count n) - 1)]
  rw [hp.Ex_sub (Tame.const _) ((Tame.const _).mul ht), hp.Ex_const, Ex_const_mul] at h
  linarith

theorem IsStationary.Ex_exc_four (hK : 1 ≤ S.K) :
    Ex p (fun n => exc S.K (count n) ^ 4) ≤ 45 / 2 * S.K ^ 2 := by
  have ht := (exc_tame (d := d) S.K).pow 4
  have ht2 := (exc_tame (d := d) S.K).pow 2
  have h := hp.nonneg_of_gen_le (f := fun n => exc S.K (count n) ^ 4)
    (g := fun n => (2 * S.K + 1 / 2) + 12 * S.K * exc S.K (count n) ^ 2 - exc S.K (count n) ^ 4) ht
    (((Tame.const _).add ((Tame.const _).mul ht2)).sub ht) fun n => by
      refine (S.gen_count_mono (φ := fun m => exc S.K m ^ 4)
        (fun a b h => pow_le_pow_left₀ (exc_nonneg _ _) (exc_mono _ h) 4) n).trans ?_
      refine (exc_step S.K_nonneg four_ne_zero (by decide) (count n)).trans ?_
      have h0 := exc_nonneg S.K (count n)
      generalize exc S.K (count n) = u at h0
      have a1 : S.K * ((u + 1) ^ 4 - u ^ 4) - (S.K + u) * (u ^ 4 - (u - 1) ^ 4)
          = S.K * (12 * u ^ 2 + 2) - 4 * u ^ 4 + 6 * u ^ 3 - 4 * u ^ 2 + u := by ring
      rw [a1]
      nlinarith [sq_nonneg (u - 1), mul_nonneg (sq_nonneg u) (sq_nonneg (u - 1)), sq_nonneg u]
  rw [hp.Ex_sub ((Tame.const _).add ((Tame.const _).mul ht2)) ht,
    hp.Ex_add (Tame.const _) ((Tame.const _).mul ht2), hp.Ex_const, Ex_const_mul] at h
  have h2 := mul_le_mul_of_nonneg_left (hp.Ex_exc_sq hK) (by linarith : 0 ≤ 12 * S.K)
  nlinarith

end

open scoped Classical in
/-- The function `T² 1{T > 2K}`. -/
noncomputable def tail (K : ℝ) (n : State d) : ℝ := if 2 * K < count n then (count n : ℝ) ^ 2 else 0

theorem tail_nonneg (K : ℝ) (n : State d) : 0 ≤ tail K n := by unfold tail; split_ifs <;> positivity

theorem tail_tame (K : ℝ) : Tame (tail K : State d → ℝ) := by
  classical
  exact (Tame.total.pow 2).ite _ (Tame.const 0)

/-- A product of two copy numbers is at most `2K` times one of them, up to the tail. -/
theorem mul_le_tail {K : ℝ} (hK : 0 ≤ K) (n : State d) (i j : Fin d) :
    (n i : ℝ) * n j ≤ 2 * K * n i + tail K n := by
  have hi : (n i : ℝ) ≤ count n := by exact_mod_cast le_count n i
  have hj : (n j : ℝ) ≤ count n := by exact_mod_cast le_count n j
  have h0 : (0 : ℝ) ≤ n i := Nat.cast_nonneg _
  have h1 : (0 : ℝ) ≤ n j := Nat.cast_nonneg _
  unfold tail
  split_ifs with h
  · have h2 := mul_le_mul hi hj h1 (h0.trans hi)
    have := mul_nonneg (mul_nonneg two_pos.le hK) h0
    nlinarith
  · have := mul_le_mul_of_nonneg_left (hj.trans (not_lt.1 h)) h0
    linarith

theorem IsStationary.Ex_tail_le {S : Net d} {p : State d → ℝ} (hp : IsStationary S p) (hK : 1 ≤ S.K) :
    Ex p (tail S.K) ≤ 90 := by
  have hK0 : 0 < S.K := by linarith
  have ht := (exc_tame (d := d) S.K).pow 4
  have h := hp.Ex_mono (tail_tame S.K) ((Tame.const (4 / S.K ^ 2)).mul ht) fun n => by
    unfold tail
    split_ifs with h
    · have h1 : exc S.K (count n) = count n - S.K := max_eq_left (by linarith)
      rw [h1, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      set u := (count n : ℝ) - S.K with hu
      have h2 : (count n : ℝ) = S.K + u := by rw [hu]; ring
      have h3 : S.K < u := by linarith
      have h4 : (count n : ℝ) ^ 2 ≤ 4 * u ^ 2 := by rw [h2]; nlinarith
      have h5 : S.K ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hK0.le h3.le 2
      calc (count n : ℝ) ^ 2 * S.K ^ 2 ≤ 4 * u ^ 2 * u ^ 2 :=
            mul_le_mul h4 h5 (by positivity) (by positivity)
        _ = 4 * u ^ 4 := by ring
    · have := exc_nonneg S.K (count n)
      positivity
  rw [Ex_const_mul] at h
  have h2 := mul_le_mul_of_nonneg_left (hp.Ex_exc_four hK) (by positivity : 0 ≤ 4 / S.K ^ 2)
  have h3 : 4 / S.K ^ 2 * (45 / 2 * S.K ^ 2) = 90 := by field_simp; norm_num
  linarith

end OneSelfAnnihilationLoopTurnsSquareRootRate
