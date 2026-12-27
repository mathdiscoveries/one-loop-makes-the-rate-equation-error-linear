/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OneSelfAnnihilationLoopTurnsSquareRootRate.Uniqueness
public import Mathlib.Data.Fin.VecNotation

/-!
# The generator for one, two and three species, written out

`Net.gen_one` and `Net.gen_two` take functions of natural copy numbers. `Net.gen_two_real` and
`Net.gen_three_real` take functions of real arguments. `IsStationary.pair_sq` uses `Net.gen_two_real` for the
square of a difference.
-/

@[expose] public section

open Finset

namespace OneSelfAnnihilationLoopTurnsSquareRootRate

theorem Net.gen_one (S : Net 1) (Y : ℕ → ℝ) (n : State 1) :
    S.gen (fun n => Y (n 0)) n = S.k 0 * (Y (n 0 + 1) - Y (n 0)) + n 0 * (Y (n 0 - 1) - Y (n 0))
      + S.c 0 0 * n 0 * ((n 0 : ℝ) - 1) * (Y (n 0 - 2) - Y (n 0)) := by
  simp only [Net.gen, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_one, Net.rate, target,
    Pi.add_apply, Pi.sub_apply, e_apply, lt_irrefl, ite_true, ite_false, zero_mul, Nat.sub_sub]
  ring

theorem Net.gen_two (S : Net 2) (Y : ℕ → ℕ → ℝ) (n : State 2) :
    S.gen (fun n => Y (n 0) (n 1)) n
      = S.k 0 * (Y (n 0 + 1) (n 1) - Y (n 0) (n 1)) + S.k 1 * (Y (n 0) (n 1 + 1) - Y (n 0) (n 1))
      + n 0 * (Y (n 0 - 1) (n 1) - Y (n 0) (n 1)) + n 1 * (Y (n 0) (n 1 - 1) - Y (n 0) (n 1))
      + S.c 0 0 * n 0 * ((n 0 : ℝ) - 1) * (Y (n 0 - 2) (n 1) - Y (n 0) (n 1))
      + S.c 1 1 * n 1 * ((n 1 : ℝ) - 1) * (Y (n 0) (n 1 - 2) - Y (n 0) (n 1))
      + S.c 0 1 * n 0 * n 1 * (Y (n 0 - 1) (n 1 - 1) - Y (n 0) (n 1)) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hlt : (0 : Fin 2) < 1 := by decide
  have hlt' : ¬ (1 : Fin 2) < 0 := by decide
  simp only [Net.gen, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, Net.rate, target,
    Pi.add_apply, Pi.sub_apply, e_apply, lt_irrefl, h01, h10, hlt, hlt', ite_true, ite_false,
    zero_mul, Nat.sub_sub, Nat.add_zero, Nat.zero_add, Nat.sub_zero]
  ring

theorem Net.gen_two_real (S : Net 2) (F : ℝ → ℝ → ℝ) (n : State 2) :
    S.gen (fun n => F (n 0) (n 1)) n
      = S.k 0 * (F (n 0 + 1) (n 1) - F (n 0) (n 1)) + S.k 1 * (F (n 0) (n 1 + 1) - F (n 0) (n 1))
      + n 0 * (F (n 0 - 1) (n 1) - F (n 0) (n 1)) + n 1 * (F (n 0) (n 1 - 1) - F (n 0) (n 1))
      + S.c 0 0 * n 0 * ((n 0 : ℝ) - 1) * (F (n 0 - 2) (n 1) - F (n 0) (n 1))
      + S.c 1 1 * n 1 * ((n 1 : ℝ) - 1) * (F (n 0) (n 1 - 2) - F (n 0) (n 1))
      + S.c 0 1 * n 0 * n 1 * (F (n 0 - 1) (n 1 - 1) - F (n 0) (n 1)) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hlt : (0 : Fin 2) < 1 := by decide
  have hlt' : ¬ (1 : Fin 2) < 0 := by decide
  have h := S.gen_real (fun x => F (x 0) (x 1)) n
  simp only [toReal] at h
  rw [h]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, Net.rate, jump, toReal,
    Pi.add_apply, lt_irrefl, h01, h10, hlt, hlt', ite_true, ite_false, zero_mul, add_zero, neg_zero,
    mul_one, mul_zero, zero_sub, sub_zero, zero_add, ← sub_eq_add_neg]
  ring

theorem Net.gen_three_real (S : Net 3) (F : ℝ → ℝ → ℝ → ℝ) (n : State 3) :
    S.gen (fun n => F (n 0) (n 1) (n 2)) n
      = S.k 0 * (F (n 0 + 1) (n 1) (n 2) - F (n 0) (n 1) (n 2))
      + S.k 1 * (F (n 0) (n 1 + 1) (n 2) - F (n 0) (n 1) (n 2))
      + S.k 2 * (F (n 0) (n 1) (n 2 + 1) - F (n 0) (n 1) (n 2))
      + n 0 * (F (n 0 - 1) (n 1) (n 2) - F (n 0) (n 1) (n 2))
      + n 1 * (F (n 0) (n 1 - 1) (n 2) - F (n 0) (n 1) (n 2))
      + n 2 * (F (n 0) (n 1) (n 2 - 1) - F (n 0) (n 1) (n 2))
      + S.c 0 0 * n 0 * ((n 0 : ℝ) - 1) * (F (n 0 - 2) (n 1) (n 2) - F (n 0) (n 1) (n 2))
      + S.c 1 1 * n 1 * ((n 1 : ℝ) - 1) * (F (n 0) (n 1 - 2) (n 2) - F (n 0) (n 1) (n 2))
      + S.c 2 2 * n 2 * ((n 2 : ℝ) - 1) * (F (n 0) (n 1) (n 2 - 2) - F (n 0) (n 1) (n 2))
      + S.c 0 1 * n 0 * n 1 * (F (n 0 - 1) (n 1 - 1) (n 2) - F (n 0) (n 1) (n 2))
      + S.c 0 2 * n 0 * n 2 * (F (n 0 - 1) (n 1) (n 2 - 1) - F (n 0) (n 1) (n 2))
      + S.c 1 2 * n 1 * n 2 * (F (n 0) (n 1 - 1) (n 2 - 1) - F (n 0) (n 1) (n 2)) := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have l01 : (0 : Fin 3) < 1 := by decide
  have l10 : ¬ (1 : Fin 3) < 0 := by decide
  have l02 : (0 : Fin 3) < 2 := by decide
  have l20 : ¬ (2 : Fin 3) < 0 := by decide
  have l12 : (1 : Fin 3) < 2 := by decide
  have l21 : ¬ (2 : Fin 3) < 1 := by decide
  have h := S.gen_real (fun x => F (x 0) (x 1) (x 2)) n
  simp only [toReal] at h
  rw [h]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_three, Net.rate, jump, toReal,
    Pi.add_apply, lt_irrefl, h01, h10, h02, h20, h12, h21, l01, l10, l02, l20, l12, l21, ite_true,
    ite_false, zero_mul, add_zero, neg_zero, mul_one, mul_zero, zero_sub, sub_zero, zero_add,
    ← sub_eq_add_neg]
  ring

/-- Every natural number `n` has `n (n - 1) = 0` or `n ≥ 2`. -/
theorem nat_cases (n : ℕ) : (n : ℝ) = 0 ∨ (n : ℝ) = 1 ∨ (2 : ℝ) ≤ n := by
  rcases n with _ | _ | n
  · simp
  · simp
  · right; right; push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

end OneSelfAnnihilationLoopTurnsSquareRootRate
