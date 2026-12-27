/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# Stationary laws of finite chains

A continuous-time chain on a nonempty finite set with nonnegative rates `q i j` has a stationary law. The
rate matrix kills the constant vector, so it also has a nonzero left null vector, and the absolute value of
that vector is again a left null vector.
-/

@[expose] public section

open Finset

namespace OneSelfAnnihilationLoopTurnsSquareRootRate

/-- Existence of stationary laws for finite chains, stated with test functions. It is applied to the
chain on the states with at most `M` molecules. -/
theorem exists_finite_stationary {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (q : ι → ι → ℝ)
    (hq : ∀ i j, 0 ≤ q i j) :
    ∃ p : ι → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      ∀ f : ι → ℝ, ∑ i, p i * ∑ j, q i j * (f j - f i) = 0 := by
  let r : ι → ℝ := fun i => ∑ j, q i j
  let A : Matrix ι ι ℝ := Matrix.of fun i j => q i j - if i = j then r i else 0
  have hdet : A.det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun _ => 1, ?_, ?_⟩
    · obtain ⟨i⟩ := ‹Nonempty ι›
      exact fun h => one_ne_zero (congrFun h i)
    · funext i
      simp [A, r, Matrix.mulVec, dotProduct, sum_sub_distrib]
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
  have hbal : ∀ j, ∑ i, v i * q i j = v j * r j := by
    intro j
    have := congrFun hv j
    simp only [A, Matrix.vecMul, dotProduct, Matrix.of_apply, mul_sub, sum_sub_distrib, mul_ite,
      mul_zero, sum_ite_eq', mem_univ, ite_true, Pi.zero_apply] at this
    linarith
  have hr : ∀ j, 0 ≤ r j := fun j => sum_nonneg fun i _ => hq j i
  have hle : ∀ j ∈ univ, |v j| * r j ≤ ∑ i, |v i| * q i j := by
    intro j _
    calc |v j| * r j = |∑ i, v i * q i j| := by rw [hbal, abs_mul, abs_of_nonneg (hr j)]
      _ ≤ ∑ i, |v i * q i j| := abs_sum_le_sum_abs _ _
      _ = ∑ i, |v i| * q i j := sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg (hq i j)]
  have hsum : ∑ j, |v j| * r j = ∑ j, ∑ i, |v i| * q i j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by rw [← mul_sum]
  have heq : ∀ j, |v j| * r j = ∑ i, |v i| * q i j := fun j =>
    (sum_eq_sum_iff_of_le hle).1 hsum j (mem_univ j)
  have hpos : 0 < ∑ i, |v i| := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv0
    exact sum_pos' (fun i _ => abs_nonneg _) ⟨i, mem_univ i, abs_pos.2 hi⟩
  refine ⟨fun i => |v i| / ∑ i, |v i|, fun i => div_nonneg (abs_nonneg _) hpos.le, ?_, fun f => ?_⟩
  · rw [← Finset.sum_div, div_self hpos.ne']
  · have h : ∑ i, |v i| * ∑ j, q i j * (f j - f i) = 0 := by
      have h1 : ∀ i, |v i| * ∑ j, q i j * (f j - f i)
          = (∑ j, |v i| * q i j * f j) - |v i| * r i * f i := by
        intro i
        simp only [r, mul_sub, sum_sub_distrib, mul_sum, sum_mul]
        congr 1 <;> exact sum_congr rfl fun j _ => by ring
      simp_rw [h1, sum_sub_distrib]
      rw [sum_comm, sub_eq_zero]
      exact sum_congr rfl fun j _ => by rw [heq j, sum_mul]
    calc ∑ i, |v i| / (∑ i, |v i|) * ∑ j, q i j * (f j - f i)
        = (∑ i, |v i| * ∑ j, q i j * (f j - f i)) / ∑ i, |v i| := by
          rw [Finset.sum_div]
          exact sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [h, zero_div]

end OneSelfAnnihilationLoopTurnsSquareRootRate
