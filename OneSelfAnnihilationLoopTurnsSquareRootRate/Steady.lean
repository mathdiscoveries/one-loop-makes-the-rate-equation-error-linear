/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OneSelfAnnihilationLoopTurnsSquareRootRate.Balance
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Existence of a positive solution of the rate equations

With `x i = exp (y i)`, the rate equations say that `y` is a critical point of
`∑ (exp (y i) - k i * y i) + (1/2) ∑ a i j * exp (y i + y j)`. This function is continuous and tends to
infinity at infinity, so it has a minimum, which is a critical point (`exists_isSteady`).
-/

@[expose] public section

open Finset Filter Topology

namespace OneSelfAnnihilationLoopTurnsSquareRootRate

variable {d : ℕ}

/-- The function whose critical points are the solutions of the rate equations. -/
noncomputable def Net.potential (S : Net d) (y : Fin d → ℝ) : ℝ :=
  ∑ i, (Real.exp (y i) - S.k i * y i) + 1 / 2 * ∑ i, ∑ j, S.a i j * Real.exp (y i + y j)

theorem Net.continuous_potential (S : Net d) : Continuous S.potential := by
  unfold Net.potential; fun_prop

/-- The growth of one term of the potential in both directions. -/
theorem exp_sub_ge {k : ℝ} (hk : 0 < k) (t : ℝ) :
    k * |t| - |2 * k * Real.log (2 * k)| ≤ Real.exp t - k * t := by
  have h1 := Real.add_one_le_exp (t - Real.log (2 * k))
  have h2k : 0 < 2 * k := by positivity
  have h2 : Real.exp t = 2 * k * Real.exp (t - Real.log (2 * k)) := by
    rw [Real.exp_sub, Real.exp_log h2k]; field_simp
  have h3 := mul_le_mul_of_nonneg_left h1 h2k.le
  rw [← h2] at h3
  have h4 := le_abs_self (2 * k * Real.log (2 * k))
  have h5 := abs_nonneg (2 * k * Real.log (2 * k))
  rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · nlinarith
  · linarith [Real.exp_pos t]

theorem Net.tendsto_potential (S : Net d) : Tendsto S.potential (cocompact _) atTop := by
  let m : ℝ := (∑ i, (S.k i)⁻¹ + 1)⁻¹
  have hs : 0 ≤ ∑ i, (S.k i)⁻¹ := sum_nonneg fun i _ => (inv_pos.2 (S.k_pos i)).le
  have hm : 0 < m := by positivity
  have hmk : ∀ i, m ≤ S.k i := fun i => by
    refine inv_le_of_inv_le₀ (S.k_pos i) ?_
    have := single_le_sum (f := fun i => (S.k i)⁻¹) (fun i _ => (inv_pos.2 (S.k_pos i)).le)
      (mem_univ i)
    linarith
  let C : ℝ := ∑ i, |2 * S.k i * Real.log (2 * S.k i)|
  have hle : ∀ y, m * ‖y‖ - C ≤ S.potential y := by
    intro y
    have h1 : ‖y‖ ≤ ∑ i, |y i| := (pi_norm_le_iff_of_nonneg (sum_nonneg fun i _ => abs_nonneg _)).2
      fun i => single_le_sum (f := fun i => |y i|) (fun i _ => abs_nonneg _) (mem_univ i)
    have h2 : ∀ i ∈ univ, m * |y i| - |2 * S.k i * Real.log (2 * S.k i)|
        ≤ Real.exp (y i) - S.k i * y i := fun i _ =>
      (sub_le_sub_right (mul_le_mul_of_nonneg_right (hmk i) (abs_nonneg _)) _).trans
        (exp_sub_ge (S.k_pos i) (y i))
    have h3 := sum_le_sum h2
    rw [sum_sub_distrib, ← mul_sum] at h3
    have h4 : 0 ≤ ∑ i, ∑ j, S.a i j * Real.exp (y i + y j) :=
      sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (S.a_nonneg i j) (Real.exp_pos _).le
    have h5 := mul_le_mul_of_nonneg_left h1 hm.le
    simp only [Net.potential, C]
    linarith
  refine tendsto_atTop_mono hle ?_
  exact tendsto_atTop_add_const_right _ _ (tendsto_norm_cocompact_atTop.const_mul_atTop hm)

/-- Every network has a positive solution of its rate equations. -/
theorem exists_isSteady (S : Net d) : ∃ x : Fin d → ℝ, IsSteady S x := by
  obtain ⟨y, hy⟩ := S.continuous_potential.exists_forall_le S.tendsto_potential
  refine ⟨fun i => Real.exp (y i), fun i => Real.exp_pos _, fun i => ?_⟩
  let δ : Fin d → ℝ := fun j => if j = i then 1 else 0
  let g : ℝ → ℝ := fun t => S.potential fun j => y j + t * δ j
  have hmin : IsLocalMin g 0 := Eventually.of_forall fun t => by
    have h0 : (fun j => y j + 0 * δ j) = y := by funext j; ring
    simp only [g, h0]; exact hy _
  have hder : HasDerivAt g (∑ j, (Real.exp (y j) * δ j - S.k j * δ j)
      + 1 / 2 * ∑ j, ∑ l, S.a j l * (Real.exp (y j + y l) * (δ j + δ l))) 0 := by
    have hlin : ∀ j, HasDerivAt (fun t : ℝ => y j + t * δ j) (δ j) 0 := fun j => by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (δ j)).const_add (y j)
    have h1 : ∀ j, HasDerivAt (fun t : ℝ => Real.exp (y j + t * δ j) - S.k j * (y j + t * δ j))
        (Real.exp (y j) * δ j - S.k j * δ j) 0 := fun j => by
      simpa using (hlin j).exp.fun_sub ((hlin j).const_mul (S.k j))
    have h2 : ∀ j l, HasDerivAt
        (fun t : ℝ => S.a j l * Real.exp ((y j + t * δ j) + (y l + t * δ l)))
        (S.a j l * (Real.exp (y j + y l) * (δ j + δ l))) 0 := fun j l => by
      simpa using ((hlin j).add (hlin l)).exp.const_mul (S.a j l)
    exact (HasDerivAt.fun_sum fun j _ => h1 j).add
      ((HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun l _ => h2 j l).const_mul (1 / 2))
  have h0 := hmin.hasDerivAt_eq_zero hder
  have h1 : ∑ j, (Real.exp (y j) * δ j - S.k j * δ j) = Real.exp (y i) - S.k i := by
    simp [δ, sum_sub_distrib]
  have h2 : ∑ j, ∑ l, S.a j l * (Real.exp (y j + y l) * (δ j + δ l))
      = 2 * ∑ l, S.a i l * Real.exp (y i + y l) := by
    simp only [mul_add, sum_add_distrib]
    have h3 : ∑ j, ∑ l, S.a j l * (Real.exp (y j + y l) * δ j)
        = ∑ l, S.a i l * Real.exp (y i + y l) := by
      rw [sum_eq_single i (fun j _ hj => by simp [δ, hj]) (fun h => absurd (mem_univ i) h)]
      simp [δ]
    have h4 : ∑ j, ∑ l, S.a j l * (Real.exp (y j + y l) * δ l)
        = ∑ l, S.a i l * Real.exp (y i + y l) := by
      rw [sum_comm, ← h3]
      exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => by rw [S.a_symm, add_comm (y l)]
    rw [h3, h4]; ring
  rw [h1, h2] at h0
  have h5 : ∑ l, S.a i l * Real.exp (y i + y l) = Real.exp (y i) * ∑ l, S.a i l * Real.exp (y l) := by
    rw [mul_sum]
    exact sum_congr rfl fun l _ => by rw [Real.exp_add]; ring
  rw [h5] at h0
  simp only [Net.a] at h0
  linarith

end OneSelfAnnihilationLoopTurnsSquareRootRate
