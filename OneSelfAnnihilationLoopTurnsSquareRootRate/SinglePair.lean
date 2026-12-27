/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OneSelfAnnihilationLoopTurnsSquareRootRate.Explicit
public import OneSelfAnnihilationLoopTurnsSquareRootRate.Setting
public import Mathlib.Analysis.Real.Sqrt

/-!
# One reacting pair

For two species whose only reaction is the removal of one molecule of each, the mean total exceeds the total
of the rate equation by at most `√K`. The proof uses the variance of the difference of the copy numbers,
which pair removal does not change. It gives `worstUndercount (star 1) K ≤ √K` for every `K`, and with it
an example of a connected graph with an edge whose worst undercount is sublinear. The sharp constant for
stars is not needed for this.
-/

@[expose] public section

open Finset Filter

namespace OneSelfAnnihilationLoopTurnsSquareRootRate

section Laws

variable {S : Net 2} (h0 : S.c 0 0 = 0) (h1 : S.c 1 1 = 0) {p : State 2 → ℝ} (hp : IsStationary S p)
  {x : Fin 2 → ℝ} (hx : IsSteady S x)

include h0 h1 hx in
theorem IsSteady.pair_eq (i : Fin 2) : S.k i = x i + S.c 0 1 * (x 0 * x 1) := by
  have h := hx.eq i
  have h2 := S.c_symm 1 0
  rw [h, Fin.sum_univ_two]
  fin_cases i <;> simp [h0, h1, h2] <;> ring

include h0 h1 hp in
theorem IsStationary.pair_balance (i : Fin 2) :
    S.k i = Ex p (fun n => (n i : ℝ)) + S.c 0 1 * Ex p (pr 0 1) := by
  have h := hp.balance_coord i
  have h2 := S.c_symm 1 0
  have h3 : (pr 1 0 : State 2 → ℝ) = pr 0 1 := pr_symm 1 0
  rw [h, Fin.sum_univ_two]
  fin_cases i <;> simp [Net.a, h0, h1, h2, h3]

include h0 h1 hp in
/-- The second moment of the difference, from the balance of its square. -/
theorem IsStationary.pair_sq :
    Ex p (fun n => ((n 0 : ℝ) - n 1) ^ 2) = (S.k 0 - S.k 1) ^ 2 + (S.K + meanTotal p) / 2 := by
  have h := hp.Ex_gen (f := fun n => ((n 0 : ℝ) - n 1) ^ 2) (by aesop)
  have h2 : ∀ n, S.gen (fun n => ((n 0 : ℝ) - n 1) ^ 2) n
      = 2 * (S.k 0 - S.k 1) * ((n 0 : ℝ) - n 1) + S.K + (n 0 + n 1) - 2 * ((n 0 : ℝ) - n 1) ^ 2 := by
    intro n
    rw [S.gen_two_real (fun a b => (a - b) ^ 2), h0, h1, Net.K, Fin.sum_univ_two]
    ring
  rw [show S.gen (fun n => ((n 0 : ℝ) - n 1) ^ 2) = _ from funext h2, hp.Ex_sub (by aesop) (by aesop),
    hp.Ex_add (by aesop) (by aesop), hp.Ex_add (by aesop) (by aesop), Ex_const_mul, Ex_const_mul,
    hp.Ex_const, hp.Ex_sub (by aesop) (by aesop), hp.Ex_add (by aesop) (by aesop)] at h
  have h3 := hp.pair_balance h0 h1 0
  have h4 := hp.pair_balance h0 h1 1
  rw [hp.meanTotal_eq, Fin.sum_univ_two]
  have h5 : Ex p (fun n => (n 0 : ℝ)) - Ex p (fun n => (n 1 : ℝ)) = S.k 0 - S.k 1 := by linarith
  rw [h5] at h
  linarith

include h0 h1 hp hx in
theorem pair_undercount_le : meanTotal p - odeTotal x ≤ √S.K := by
  rcases le_or_gt (meanTotal p) (odeTotal x) with hle | hlt
  · linarith [Real.sqrt_nonneg S.K]
  have a0 := hp.pair_balance h0 h1 0
  have a1 := hp.pair_balance h0 h1 1
  have b0 := hx.pair_eq h0 h1 0
  have b1 := hx.pair_eq h0 h1 1
  have hpr : Ex p (pr 0 1) ≤ x 0 * x 1 := by
    have h := hlt
    rw [hp.meanTotal_eq, odeTotal, Fin.sum_univ_two, Fin.sum_univ_two] at h
    by_contra hcon
    have := mul_le_mul_of_nonneg_left (not_le.1 hcon).le (S.c_nonneg 0 1)
    linarith
  have h2 := hp.pair_sq h0 h1
  have h3 := hp.Ex_sq_le Tame.total
  have h4 : Ex p (fun n => (count n : ℝ) ^ 2)
      = 4 * Ex p (pr 0 1) + Ex p fun n => ((n 0 : ℝ) - n 1) ^ 2 := by
    rw [← Ex_const_mul, ← hp.Ex_add ((Tame.const _).mul (pr_tame 0 1)) (by aesop)]
    refine congrArg (Ex p) (funext fun n => ?_)
    rw [show pr 0 1 n = (n 0 : ℝ) * n 1 by simp [pr], count, Fin.sum_univ_two]; push_cast; ring
  have h5 : Ex p (fun n => (count n : ℝ)) = meanTotal p := rfl
  have h6 := hp.meanTotal_le
  have h7 : S.k 0 - S.k 1 = x 0 - x 1 := by linarith
  have h8 := hx.total_nonneg
  rw [h4, h2, h5, h7] at h3
  refine Real.le_sqrt_of_sq_le ?_
  have h9 : odeTotal x = x 0 + x 1 := by rw [odeTotal, Fin.sum_univ_two]
  rw [h9] at h8 hlt ⊢
  nlinarith

end Laws

theorem worstUndercount_star_one_le (K : ℝ) : worstUndercount (star 1) K ≤ √K := by
  refine Real.sSup_le ?_ (Real.sqrt_nonneg K)
  rintro u ⟨S, p, x, rfl, hS, hp, hx, rfl⟩
  have hloop : ∀ v : Fin 2, S.c v v = 0 := fun v =>
    le_antisymm (not_lt.1 fun h => by
      have := (hS v v).1 h
      simp only [star] at this
      tauto) (S.c_nonneg v v)
  exact pair_undercount_le (hloop 0) (hloop 1) hp hx

/-- The worst undercount of one reacting pair is not eventually at least a positive multiple of `K`. -/
theorem star_one_not_linear :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ᶠ K : ℝ in atTop, c ≤ worstUndercount (star 1) K / K := by
  rintro ⟨c, hc, h⟩
  obtain ⟨K, h1, h2, h3⟩ :=
    (h.and ((eventually_gt_atTop 0).and (eventually_gt_atTop (1 / c ^ 2)))).exists
  rw [le_div_iff₀ h2] at h1
  have h4 : (c * K) ^ 2 ≤ K := by
    rw [← Real.sq_sqrt h2.le]
    exact pow_le_pow_left₀ (by rw [Real.sq_sqrt h2.le]; positivity)
      (by rw [Real.sq_sqrt h2.le]; exact h1.trans (worstUndercount_star_one_le K)) 2
  rw [div_lt_iff₀ (by positivity)] at h3
  nlinarith

end OneSelfAnnihilationLoopTurnsSquareRootRate
