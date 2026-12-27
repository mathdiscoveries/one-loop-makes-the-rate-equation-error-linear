/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OneSelfAnnihilationLoopTurnsSquareRootRate.Steady
public import OneSelfAnnihilationLoopTurnsSquareRootRate.Uniqueness

/-!
# The setting

Every network has exactly one stationary law and exactly one positive solution of its rate equations, and
the worst undercount of a graph with at least one vertex is the least upper bound of a nonempty set that
is bounded above by `K`, for every `K > 0`.
-/

@[expose] public section

open Finset

namespace OneSelfAnnihilationLoopTurnsSquareRootRate

variable {d : ℕ}

theorem IsStationary.meanTotal_le {S : Net d} {p : State d → ℝ} (hp : IsStationary S p) :
    meanTotal p ≤ S.K := by
  linarith [hp.meanTotal_add_le, hp.meanFlux_nonneg]

theorem IsSteady.total_nonneg {S : Net d} {x : Fin d → ℝ} (hx : IsSteady S x) : 0 ≤ odeTotal x :=
  sum_nonneg fun i _ => (hx.pos i).le

theorem model_well_posed_aux (S : Net d) :
    (∃! p : State d → ℝ, IsStationary S p) ∧
    (∃! x : Fin d → ℝ, IsSteady S x) ∧
    ∀ p : State d → ℝ, IsStationary S p →
      (∀ m : ℕ, Summable fun n : State d => (count n : ℝ) ^ m * p n) ∧ meanTotal p ≤ S.K := by
  obtain ⟨p, hp⟩ := exists_isStationary S
  obtain ⟨x, hx⟩ := exists_isSteady S
  exact ⟨⟨p, hp, fun q hq => hq.unique hp⟩, ⟨x, hx, fun y hy => hy.unique hx⟩,
    fun q hq => ⟨fun m => hq.summable_tame (Tame.total.pow m), hq.meanTotal_le⟩⟩

theorem undercounts_le {G : LoopGraph d} {K u : ℝ} (hu : u ∈ undercounts G K) : u ≤ K := by
  obtain ⟨S, p, x, rfl, -, hp, hx, rfl⟩ := hu
  linarith [hp.meanTotal_le, hx.total_nonneg]

theorem bddAbove_undercounts (G : LoopGraph d) (K : ℝ) : BddAbove (undercounts G K) :=
  ⟨K, fun _ hu => undercounts_le hu⟩

theorem worstUndercount_le (G : LoopGraph d) {K : ℝ} (hK : 0 ≤ K) : worstUndercount G K ≤ K :=
  Real.sSup_le (fun _ hu => undercounts_le hu) hK

/-- Lower bounds for the worst undercount come from single networks. -/
theorem le_worstUndercount {G : LoopGraph d} {S : Net d} {p : State d → ℝ} {x : Fin d → ℝ}
    (hS : S.SupportedOn G) (hp : IsStationary S p) (hx : IsSteady S x) :
    meanTotal p - odeTotal x ≤ worstUndercount G S.K :=
  le_csSup (bddAbove_undercounts G S.K) ⟨S, p, x, rfl, hS, hp, hx, rfl⟩

theorem undercounts_nonempty (hd : 1 ≤ d) (G : LoopGraph d) {K : ℝ} (hK : 0 < K) :
    (undercounts G K).Nonempty := by
  classical
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  let S : Net d :=
    { k := fun _ => K / d
      c := fun i j => if G.Adj i j then 1 else 0
      k_pos := fun _ => div_pos hK hd'
      c_nonneg := fun i j => by split_ifs <;> norm_num
      c_symm := fun i j => by simp only [show G.Adj i j ↔ G.Adj j i from ⟨G.symm i j, G.symm j i⟩] }
  obtain ⟨p, hp⟩ := exists_isStationary S
  obtain ⟨x, hx⟩ := exists_isSteady S
  refine ⟨_, S, p, x, ?_, fun i j => ?_, hp, hx, rfl⟩
  · simp only [Net.K, S, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · by_cases h : G.Adj i j <;> simp [S, h]

theorem isLUB_worstUndercount (hd : 1 ≤ d) (G : LoopGraph d) {K : ℝ} (hK : 0 < K) :
    IsLUB (undercounts G K) (worstUndercount G K) :=
  isLUB_csSup (undercounts_nonempty hd G hK) (bddAbove_undercounts G K)

end OneSelfAnnihilationLoopTurnsSquareRootRate
