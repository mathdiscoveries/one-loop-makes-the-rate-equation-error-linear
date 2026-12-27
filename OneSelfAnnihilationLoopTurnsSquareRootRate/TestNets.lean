/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OneSelfAnnihilationLoopTurnsSquareRootRate.Setting
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

/-!
# Example networks and graphs for the tests

Three networks with explicit solutions of the rate equations, the graphs without edges, and the triangle. The stationary law of a network without pair removal and with one species is the Poisson law. The
worst undercount of a graph without edges is `0`. All of this is used only in `Sanity.lean`.
-/

@[expose] public section

open Finset Filter Topology

namespace OneSelfAnnihilationLoopTurnsSquareRootRate.Tests

/-- One species, made at rate `K`, without pair removal. -/
def freeNet (K : ℝ) (hK : 0 < K) : Net 1 where
  k := fun _ => K
  c := fun _ _ => 0
  k_pos := fun _ => hK
  c_nonneg := fun _ _ => le_rfl
  c_symm := fun _ _ => rfl

/-- Two species that remove only each other: `k = (3, 4)` and `c₁₂ = 1`. -/
def pairNet : Net 2 where
  k := ![3, 4]
  c := ![![0, 1], ![1, 0]]
  k_pos := fun i => by fin_cases i <;> simp
  c_nonneg := fun i j => by fin_cases i <;> fin_cases j <;> simp
  c_symm := fun i j => by fin_cases i <;> fin_cases j <;> rfl

/-- Two species with all three kinds of pair removal: `k = (5, 9)`, `c₁₁ = 1`, `c₁₂ = 2`, `c₂₂ = 3`. -/
def mixNet : Net 2 where
  k := ![5, 9]
  c := ![![1, 2], ![2, 3]]
  k_pos := fun i => by fin_cases i <;> simp
  c_nonneg := fun i j => by fin_cases i <;> fin_cases j <;> simp
  c_symm := fun i j => by fin_cases i <;> fin_cases j <;> rfl

/-- The Poisson law with mean `K` for one species. -/
noncomputable def poisson (K : ℝ) (n : State 1) : ℝ :=
  Real.exp (-K) * (K ^ n 0 / (n 0).factorial)

theorem hasSum_state_one {f : ℕ → ℝ} {a : ℝ} (h : HasSum f a) : HasSum (fun n : State 1 => f (n 0)) a :=
  (Equiv.funUnique (Fin 1) ℕ).hasSum_iff.2 h

theorem hasSum_exp_series (K : ℝ) : HasSum (fun n : ℕ => K ^ n / n.factorial) (Real.exp K) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp K

theorem poisson_isStationary (K : ℝ) (hK : 0 < K) : IsStationary (freeNet K hK) (poisson K) where
  nonneg := fun n => by unfold poisson; positivity
  sum_one := by
    have h := (hasSum_exp_series K).mul_left (Real.exp (-K))
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    exact hasSum_state_one h
  balance := fun n => by
    have h1 : (n + e 0 : State 1) 0 = n 0 + 1 := by simp [e]
    have h2 : (n - e 0 : State 1) 0 = n 0 - 1 := by simp [e]
    simp only [Net.exitRate, Net.inflow, Net.pairRate, freeNet, Fin.sum_univ_one, poisson, h1, h2]
    rcases Nat.eq_zero_or_pos (n 0) with h | h
    · simp [h]; ring
    · obtain ⟨m, hm⟩ : ∃ m, n 0 = m + 1 := ⟨n 0 - 1, by omega⟩
      have hf : ((m + 1).factorial : ℝ) = (m + 1) * m.factorial := by
        push_cast [Nat.factorial_succ]; ring
      have hf' : ((m + 1 + 1).factorial : ℝ) = (m + 2) * ((m + 1) * m.factorial) := by
        rw [Nat.factorial_succ (m + 1)]; push_cast [Nat.factorial_succ]; ring
      have hm0 : (m.factorial : ℝ) ≠ 0 := by positivity
      simp only [hm, Nat.add_sub_cancel, hf, hf', lt_irrefl, ite_false]
      simp
      field_simp
      ring

theorem freeNet_K (K : ℝ) (hK : 0 < K) : (freeNet K hK).K = K := by simp [Net.K, freeNet]

theorem freeNet_isSteady (K : ℝ) (hK : 0 < K) : IsSteady (freeNet K hK) fun _ => K where
  pos := fun _ => hK
  eq := fun _ => by simp [freeNet]

theorem pairNet_isSteady : IsSteady pairNet ![1, 2] where
  pos := fun i => by fin_cases i <;> simp
  eq := fun i => by fin_cases i <;> simp [pairNet, Fin.sum_univ_two] <;> norm_num

theorem mixNet_isSteady : IsSteady mixNet fun _ => 1 where
  pos := fun _ => one_pos
  eq := fun i => by fin_cases i <;> simp [mixNet, Fin.sum_univ_two] <;> norm_num

/-- The graph with `d` vertices and no edges. -/
def noEdges (d : ℕ) : LoopGraph d := LoopGraph.ofEdges []

/-- The triangle without loops. -/
def triangle : LoopGraph 3 := LoopGraph.ofEdges [(0, 1), (1, 2), (2, 0)]

theorem noEdges_not_adj {d : ℕ} (i j : Fin d) : ¬ (noEdges d).Adj i j := by
  simp [noEdges, LoopGraph.ofEdges]

/-- Without edges both means equal `K`, by molecule balance. -/
theorem undercounts_noEdges {d : ℕ} {K u : ℝ} (hu : u ∈ undercounts (noEdges d) K) : u = 0 := by
  obtain ⟨S, p, x, -, hS, hp, hx, rfl⟩ := hu
  have hc : ∀ i j, S.c i j = 0 := fun i j =>
    le_antisymm (not_lt.1 fun h => noEdges_not_adj i j ((hS i j).1 h)) (S.c_nonneg i j)
  have h1 : meanFlux S p = 0 := by simp [meanFlux, Net.pairRate, hc]
  have h2 : odeFlux S x = 0 := by simp [odeFlux, hc]
  rw [hp.meanTotal_eq_sub, hx.odeTotal_eq_sub, h1, h2, sub_self]

theorem worstUndercount_noEdges {d : ℕ} (hd : 1 ≤ d) {K : ℝ} (hK : 0 < K) :
    worstUndercount (noEdges d) K = 0 := by
  obtain ⟨u, hu⟩ := undercounts_nonempty hd (noEdges d) hK
  have h : undercounts (noEdges d) K = {0} :=
    Set.eq_singleton_iff_unique_mem.2 ⟨undercounts_noEdges hu ▸ hu, fun _ h => undercounts_noEdges h⟩
  rw [worstUndercount, h, csSup_singleton]

theorem undercountSlope_noEdges {d : ℕ} (hd : 1 ≤ d) : undercountSlope (noEdges d) = 0 := by
  have h : (fun K : ℝ => ((worstUndercount (noEdges d) K / K : ℝ) : EReal)) =ᶠ[atTop] fun _ => 0 := by
    filter_upwards [eventually_gt_atTop 0] with K hK
    rw [worstUndercount_noEdges hd hK, zero_div, EReal.coe_zero]
  rw [undercountSlope, liminf_congr h, liminf_const]

end OneSelfAnnihilationLoopTurnsSquareRootRate.Tests
