/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OneSelfAnnihilationLoopTurnsSquareRootRate.Main
public import OneSelfAnnihilationLoopTurnsSquareRootRate.SinglePair
public import OneSelfAnnihilationLoopTurnsSquareRootRate.TestNets

/-!
# Sanity tests

1. Examples of networks, graphs and leaf counts for the hypotheses of the compared theorems, with separate
   examples for the five pattern hypotheses in Theorem 1. The ranges of `K` and `ε` inside the conclusions have
   no examples of their own.
2. For each definition of `Challenge.lean`, a test that holds and a test that fails.

The example networks and graphs are described in `TestNets.lean`.
-/

@[expose] public section

open Finset Filter

namespace OneSelfAnnihilationLoopTurnsSquareRootRate.Sanity

open Tests

/-! ## Objects that satisfy the hypotheses of the compared theorems -/

/-- The star with two leaves and a loop at a leaf. -/
theorem looped_star_connected : LoopGraph.Connected ((star 2).addLoop 1) := by
  have h0 : ∀ j, Relation.ReflTransGen ((star 2).addLoop 1).Adj 0 j := fun j => by
    by_cases hj : j = 0
    · rw [hj]
    · exact .single (Or.inl (Or.inl ⟨rfl, hj⟩))
  intro i j
  by_cases hi : i = 0
  · rw [hi]; exact h0 j
  · exact .head (Or.inl (Or.inr ⟨rfl, hi⟩)) (h0 j)

theorem loop_changes_undercount_order_part_nonvacuous :
    ∃ (d : ℕ) (G : LoopGraph d) (_ : 3 ≤ d) (_ : G.Connected), ∃ v, G.Adj v v :=
  ⟨3, (star 2).addLoop 1, le_rfl, looped_star_connected, 1, Or.inr ⟨rfl, rfl⟩⟩

theorem model_well_posed_nonvacuous : ∃ (d : ℕ) (_ : Net d), True := ⟨2, mixNet, trivial⟩

/-- Every network has a stationary law, so the last part of `model_well_posed` applies to every
network. -/
theorem every_net_has_law {d : ℕ} (S : Net d) : ∃ p : State d → ℝ, IsStationary S p :=
  exists_isStationary S

theorem worstUndercount_well_defined_nonvacuous :
    ∃ (d : ℕ) (_ : 1 ≤ d) (_ : LoopGraph d) (K : ℝ) (_ : 0 < K), True :=
  ⟨3, by norm_num, star 2, 1, one_pos, trivial⟩

theorem linear_undercount_nonvacuous : ∃ (d : ℕ) (_ : LoopGraph d), True := ⟨3, patternF1, trivial⟩

/-- A graph contains itself. So each hypothesis of Theorem 1 holds for some graph. -/
theorem contains_self {d : ℕ} (G : LoopGraph d) : LoopGraph.ContainsCopy G G :=
  ⟨id, Function.injective_id, fun _ _ h => h⟩

theorem linear_undercount_parts_nonvacuous :
    LoopGraph.ContainsCopy patternF1 patternF1 ∧ LoopGraph.ContainsCopy patternF2 patternF2 ∧
    LoopGraph.ContainsCopy patternF3 patternF3 ∧ LoopGraph.ContainsCopy patternF4 patternF4 ∧
    LoopGraph.ContainsCopy patternF5 patternF5 :=
  ⟨contains_self _, contains_self _, contains_self _, contains_self _, contains_self _⟩

theorem star_loop_contrast_nonvacuous : ∃ (m : ℕ) (_ : 2 ≤ m), True := ⟨2, le_rfl, trivial⟩

theorem star_undercount_nonvacuous : ∃ (m : ℕ) (_ : 1 ≤ m), True := ⟨1, le_rfl, trivial⟩

theorem star_one_connected : LoopGraph.Connected (star 1) := by
  intro i j
  by_cases h : i = j
  · rw [h]
  · exact .single (by simp only [star]; omega)

/-- A witness for Theorem 3 with an edge, as the written theorem asks: two species that remove each other
form a connected graph with an edge, and its worst undercount is at most `√K`. -/
theorem sublinear_undercount_graphs_edge_nonvacuous :
    ∃ (d : ℕ) (G : LoopGraph d), G.Connected ∧ (∃ i j, G.Adj i j) ∧
      ¬ ∃ c : ℝ, 0 < c ∧ ∀ᶠ K : ℝ in Filter.atTop, c ≤ worstUndercount G K / K :=
  ⟨2, star 1, star_one_connected, ⟨0, 1, Or.inl ⟨rfl, by decide⟩⟩, star_one_not_linear⟩

/-- The same graph satisfies the hypotheses of `sublinear_undercount_graphs`, which do not mention an
edge. -/
theorem sublinear_undercount_graphs_nonvacuous :
    ∃ (d : ℕ) (G : LoopGraph d) (_ : G.Connected)
      (_ : ¬ ∃ c : ℝ, 0 < c ∧ ∀ᶠ K : ℝ in Filter.atTop, c ≤ worstUndercount G K / K), True :=
  ⟨2, star 1, star_one_connected, star_one_not_linear, trivial⟩

theorem looped_graph_undercount_nonvacuous :
    ∃ (d : ℕ) (_ : 3 ≤ d) (G : LoopGraph d) (_ : G.Connected) (_ : ∃ v, G.Adj v v), True :=
  ⟨3, le_rfl, (star 2).addLoop 1, looped_star_connected, ⟨1, Or.inr ⟨rfl, rfl⟩⟩, trivial⟩

/-! ## Tests of the definitions: networks and states -/

theorem state_test : (![1, 2] : State 2) 0 = 1 := rfl

theorem state_test_neg : (![1, 2] : State 2) ≠ ![2, 1] := by decide

/-- Networks without pair removal are allowed, and they are not active. -/
theorem net_test : ∃ S : Net 1, ∀ i j, S.c i j = 0 := ⟨freeNet 1 one_pos, fun _ _ => rfl⟩

/-- Every synthesis rate is positive. -/
theorem net_test_neg : ¬ ∃ S : Net 1, S.k 0 = 0 := fun ⟨S, h⟩ => (S.k_pos 0).ne' h

theorem K_test : Net.K mixNet = 14 := by simp [Net.K, mixNet]; norm_num

theorem K_test_neg : Net.K mixNet ≠ 9 := by rw [K_test]; norm_num

theorem e_test : (e 1 : State 2) = ![0, 1] := by decide

theorem e_test_neg : (e 1 : State 2) ≠ ![1, 0] := by decide

theorem count_test : count (![2, 3] : State 2) = 5 := by decide

theorem count_test_neg : count (![2, 3] : State 2) ≠ 6 := by decide

/-! ## Tests of the definitions: the chain -/

/-- With `n = (2, 3)`, the rates are `1·2·1` and `3·3·2` for the two species alone and `2·2·3` for the
pair, which is counted once. -/
theorem pairRate_test : Net.pairRate mixNet ![2, 3] = 32 := by
  simp [Net.pairRate, mixNet, Fin.sum_univ_two]; norm_num

theorem pairRate_test_neg : Net.pairRate mixNet ![2, 3] ≠ 44 := by rw [pairRate_test]; norm_num

theorem exitRate_test : Net.exitRate mixNet ![2, 3] = 51 := by
  rw [Net.exitRate, pairRate_test]; simp [mixNet, Fin.sum_univ_two]; norm_num

theorem exitRate_test_neg : Net.exitRate mixNet ![2, 3] ≠ 32 := by rw [exitRate_test]; norm_num

/-- The flow into `(1, 0)` for the weights `1 + n₁ + 10 n₂`: `5·1` from `(0, 0)`, `2·3` from `(2, 0)`,
`1·12` from `(1, 1)`, `6·4` from `(3, 0)`, `6·22` from `(1, 2)` and `4·13` from `(2, 1)`. -/
theorem inflow_test :
    Net.inflow mixNet (fun n => 1 + (n 0 : ℝ) + 10 * (n 1 : ℝ)) ![1, 0] = 231 := by
  have h0 : (e 0 : State 2) = ![1, 0] := by decide
  simp [Net.inflow, mixNet, Fin.sum_univ_two, h0, e_test]; norm_num

theorem inflow_test_neg :
    Net.inflow mixNet (fun n => 1 + (n 0 : ℝ) + 10 * (n 1 : ℝ)) ![1, 0] ≠ 179 := by
  rw [inflow_test]; norm_num

/-- Without pair removal the Poisson law is stationary. -/
theorem isStationary_test : IsStationary (freeNet 1 one_pos) (poisson 1) :=
  poisson_isStationary 1 one_pos

/-- The law of the empty cell is not stationary. -/
theorem isStationary_test_neg :
    ¬ IsStationary (freeNet 1 one_pos) fun n => if n 0 = 0 then 1 else 0 := by
  intro h
  have := h.balance 0
  simp only [Net.exitRate, Net.inflow, Net.pairRate, freeNet, Fin.sum_univ_one] at this
  simp [e_self] at this

/-- The mean total copy number of the law concentrated at `(2, 3)`. -/
theorem meanTotal_test : meanTotal (fun n : State 2 => if n = ![2, 3] then 1 else 0) = 5 := by
  rw [meanTotal, tsum_eq_single ![2, 3] fun n hn => by simp [hn]]
  simp [count, Fin.sum_univ_two]

/-- Both species count: the value is not the copy number of one of them. -/
theorem meanTotal_test_neg : meanTotal (fun n : State 2 => if n = ![2, 3] then 1 else 0) ≠ 3 := by
  rw [meanTotal_test]; norm_num

/-! ## Tests of the definitions: the rate equation -/

/-- `3 = 1·(1 + 2)` and `4 = 2·(1 + 1)`. -/
theorem isSteady_test : IsSteady pairNet ![1, 2] := pairNet_isSteady

/-- The value `x = (1, 1)` gives `1·(1 + 1) = 2`, not `3`. -/
theorem isSteady_test_neg : ¬ IsSteady pairNet fun _ => 1 := by
  intro h
  have := h.eq 0
  simp [pairNet, Fin.sum_univ_two] at this
  norm_num at this

/-- `5 = 1·(1 + 2·1 + 2)` and `9 = 1·(1 + 2 + 2·3)`: the coefficient of `x i` in its own equation is
`2 * c i i`. -/
theorem isSteady_test_loop : IsSteady mixNet fun _ => 1 := mixNet_isSteady

theorem odeTotal_test : odeTotal (![1, 2] : Fin 2 → ℝ) = 3 := by
  simp [odeTotal, Fin.sum_univ_two]; norm_num

theorem odeTotal_test_neg : odeTotal (![1, 2] : Fin 2 → ℝ) ≠ 2 := by rw [odeTotal_test]; norm_num

/-! ## Tests of the definitions: graphs -/

theorem loopGraph_test : ∃ G : LoopGraph 1, G.Adj 0 0 := ⟨(noEdges 1).addLoop 0, Or.inr ⟨rfl, rfl⟩⟩

/-- Edges have no direction. -/
theorem loopGraph_test_neg : ¬ ∃ G : LoopGraph 2, G.Adj 0 1 ∧ ¬ G.Adj 1 0 :=
  fun ⟨G, h, h'⟩ => h' (G.symm _ _ h)

theorem ofEdges_test : (LoopGraph.ofEdges [((0 : Fin 3), (1 : Fin 3))]).Adj 1 0 := by
  simp [LoopGraph.ofEdges]

theorem ofEdges_test_neg : ¬ (LoopGraph.ofEdges [((0 : Fin 3), (1 : Fin 3))]).Adj 1 2 := by
  simp [LoopGraph.ofEdges]

theorem star_test : (star 2).Adj 0 1 ∧ (star 2).Adj 2 0 := by simp [star]

theorem star_test_neg : ¬ (star 2).Adj 1 2 := by simp [star]

theorem star_test_neg_loop (m : ℕ) (v : Fin (m + 1)) : ¬ (star m).Adj v v := by
  simp only [star]; tauto

theorem addLoop_test : (LoopGraph.addLoop (star 2) 1).Adj 1 1 := Or.inr ⟨rfl, rfl⟩

theorem addLoop_test_neg : ¬ (LoopGraph.addLoop (star 2) 1).Adj 2 2 := by
  simp [LoopGraph.addLoop, star]

/-- The path `2 - 0 - 1` with the loop at `1` is `F1`. -/
theorem containsCopy_test : LoopGraph.ContainsCopy ((star 2).addLoop 1) patternF1 := by
  refine ⟨![2, 0, 1], by decide, fun i j h => ?_⟩
  fin_cases i <;> fin_cases j <;> simp [patternF1, LoopGraph.ofEdges, LoopGraph.addLoop, star] at h ⊢

/-- The path `1 - 0 - 2` with the loop at `0` is `F5`. -/
theorem containsCopy_test_centre : LoopGraph.ContainsCopy ((star 2).addLoop 0) patternF5 := by
  refine ⟨![1, 0, 2], by decide, fun i j h => ?_⟩
  fin_cases i <;> fin_cases j <;> simp [patternF5, LoopGraph.ofEdges, LoopGraph.addLoop, star] at h ⊢

theorem containsCopy_test_neg : ¬ LoopGraph.ContainsCopy (star 2) patternF5 := fun ⟨f, _, h⟩ =>
  star_test_neg_loop 2 (f 1) (h 1 1 (by simp [patternF5, LoopGraph.ofEdges]))

/-- The map has to be injective: two vertices are not enough for a path on six vertices. -/
theorem containsCopy_test_neg_card : ¬ LoopGraph.ContainsCopy (star 1) patternF2 := fun ⟨_, hf, _⟩ => by
  simpa using Fintype.card_le_of_injective _ hf

theorem connected_test : LoopGraph.Connected ((star 2).addLoop 1) := looped_star_connected

theorem connected_test_neg : ¬ LoopGraph.Connected (noEdges 2) := fun h => by
  rcases (h 0 1).cases_head with h | ⟨_, h, _⟩
  · exact absurd h (by decide)
  · exact noEdges_not_adj _ _ h

theorem isLoopless_test : LoopGraph.IsLoopless (star 2) := star_test_neg_loop 2

theorem isLoopless_test_neg : ¬ LoopGraph.IsLoopless patternF1 := fun h =>
  h 2 (by simp [patternF1, LoopGraph.ofEdges])

theorem isBipartite_test : LoopGraph.IsBipartite (star 2) :=
  ⟨![true, false, false], fun i j h => by fin_cases i <;> fin_cases j <;> simp [star] at h ⊢⟩

theorem isBipartite_test_neg : ¬ LoopGraph.IsBipartite triangle := by
  rintro ⟨side, h⟩
  have h1 := h 0 1 (by simp [triangle, LoopGraph.ofEdges])
  have h2 := h 1 2 (by simp [triangle, LoopGraph.ofEdges])
  have h3 := h 2 0 (by simp [triangle, LoopGraph.ofEdges])
  revert h1 h2 h3
  cases side 0 <;> cases side 1 <;> cases side 2 <;> simp

theorem isTriangle_test : LoopGraph.IsTriangle triangle :=
  ⟨rfl, fun i j => by fin_cases i <;> fin_cases j <;> simp [triangle, LoopGraph.ofEdges]⟩

theorem isTriangle_test_neg : ¬ LoopGraph.IsTriangle patternF1 := fun h =>
  (h.2 2 2).1 (by simp [patternF1, LoopGraph.ofEdges]) rfl

theorem patternF1_test : patternF1.Adj 0 1 ∧ patternF1.Adj 1 2 ∧ patternF1.Adj 2 2 := by
  simp [patternF1, LoopGraph.ofEdges]

theorem patternF1_test_neg : ¬ patternF1.Adj 1 1 := by simp [patternF1, LoopGraph.ofEdges]

theorem patternF2_test : ∀ i : Fin 5, patternF2.Adj i.castSucc i.succ := fun i => by
  fin_cases i <;> simp [patternF2, LoopGraph.ofEdges]

theorem patternF2_test_neg : ¬ patternF2.Adj 5 0 := by simp [patternF2, LoopGraph.ofEdges]

theorem patternF3_test : ∀ i : Fin 5, patternF3.Adj i (i + 1) := fun i => by
  fin_cases i <;> simp [patternF3, LoopGraph.ofEdges]

theorem patternF3_test_neg : ¬ patternF3.Adj 0 2 := by simp [patternF3, LoopGraph.ofEdges]

theorem patternF4_test : patternF4.Adj 0 1 ∧ patternF4.Adj 1 2 ∧ patternF4.Adj 2 0 ∧ patternF4.Adj 2 3 := by
  simp [patternF4, LoopGraph.ofEdges]

theorem patternF4_test_neg : ¬ patternF4.Adj 0 3 := by simp [patternF4, LoopGraph.ofEdges]

theorem patternF5_test : patternF5.Adj 0 1 ∧ patternF5.Adj 1 2 ∧ patternF5.Adj 1 1 := by
  simp [patternF5, LoopGraph.ofEdges]

theorem patternF5_test_neg : ¬ patternF5.Adj 2 2 := by simp [patternF5, LoopGraph.ofEdges]

/-! ## Tests of the definitions: the worst undercount -/

theorem supportedOn_test : Net.SupportedOn pairNet (star 1) := fun i j => by
  fin_cases i <;> fin_cases j <;> simp [pairNet, star]

/-- Every edge of the graph needs a positive rate, loops included. -/
theorem supportedOn_test_neg : ¬ Net.SupportedOn pairNet ((star 1).addLoop 0) := fun h => by
  have := (h 0 0).2 (Or.inr ⟨rfl, rfl⟩)
  simp [pairNet] at this

theorem undercounts_test : (0 : ℝ) ∈ undercounts (noEdges 1) 1 :=
  have ⟨_, hu⟩ := undercounts_nonempty le_rfl (noEdges 1) one_pos
  undercounts_noEdges hu ▸ hu

theorem undercounts_test_neg : ¬ (2 : ℝ) ∈ undercounts (star 2) 1 := fun h => by
  have := undercounts_le h
  norm_num at this

theorem worstUndercount_test : worstUndercount (noEdges 1) 1 = 0 := worstUndercount_noEdges le_rfl one_pos

theorem worstUndercount_test_neg : worstUndercount (noEdges 1) 1 ≠ 1 := by
  rw [worstUndercount_test]; norm_num

theorem undercountSlope_test : undercountSlope (noEdges 1) = 0 := undercountSlope_noEdges le_rfl

theorem undercountSlope_test_neg : undercountSlope (noEdges 1) ≠ 1 := by
  rw [undercountSlope_test]; norm_num

end OneSelfAnnihilationLoopTurnsSquareRootRate.Sanity
