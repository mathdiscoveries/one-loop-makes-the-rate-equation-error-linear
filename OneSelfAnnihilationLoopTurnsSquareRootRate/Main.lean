/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OneSelfAnnihilationLoopTurnsSquareRootRate.Graphs
public import OneSelfAnnihilationLoopTurnsSquareRootRate.StarLoopForest

/-!
# The main theorems

The eight compared theorems, with the statements of `Challenge.lean`. Their proofs combine the modules of
this library: `Setting` for the model, `Slope` for graphs that contain one of the five patterns, `Graphs` for
the patterns in connected graphs, and `StarLoopForest` for stars without loops.
-/

@[expose] public section

namespace OneSelfAnnihilationLoopTurnsSquareRootRate

/-! ## The main theorem -/

/-- **One loop changes the order of the worst undercount.** `Under_G(K)` is the supremum of `E[T] - T_ode`
over all positive synthesis rates with sum `K` and all rates of pair removal supported exactly on `G`.

1. For every star with `m ≥ 2` leaves, without loops, and every `K ≥ 30000`, `Under_G(K)` differs from
   `√(K / π)` by at most `202`.
2. If one loop is added to such a star, at any vertex, then for every `ε > 0` and all large `K`,
   `Under_G(K) ≥ (1 / 6728 - ε) K`.
3. For every connected graph with at least three vertices and at least one loop, for every `ε > 0` and all
   large `K`, `Under_G(K) ≥ (1 / 6728 - ε) K`; and `Under_G(K) ≤ K` for every `K > 0`. -/
theorem loop_changes_undercount_order :
    (∀ m : ℕ, 2 ≤ m → ∀ K : ℝ, 30000 ≤ K → |worstUndercount (star m) K - √(K / Real.pi)| ≤ 202) ∧
    (∀ m : ℕ, 2 ≤ m → ∀ v : Fin (m + 1), ∀ ε : ℝ, 0 < ε →
      ∀ᶠ K : ℝ in Filter.atTop, (1 / 6728 - ε) * K ≤ worstUndercount ((star m).addLoop v) K) ∧
    (∀ (d : ℕ) (G : LoopGraph d), 3 ≤ d → G.Connected → (∃ v, G.Adj v v) →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ K : ℝ in Filter.atTop, (1 / 6728 - ε) * K ≤ worstUndercount G K) ∧
      ∀ K : ℝ, 0 < K → worstUndercount G K ≤ K) := by
  exact ⟨fun m hm K hK => abs_star_sub_le (by omega) (by linarith), fun m hm v => grows_star_loop hm v,
    fun d G hd hG ⟨v, hv⟩ => ⟨grows_of_loop hd hG hv, fun K hK => worstUndercount_le G hK.le⟩⟩

/-! ## The setting -/

/-- **The model is well posed.** Every network has exactly one stationary law and exactly one positive
solution of its rate equations. Under the stationary law all moments of the total copy number are finite,
and `E[T] ≤ K`. -/
theorem model_well_posed {d : ℕ} (S : Net d) :
    (∃! p : State d → ℝ, IsStationary S p) ∧
    (∃! x : Fin d → ℝ, IsSteady S x) ∧
    ∀ p : State d → ℝ, IsStationary S p →
      (∀ m : ℕ, Summable fun n : State d => (count n : ℝ) ^ m * p n) ∧ meanTotal p ≤ S.K := by
  exact model_well_posed_aux S

/-- **The worst undercount is well defined.** For every graph `G` with at least one vertex and every
`K > 0`, the set of the numbers `E[T] - T_ode` is not empty, `Under_G(K)` is its least upper bound, and
`Under_G(K) ≤ K`. -/
theorem worstUndercount_well_defined {d : ℕ} (hd : 1 ≤ d) (G : LoopGraph d) (K : ℝ) (hK : 0 < K) :
    (undercounts G K).Nonempty ∧ IsLUB (undercounts G K) (worstUndercount G K) ∧
      worstUndercount G K ≤ K := by
  exact ⟨undercounts_nonempty hd G hK, isLUB_worstUndercount hd G hK, worstUndercount_le G hK.le⟩

/-! ## Theorem 1: linear undercount -/

/-- **Theorem 1.** Let `G` be a finite graph.

(a) If `G` contains `F1`, `F2`, `F3` or `F4`, then the lower limit of `Under_G(K) / K` as `K → ∞` is at
least `1 / 3`.

(b) If `G` contains `F5`, then this lower limit is at least `1 / 6728`.

Since also `Under_G(K) ≤ K` for every `K > 0`, `Under_G(K)` is of exact order `K` in both cases. -/
theorem linear_undercount {d : ℕ} (G : LoopGraph d) :
    (G.ContainsCopy patternF1 ∨ G.ContainsCopy patternF2 ∨ G.ContainsCopy patternF3 ∨
        G.ContainsCopy patternF4 → ((1 / 3 : ℝ) : EReal) ≤ undercountSlope G) ∧
    (G.ContainsCopy patternF5 → ((1 / 6728 : ℝ) : EReal) ≤ undercountSlope G) ∧
    ∀ K : ℝ, 0 < K → worstUndercount G K ≤ K := by
  refine ⟨fun h => GrowsAt.le_slope ?_, fun h => (grows_F5 h).le_slope, fun K hK =>
    worstUndercount_le G hK.le⟩
  rcases h with h | h | h | h
  exacts [grows_F1 h, grows_F2 h, grows_F3 h, grows_F4 h]

/-! ## Theorem 2: one loop changes the order of growth -/

/-- **Theorem 2.** Let `G` be the star with `m ≥ 2` leaves. Then `|Under_G(K) - √(K / π)| ≤ 202` for every
`K ≥ 30000`. If one loop is added to `G`, at any vertex `v`, the lower limit of `Under(K) / K` as `K → ∞`
is at least `1 / 6728`, and it is at least `1 / 3` if `v` is a leaf. -/
theorem star_loop_contrast (m : ℕ) (hm : 2 ≤ m) :
    (∀ K : ℝ, 30000 ≤ K → |worstUndercount (star m) K - √(K / Real.pi)| ≤ 202) ∧
    (∀ v : Fin (m + 1), ((1 / 6728 : ℝ) : EReal) ≤ undercountSlope ((star m).addLoop v)) ∧
    ∀ v : Fin (m + 1), v ≠ 0 → ((1 / 3 : ℝ) : EReal) ≤ undercountSlope ((star m).addLoop v) := by
  exact ⟨fun K hK => abs_star_sub_le (by omega) (by linarith), fun v => (grows_star_loop hm v).le_slope,
    fun v hv => (grows_star_leaf hm hv).le_slope⟩

/-- **The square-root law for every star.** The first bound of Theorem 2 holds for stars with one leaf as
well. So every star with at least one leaf has a sublinear worst undercount: `Under_G(K) / K` tends to `0`
as `K → ∞`. -/
theorem star_undercount (m : ℕ) (hm : 1 ≤ m) :
    (∀ K : ℝ, 30000 ≤ K → |worstUndercount (star m) K - √(K / Real.pi)| ≤ 202) ∧
    Filter.Tendsto (fun K : ℝ => worstUndercount (star m) K / K) Filter.atTop (nhds 0) := by
  exact ⟨fun K hK => abs_star_sub_le hm (by linarith), tendsto_star hm⟩

/-! ## Theorem 3: which connected graphs can have a sublinear undercount -/

/-- **Theorem 3.** Let `G` be a connected finite graph for which `Under_G(K) / K` does not stay bounded away
from `0` as `K → ∞`: there is no `c > 0` with `Under_G(K) / K ≥ c` for all large `K`. Then `G` has at most
two vertices, or it is the triangle without loops, or it is a loopless bipartite graph that contains no
path on six vertices. This is a necessary condition only. -/
theorem sublinear_undercount_graphs {d : ℕ} (G : LoopGraph d) (hG : G.Connected)
    (h : ¬ ∃ c : ℝ, 0 < c ∧ ∀ᶠ K : ℝ in Filter.atTop, c ≤ worstUndercount G K / K) :
    d ≤ 2 ∨ G.IsTriangle ∨ (G.IsLoopless ∧ G.IsBipartite ∧ ¬ G.ContainsCopy patternF2) := by
  exact graphs_of_not_linear hG h

/-- **The particular case of Theorem 3.** For every connected graph that has a loop and at least three
vertices, `Under_G(K)` is of exact order `K`: the lower limit of `Under_G(K) / K` as `K → ∞` is at least
`1 / 6728`, and `Under_G(K) ≤ K` for every `K > 0`. -/
theorem looped_graph_undercount {d : ℕ} (hd : 3 ≤ d) (G : LoopGraph d) (hG : G.Connected)
    (hloop : ∃ v, G.Adj v v) :
    ((1 / 6728 : ℝ) : EReal) ≤ undercountSlope G ∧ ∀ K : ℝ, 0 < K → worstUndercount G K ≤ K := by
  obtain ⟨v, hv⟩ := hloop
  exact ⟨(grows_of_loop hd hG hv).le_slope, fun K hK => worstUndercount_le G hK.le⟩

end OneSelfAnnihilationLoopTurnsSquareRootRate
