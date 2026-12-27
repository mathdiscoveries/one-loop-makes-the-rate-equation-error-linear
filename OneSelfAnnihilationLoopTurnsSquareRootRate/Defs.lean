/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Instances.EReal.Lemmas

@[expose] public section

/-!
# Definitions

The definitions of `Challenge.lean`, word for word: networks, stationary laws, the rate equation, reaction
graphs, the worst undercount, and the five patterns.
-/

namespace OneSelfAnnihilationLoopTurnsSquareRootRate

/-! ## Networks -/

/-- Copy numbers: `n i` is the number of molecules of species `i`, for `d` species. -/
abbrev State (d : ℕ) : Type := Fin d → ℕ

/-- A network of `d` species with unit dilution. Species `i` is made at rate `k i > 0`. The rates
`c i j = c j i ≥ 0` are the rates of pair removal: one molecule of each of two distinct species `i`, `j`
is removed at rate `c i j * n i * n j`, and two molecules of species `i` at rate
`c i i * n i * (n i - 1)`. All `c i j` may be zero. -/
structure Net (d : ℕ) where
  k : Fin d → ℝ
  c : Fin d → Fin d → ℝ
  k_pos : ∀ i, 0 < k i
  c_nonneg : ∀ i j, 0 ≤ c i j
  c_symm : ∀ i j, c i j = c j i

/-- The total synthesis rate `K = ∑ k i`. -/
def Net.K {d : ℕ} (S : Net d) : ℝ := ∑ i, S.k i

/-! ## The stochastic model

The copy numbers form a continuous-time Markov chain on `State d` with the transitions

* `n → n + e i` at rate `k i`;
* `n → n - e i` at rate `n i`;
* `n → n - e i - e j` at rate `c i j * n i * n j`, for `i < j`;
* `n → n - 2 e i` at rate `c i i * n i * (n i - 1)`.

Its total rate of births is the constant `K`, so it makes finitely many jumps in finite time, and its
stationary laws are the probability vectors that satisfy the balance equation at every state. -/

/-- One molecule of species `i`. -/
def e {d : ℕ} (i : Fin d) : State d := Pi.single i 1

/-- The total rate at which pairs are removed in the state `n`. Each unordered pair of distinct species
is counted once. -/
def Net.pairRate {d : ℕ} (S : Net d) (n : State d) : ℝ :=
  (∑ i, S.c i i * (n i : ℝ) * ((n i : ℝ) - 1)) +
    ∑ i, ∑ j, if i < j then S.c i j * (n i : ℝ) * (n j : ℝ) else 0

/-- The total rate at which the chain leaves the state `n`. -/
def Net.exitRate {d : ℕ} (S : Net d) (n : State d) : ℝ :=
  (∑ i, (S.k i + (n i : ℝ))) + S.pairRate n

/-- The total probability flow into the state `n` when the chain has the law `p`: by a birth from
`n - e i`, by a dilution from `n + e i`, by a removal of two molecules of species `i` from
`n + e i + e i`, and by a removal of one molecule each of `i < j` from `n + e i + e j`. -/
def Net.inflow {d : ℕ} (S : Net d) (p : State d → ℝ) (n : State d) : ℝ :=
  (∑ i, ((if 0 < n i then S.k i * p (n - e i) else 0) +
      ((n i : ℝ) + 1) * p (n + e i) +
      S.c i i * ((n i : ℝ) + 2) * ((n i : ℝ) + 1) * p (n + e i + e i))) +
    ∑ i, ∑ j, if i < j then
      S.c i j * ((n i : ℝ) + 1) * ((n j : ℝ) + 1) * p (n + e i + e j) else 0

/-- `p` is a stationary law of the chain: a probability vector on the states for which the flow out of
every state equals the flow into it. -/
structure IsStationary {d : ℕ} (S : Net d) (p : State d → ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ p n
  sum_one : HasSum p 1
  balance : ∀ n, S.exitRate n * p n = S.inflow p n

/-- The total copy number `T = ∑ N i` in the state `n`. -/
def count {d : ℕ} (n : State d) : ℕ := ∑ i, n i

/-- The mean total copy number `E[T]` under the law `p`. It is a series over all states; the theorem
`model_well_posed` says that it converges for a stationary law. -/
noncomputable def meanTotal {d : ℕ} (p : State d → ℝ) : ℝ := ∑' n, (count n : ℝ) * p n

/-! ## The rate equation -/

/-- `x` is a positive solution of the rate equations `k i = x i * (1 + ∑ j, a i j * x j)`, where
`a i j = c i j` for `i ≠ j` and `a i i = 2 * c i i`. -/
structure IsSteady {d : ℕ} (S : Net d) (x : Fin d → ℝ) : Prop where
  pos : ∀ i, 0 < x i
  eq : ∀ i, S.k i = x i * (1 + ∑ j, (if i = j then 2 else 1) * S.c i j * x j)

/-- The total `T_ode = ∑ x i` of the rate equation. -/
def odeTotal {d : ℕ} (x : Fin d → ℝ) : ℝ := ∑ i, x i

/-! ## Reaction graphs -/

/-- A finite graph on the species `0, …, d - 1`. Loops are allowed, multiple edges are not: `G.Adj i j`
says that `i` and `j` are joined by an edge, and `G.Adj i i` that there is a loop at `i`. -/
structure LoopGraph (d : ℕ) where
  Adj : Fin d → Fin d → Prop
  symm : ∀ i j, Adj i j → Adj j i

/-- The rates of pair removal are supported exactly on `G`: `c i j > 0` when `i j` is an edge of `G` (a
loop if `i = j`), and `c i j = 0` otherwise, since `c i j ≥ 0` in every network. -/
def Net.SupportedOn {d : ℕ} (S : Net d) (G : LoopGraph d) : Prop := ∀ i j, 0 < S.c i j ↔ G.Adj i j

/-- The numbers `E[T] - T_ode` for all networks with total synthesis rate `K` whose rates of pair removal
are supported exactly on `G`. -/
def undercounts {d : ℕ} (G : LoopGraph d) (K : ℝ) : Set ℝ :=
  {u | ∃ (S : Net d) (p : State d → ℝ) (x : Fin d → ℝ), S.K = K ∧ S.SupportedOn G ∧
    IsStationary S p ∧ IsSteady S x ∧ u = meanTotal p - odeTotal x}

/-- `Under_G(K)`, the supremum of `E[T] - T_ode` over all networks with total synthesis rate `K` whose
rates of pair removal are supported exactly on `G`. The theorem `worstUndercount_well_defined` says that
this is a true supremum of a nonempty set bounded above for `d ≥ 1` and `K > 0`. -/
noncomputable def worstUndercount {d : ℕ} (G : LoopGraph d) (K : ℝ) : ℝ := sSup (undercounts G K)

/-- The lower limit of `Under_G(K) / K` as `K → ∞`, taken in the extended real numbers, where it always
exists. -/
noncomputable def undercountSlope {d : ℕ} (G : LoopGraph d) : EReal :=
  Filter.liminf (fun K : ℝ => ((worstUndercount G K / K : ℝ) : EReal)) Filter.atTop

/-- `G` contains `H`: some injective map of the vertices takes every edge of `H`, loops included, to an
edge of `G`. So `H` is isomorphic to a subgraph of `G`, not necessarily induced. -/
def LoopGraph.ContainsCopy {d h : ℕ} (G : LoopGraph d) (H : LoopGraph h) : Prop :=
  ∃ f : Fin h → Fin d, Function.Injective f ∧ ∀ i j, H.Adj i j → G.Adj (f i) (f j)

/-- Any two vertices are joined by a path. -/
def LoopGraph.Connected {d : ℕ} (G : LoopGraph d) : Prop := ∀ i j, Relation.ReflTransGen G.Adj i j

/-- `G` has no loop. -/
def LoopGraph.IsLoopless {d : ℕ} (G : LoopGraph d) : Prop := ∀ i, ¬ G.Adj i i

/-- The vertices can be coloured with two colours so that the two ends of every edge have different
colours. -/
def LoopGraph.IsBipartite {d : ℕ} (G : LoopGraph d) : Prop :=
  ∃ side : Fin d → Bool, ∀ i j, G.Adj i j → side i ≠ side j

/-- `G` is the triangle without loops: it has three vertices, and its edges are the pairs of distinct
vertices. -/
def LoopGraph.IsTriangle {d : ℕ} (G : LoopGraph d) : Prop := d = 3 ∧ ∀ i j, G.Adj i j ↔ i ≠ j

/-- The star with `m` leaves: the centre `0` is joined to the vertices `1, …, m`, and there are no other
edges and no loops. -/
def star (m : ℕ) : LoopGraph (m + 1) where
  Adj i j := (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)
  symm := fun _ _ h => Or.symm h

/-- The graph `G` with a loop added at the vertex `v`. -/
def LoopGraph.addLoop {d : ℕ} (G : LoopGraph d) (v : Fin d) : LoopGraph d where
  Adj i j := G.Adj i j ∨ (i = v ∧ j = v)
  symm := fun i j h => Or.elim h (fun a => Or.inl (G.symm i j a)) (fun a => Or.inr ⟨a.2, a.1⟩)

/-- The graph whose edges are the pairs in the list `E`. A pair `(i, i)` is a loop at `i`. -/
def LoopGraph.ofEdges {d : ℕ} (E : List (Fin d × Fin d)) : LoopGraph d where
  Adj i j := (i, j) ∈ E ∨ (j, i) ∈ E
  symm := fun _ _ h => Or.symm h

/-! ## The five patterns -/

/-- `F1`: the path `0 - 1 - 2` with a loop at the end vertex `2`. -/
def patternF1 : LoopGraph 3 := LoopGraph.ofEdges [(0, 1), (1, 2), (2, 2)]

/-- `F2`: the path on six vertices. -/
def patternF2 : LoopGraph 6 := LoopGraph.ofEdges [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)]

/-- `F3`: the cycle on five vertices. -/
def patternF3 : LoopGraph 5 := LoopGraph.ofEdges [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]

/-- `F4`: the triangle `0, 1, 2` with the pendant edge from `2` to `3`. -/
def patternF4 : LoopGraph 4 := LoopGraph.ofEdges [(0, 1), (1, 2), (2, 0), (2, 3)]

/-- `F5`: the path `0 - 1 - 2` with a loop at the middle vertex `1`. -/
def patternF5 : LoopGraph 3 := LoopGraph.ofEdges [(0, 1), (1, 2), (1, 1)]

end OneSelfAnnihilationLoopTurnsSquareRootRate
