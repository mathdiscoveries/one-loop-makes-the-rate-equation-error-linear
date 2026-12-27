/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OneSelfAnnihilationLoopTurnsSquareRootRate.Setting
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Small rates on the other edges

For fixed synthesis rates, `E[T]` and `T_ode` depend continuously on the rates of pair removal. So if the
rates of a network `S₀` vanish outside the edges of a graph `G`, then `E[T] - T_ode ≤ Under_G(K)` for this
network, even if some edges of `G` have rate zero (`le_worstUndercount_of_support`). This takes the place of
the small positive rates `s` on the other edges in Section 1 of the written proof.
-/

@[expose] public section

open Finset Filter Topology

namespace OneSelfAnnihilationLoopTurnsSquareRootRate

variable {d : ℕ}

/-- The tail estimate that lets the limit in `tendsto_meanTotal` pass through the mean. -/
theorem IsStationary.Ex_le_box {S : Net d} {p : State d → ℝ} (hp : IsStationary S p) {f : State d → ℝ}
    (hf : Tame f) (h0 : ∀ n, 0 ≤ f n) (R : ℕ) :
    Ex p f ≤ ∑ n ∈ box d R, f n * p n + ((R : ℝ) + 1)⁻¹ * Ex p fun n => f n * count n := by
  classical
  let g : State d → ℝ := fun n => if n ∈ box d R then f n else 0
  have hg : Tame g := hf.ite _ (Tame.const 0)
  have hfc := hf.mul Tame.total
  have h1 : Ex p g = ∑ n ∈ box d R, f n * p n := by
    rw [Ex, tsum_eq_sum (s := box d R) fun n hn => by simp [g, hn]]
    exact sum_congr rfl fun n hn => by simp [g, hn]
  have h2 := hp.Ex_mono hf (hg.add ((Tame.const ((R : ℝ) + 1)⁻¹).mul hfc)) fun n => by
    by_cases hn : n ∈ box d R
    · simp only [g, hn, ite_true]
      have : 0 ≤ ((R : ℝ) + 1)⁻¹ * (f n * count n) :=
        mul_nonneg (by positivity) (mul_nonneg (h0 n) (Nat.cast_nonneg _))
      linarith
    · have h3 : (R : ℝ) + 1 ≤ count n := by
        rw [mem_box, not_le] at hn; exact_mod_cast hn
      simp only [g, hn, ite_false, zero_add]
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left h3 (h0 n)
  rwa [hp.Ex_add hg ((Tame.const _).mul hfc), h1, Ex_const_mul] at h2

theorem IsStationary.box_le_Ex {S : Net d} {p : State d → ℝ} (hp : IsStationary S p) {f : State d → ℝ}
    (hf : Tame f) (h0 : ∀ n, 0 ≤ f n) (R : ℕ) : ∑ n ∈ box d R, f n * p n ≤ Ex p f :=
  (hp.summable_tame hf).sum_le_tsum _ fun n _ => mul_nonneg (h0 n) (hp.nonneg n)

/-- The bound `E T² ≤ K² + K` of Section 1 of the written proof. -/
theorem IsStationary.Ex_count_sq_le {S : Net d} {p : State d → ℝ} (hp : IsStationary S p) :
    Ex p (fun n => (count n : ℝ) * count n) ≤ S.K ^ 2 + S.K := by
  have h1 : (fun n : State d => (count n : ℝ) * count n) = fun n => ∑ i, ∑ j, pr i j n + count n := by
    funext n
    have h2 : ∀ i j, (n i : ℝ) * n j = pr i j n + if i = j then (n i : ℝ) else 0 := fun i j => by
      simp only [pr]; ring
    have h3 : (count n : ℝ) = ∑ i, (n i : ℝ) := by simp [count]
    rw [h3, sum_mul_sum]
    simp only [h2, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
  rw [h1, hp.Ex_add (Tame.sum _ fun i => Tame.sum _ fun j => pr_tame i j) Tame.total,
    hp.Ex_sum _ fun i => Tame.sum _ fun j => pr_tame i j]
  refine add_le_add ?_ hp.meanTotal_le
  rw [sq, Net.K, sum_mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [hp.Ex_sum _ fun j => pr_tame i j]
  refine sum_le_sum fun j _ => ?_
  have a1 := hp.two_mul_Ex_pr_le i j
  have a2 := mul_le_mul_of_nonneg_left (hp.Ex_coord_le j) (S.k_pos i).le
  have a3 := mul_le_mul_of_nonneg_left (hp.Ex_coord_le i) (S.k_pos j).le
  linarith

section

variable {S : ℕ → Net d} {S₀ : Net d} (l : Ultrafilter ℕ) (hk : ∀ m, (S m).k = S₀.k)
  (hc : ∀ i j, Tendsto (fun m => (S m).c i j) l (𝓝 (S₀.c i j)))
include hk hc

theorem tendsto_rate (ρ : Rx d) (n : State d) :
    Tendsto (fun m => (S m).rate ρ n) l (𝓝 (S₀.rate ρ n)) := by
  rcases ρ with i | i | i | ⟨i, j⟩ <;> simp only [Net.rate, hk]
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact ((hc i i).mul_const _).mul_const _
  · split_ifs
    · exact ((hc i j).mul_const _).mul_const _
    · exact tendsto_const_nhds

theorem tendsto_inRate (ρ : Rx d) (n : State d) :
    Tendsto (fun m => (S m).inRate ρ n) l (𝓝 (S₀.inRate ρ n)) := by
  rcases ρ with i | i | i | ⟨i, j⟩ <;> simp only [Net.inRate, hk]
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact ((hc i i).mul_const _).mul_const _
  · split_ifs
    · exact ((hc i j).mul_const _).mul_const _
    · exact tendsto_const_nhds

/-- The mean total copy number is continuous in the rates of pair removal. -/
theorem tendsto_meanTotal {P : ℕ → State d → ℝ} {p : State d → ℝ}
    (hP : ∀ m, IsStationary (S m) (P m)) (hp : IsStationary S₀ p) :
    Tendsto (fun m => meanTotal (P m)) l (𝓝 (meanTotal p)) := by
  have hK : ∀ m, (S m).K = S₀.K := fun m => by simp only [Net.K, hk]
  have hK0 := S₀.K_nonneg
  have hsub : ∀ m (F : Finset (State d)), ∑ n ∈ F, P m n ≤ 1 := fun m F =>
    sum_le_hasSum _ (fun n _ => (hP m).nonneg n) (hP m).sum_one
  have hle1 : ∀ m n, P m n ≤ 1 := fun m n => by simpa using hsub m {n}
  have hlim : ∀ n, ∃ q, Tendsto (fun m => P m n) l (𝓝 q) := by
    intro n
    obtain ⟨q, -, hq⟩ := isCompact_Icc.ultrafilter_le_nhds' (l.map fun m => P m n)
      (Filter.Eventually.of_forall fun m => ⟨(hP m).nonneg n, hle1 m n⟩ :
        ∀ᶠ m in (l : Filter ℕ), P m n ∈ Set.Icc (0 : ℝ) 1)
    exact ⟨q, hq⟩
  choose q hq using hlim
  have hbox : ∀ (f : State d → ℝ) (R : ℕ), Tendsto (fun m => ∑ n ∈ box d R, f n * P m n) l
      (𝓝 (∑ n ∈ box d R, f n * q n)) := fun f R =>
    tendsto_finsetSum _ fun n _ => (hq n).const_mul _
  have hq0 : ∀ n, 0 ≤ q n := fun n => ge_of_tendsto' (hq n) fun m => (hP m).nonneg n
  have hq1 : ∀ F : Finset (State d), ∑ n ∈ F, q n ≤ 1 := fun F =>
    le_of_tendsto' (tendsto_finsetSum _ fun n _ => hq n) fun m => hsub m F
  have hqs : Summable q := summable_of_sum_le hq0 hq1
  have hinv : ∀ a : ℝ, Tendsto (fun R : ℕ => ((R : ℝ) + 1)⁻¹ * a) atTop (𝓝 (0 * a)) := fun a => by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const a
    simpa only [one_div] using this
  have hsum : ∑' n, q n = 1 := by
    refine le_antisymm (hqs.tsum_le_of_sum_le hq1) ?_
    have h1 : ∀ R : ℕ, 1 - ((R : ℝ) + 1)⁻¹ * S₀.K ≤ ∑' n, q n := by
      intro R
      refine le_trans ?_ (hqs.sum_le_tsum (box d R) fun n _ => hq0 n)
      have h2 := hbox (fun _ => 1) R
      simp only [one_mul] at h2
      refine ge_of_tendsto' h2 fun m => ?_
      have h3 := (hP m).Ex_le_box (Tame.const 1) (fun _ => zero_le_one) R
      simp only [one_mul, (hP m).Ex_const] at h3
      have h4 := mul_le_mul_of_nonneg_left (hP m).meanTotal_le
        (by positivity : 0 ≤ ((R : ℝ) + 1)⁻¹)
      rw [hK m] at h4
      change _ ≤ _ + ((R : ℝ) + 1)⁻¹ * meanTotal (P m) at h3
      linarith
    have h2 := (hinv S₀.K).const_sub 1
    rw [zero_mul, sub_zero] at h2
    exact le_of_tendsto' h2 h1
  have hstat : IsStationary S₀ q := by
    refine ⟨hq0, hsum ▸ hqs.hasSum, fun n => ?_⟩
    rw [S₀.exitRate_eq, S₀.inflow_eq]
    refine tendsto_nhds_unique
      ((tendsto_finsetSum _ fun ρ _ => tendsto_rate l hk hc ρ n).mul (hq n)) ?_
    refine (tendsto_finsetSum _ fun ρ _ => (tendsto_inRate l hk hc ρ n).mul (hq _)).congr fun m => ?_
    rw [← (S m).exitRate_eq, ← (S m).inflow_eq, (hP m).balance n]
  have hqp : q = p := hstat.unique hp
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hB := hinv (S₀.K ^ 2 + S₀.K)
  rw [zero_mul] at hB
  obtain ⟨R, hR⟩ := ((hB.eventually (gt_mem_nhds (half_pos hε)))).exists
  refine (Metric.tendsto_nhds.mp (hbox (fun n => (count n : ℝ)) R) (ε / 2) (half_pos hε)).mono
    fun m hm => ?_
  have h0 : ∀ n : State d, (0 : ℝ) ≤ count n := fun n => Nat.cast_nonneg _
  have hR0 : 0 ≤ ((R : ℝ) + 1)⁻¹ := by positivity
  have a1 := (hP m).Ex_le_box Tame.total h0 R
  have a2 := (hP m).box_le_Ex Tame.total h0 R
  have a3 := hp.Ex_le_box Tame.total h0 R
  have a4 := hp.box_le_Ex Tame.total h0 R
  have a5 := mul_le_mul_of_nonneg_left (hP m).Ex_count_sq_le hR0
  have a6 := mul_le_mul_of_nonneg_left hp.Ex_count_sq_le hR0
  rw [hK m] at a5
  rw [hqp, Real.dist_eq, abs_lt] at hm
  rw [Real.dist_eq, abs_lt]
  change _ < Ex (P m) (fun n => (count n : ℝ)) - Ex p (fun n => (count n : ℝ)) ∧
    Ex (P m) (fun n => (count n : ℝ)) - Ex p (fun n => (count n : ℝ)) < _
  constructor <;> linarith [hm.1, hm.2]

/-- The total of the rate equation is continuous in the rates of pair removal. -/
theorem tendsto_odeTotal {X : ℕ → Fin d → ℝ} {x : Fin d → ℝ} (hX : ∀ m, IsSteady (S m) (X m))
    (hx : IsSteady S₀ x) : Tendsto (fun m => odeTotal (X m)) l (𝓝 (odeTotal x)) := by
  have hXle : ∀ m i, X m i ≤ S₀.k i := fun m i => by
    have h1 := (hX m).eq i
    rw [hk] at h1
    have h2 : 0 ≤ ∑ j, (if i = j then 2 else 1) * (S m).c i j * X m j :=
      sum_nonneg fun j _ => mul_nonneg ((S m).a_nonneg i j) ((hX m).pos j).le
    have h3 := mul_nonneg ((hX m).pos i).le h2
    linarith
  obtain ⟨y, hy, hy'⟩ := isCompact_Icc.ultrafilter_le_nhds' (l.map X)
    (Filter.Eventually.of_forall fun m => ⟨fun i => ((hX m).pos i).le,
      fun i => hXle m i⟩ : ∀ᶠ m in (l : Filter ℕ), X m ∈ Set.Icc 0 S₀.k)
  have hy1 : Tendsto X l (𝓝 y) := hy'
  have hy2 : ∀ i, Tendsto (fun m => X m i) l (𝓝 (y i)) := fun i => tendsto_pi_nhds.mp hy1 i
  have heq : ∀ i, S₀.k i = y i * (1 + ∑ j, (if i = j then 2 else 1) * S₀.c i j * y j) := by
    intro i
    have h1 := (hy2 i).mul (tendsto_const_nhds (x := (1 : ℝ)) |>.add
      (tendsto_finsetSum Finset.univ fun j _ =>
        ((hc i j).const_mul (if i = j then (2 : ℝ) else 1)).mul (hy2 j)))
    refine tendsto_nhds_unique tendsto_const_nhds (h1.congr fun m => ?_)
    rw [← (hX m).eq i, hk]
  have hst : IsSteady S₀ y := by
    refine ⟨fun i => lt_of_le_of_ne (hy.1 i) fun h => ?_, heq⟩
    have h1 := heq i
    rw [← h] at h1
    simp only [zero_mul] at h1
    exact (S₀.k_pos i).ne' h1
  rw [← hst.unique hx]
  exact tendsto_finsetSum _ fun i _ => hy2 i

end

open scoped Classical in
/-- `S` with the rate `δ` added on every edge of `G`. -/
noncomputable def Net.addOn (S : Net d) (G : LoopGraph d) (δ : ℝ) (hδ : 0 ≤ δ) : Net d where
  k := S.k
  c i j := S.c i j + if G.Adj i j then δ else 0
  k_pos := S.k_pos
  c_nonneg i j := add_nonneg (S.c_nonneg i j) (by split_ifs; exacts [hδ, le_rfl])
  c_symm i j := by
    have : G.Adj i j ↔ G.Adj j i := ⟨G.symm i j, G.symm j i⟩
    simp only [this, S.c_symm i j]

/-- The lower bounds for `Under_G(K)` use networks whose rates are zero on the edges of `G` outside the
pattern. -/
theorem le_worstUndercount_of_support {G : LoopGraph d} {S₀ : Net d}
    (hG : ∀ i j, 0 < S₀.c i j → G.Adj i j) {p : State d → ℝ} {x : Fin d → ℝ}
    (hp : IsStationary S₀ p) (hx : IsSteady S₀ x) :
    meanTotal p - odeTotal x ≤ worstUndercount G S₀.K := by
  classical
  let S : ℕ → Net d := fun m => S₀.addOn G (1 / ((m : ℝ) + 1)) (by positivity)
  have hk : ∀ m, (S m).k = S₀.k := fun _ => rfl
  let l : Ultrafilter ℕ := hyperfilter ℕ
  have hl : (l : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  have hc : ∀ i j, Tendsto (fun m => (S m).c i j) l (𝓝 (S₀.c i j)) := by
    intro i j
    have h1 : Tendsto (fun m : ℕ => S₀.c i j + if G.Adj i j then 1 / ((m : ℝ) + 1) else 0) atTop
        (𝓝 (S₀.c i j + 0)) := by
      refine tendsto_const_nhds.add ?_
      by_cases h : G.Adj i j
      · simpa only [h, ite_true] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      · simp only [h, ite_false]; exact tendsto_const_nhds
    rw [add_zero] at h1
    exact h1.mono_left hl
  have hsup : ∀ m, (S m).SupportedOn G := by
    intro m i j
    have hpos : 0 < 1 / ((m : ℝ) + 1) := by positivity
    change 0 < S₀.c i j + (if G.Adj i j then 1 / ((m : ℝ) + 1) else 0) ↔ _
    by_cases h : G.Adj i j
    · simp only [h, ite_true, iff_true]
      linarith [S₀.c_nonneg i j]
    · simp only [h, ite_false, add_zero, iff_false]
      exact fun h' => h (hG i j h')
  choose P hP using fun m => exists_isStationary (S m)
  choose X hX using fun m => exists_isSteady (S m)
  refine le_of_tendsto' ((tendsto_meanTotal l hk hc hP hp).sub (tendsto_odeTotal l hk hc hX hx))
    fun m => ?_
  have h2 := le_worstUndercount (hsup m) (hP m) (hX m)
  have h3 : (S m).K = S₀.K := by simp only [Net.K, hk]
  rwa [h3] at h2

end OneSelfAnnihilationLoopTurnsSquareRootRate
