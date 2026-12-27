/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OneSelfAnnihilationLoopTurnsSquareRootRate.Balance

/-!
# Uniqueness of the stationary law and of the solution of the rate equations

Nonnegative weights that satisfy the balance equation and vanish at one state vanish at every state. For the
difference `v` of two stationary laws, `|v|` satisfies the balance equation too, and `|v| + v` vanishes
somewhere. For the rate equations the proof is the monotonicity of the logarithm, which is the strict
concavity behind the convex function in Section 1 of the written proof.
-/

@[expose] public section

open Finset

namespace OneSelfAnnihilationLoopTurnsSquareRootRate

variable {d : ℕ}

/-- The zero set of balanced nonnegative weights contains the sources of all reactions into it. -/
theorem Net.source_eq_zero (S : Net d) {w : State d → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hb : ∀ n, S.exitRate n * w n = S.inflow w n) {n : State d} (hn : w n = 0) (ρ : Rx d)
    (hρ : S.inRate ρ n ≠ 0) : w (source ρ n) = 0 := by
  have hin : ∀ ρ, 0 ≤ S.inRate ρ n := by
    intro ρ
    by_cases h : target ρ (source ρ n) = n
    · rw [← S.rate_source ρ h]; exact S.rate_nonneg _ _
    · rw [S.inRate_eq_zero ρ h]
  have h := hb n
  rw [hn, mul_zero, S.inflow_eq] at h
  have h1 := (sum_eq_zero_iff_of_nonneg fun ρ _ => mul_nonneg (hin ρ) (hw _)).1 h.symm ρ (mem_univ ρ)
  exact (mul_eq_zero.1 h1).resolve_left hρ

theorem Net.eq_zero_of_eq_zero (S : Net d) {w : State d → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hb : ∀ n, S.exitRate n * w n = S.inflow w n) {n₀ : State d} (hn : w n₀ = 0) (n : State d) :
    w n = 0 := by
  have hdown : ∀ n (i : Fin d), 0 < n i → w n = 0 → w (n - e i) = 0 := fun n i hi h0 =>
    S.source_eq_zero hw hb h0 (.inl i) (by simp [Net.inRate, hi, (S.k_pos i).ne'])
  have hup : ∀ n (i : Fin d), w n = 0 → w (n + e i) = 0 := fun n i h0 =>
    S.source_eq_zero hw hb h0 (.inr (.inl i)) (by simp only [Net.inRate]; positivity)
  have hpos : ∀ n : State d, count n ≠ 0 → ∃ i, 0 < n i := by
    intro n h
    by_contra h1
    push Not at h1
    exact h (sum_eq_zero fun i _ => Nat.le_zero.1 (h1 i))
  have hzero : ∀ n : State d, count n = 0 → n = 0 := fun n h =>
    funext fun i => (sum_eq_zero_iff.1 h) i (mem_univ i)
  have h0 : ∀ m, ∀ n : State d, count n = m → w n = 0 → w 0 = 0 := by
    intro m
    induction m with
    | zero => intro n h h'; rwa [hzero n h] at h'
    | succ m ih =>
      intro n h h'
      obtain ⟨i, hi⟩ := hpos n (by omega)
      have := count_sub_e hi
      exact ih (n - e i) (by omega) (hdown n i hi h')
  have h1 : ∀ m, ∀ n : State d, count n = m → w n = 0 := by
    intro m
    induction m with
    | zero => intro n h; rw [hzero n h]; exact h0 _ n₀ rfl hn
    | succ m ih =>
      intro n h
      obtain ⟨i, hi⟩ := hpos n (by omega)
      have := count_sub_e hi
      rw [← sub_add_e hi]
      exact hup _ i (ih _ (by omega))
  exact h1 _ n rfl

/-- A stationary law gives every state positive probability. -/
theorem IsStationary.pos {S : Net d} {p : State d → ℝ} (hp : IsStationary S p) (n : State d) :
    0 < p n := by
  refine (hp.nonneg n).lt_of_ne fun h => ?_
  have h1 : p = fun _ => 0 := funext (S.eq_zero_of_eq_zero hp.nonneg hp.balance h.symm)
  have h2 := hp.sum_one
  rw [h1] at h2
  exact zero_ne_one (hasSum_zero.unique h2)

theorem IsStationary.unique {S : Net d} {p q : State d → ℝ} (hp : IsStationary S p)
    (hq : IsStationary S q) : p = q := by
  let v : State d → ℝ := fun n => p n - q n
  have hvb : ∀ n, S.exitRate n * v n = S.inflow v n := by
    intro n
    simp only [v, S.inflow_eq, mul_sub, sum_sub_distrib]
    rw [hp.balance, hq.balance, S.inflow_eq, S.inflow_eq]
  have hexit : ∀ n, 0 ≤ S.exitRate n := fun n => by
    rw [S.exitRate_eq]; exact sum_nonneg fun ρ _ => S.rate_nonneg ρ n
  have hin : ∀ ρ n, 0 ≤ S.inRate ρ n := by
    intro ρ n
    by_cases h : target ρ (source ρ n) = n
    · rw [← S.rate_source ρ h]; exact S.rate_nonneg _ _
    · rw [S.inRate_eq_zero ρ h]
  have hle : ∀ n, S.exitRate n * |v n| ≤ S.inflow (fun n => |v n|) n := by
    intro n
    calc S.exitRate n * |v n| = |S.inflow v n| := by
          rw [← hvb, abs_mul, abs_of_nonneg (hexit n)]
      _ ≤ ∑ ρ, |S.inRate ρ n * v (source ρ n)| := by
          rw [S.inflow_eq]; exact abs_sum_le_sum_abs _ _
      _ = S.inflow (fun n => |v n|) n := by
          rw [S.inflow_eq]
          exact sum_congr rfl fun ρ _ => by rw [abs_mul, abs_of_nonneg (hin ρ n)]
  have hsum : ∀ ρ, Summable fun n => S.rate ρ n * 1 * |v n| := by
    intro ρ
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
      ((hp.summable_tame (S.rate_tame ρ)).add (hq.summable_tame (S.rate_tame ρ)))
    · exact mul_nonneg (by simpa using S.rate_nonneg ρ n) (abs_nonneg _)
    · have h1 := S.rate_nonneg ρ n
      have h2 : |v n| ≤ p n + q n := by
        rw [abs_le]; constructor <;> simp only [v] <;> linarith [hp.nonneg n, hq.nonneg n]
      nlinarith
  have h1 := hasSum_sum fun ρ (_ : ρ ∈ univ) => (hsum ρ).hasSum
  have h2 := hasSum_sum fun ρ (_ : ρ ∈ univ) =>
    (S.hasSum_target_iff ρ (fun n => |v n|) fun _ => 1).1 (hsum ρ).hasSum
  have h3 := h2.sub h1
  rw [sub_self] at h3
  have h4 : (fun n => ∑ ρ, S.inRate ρ n * |v (source ρ n)| * 1 - ∑ ρ, S.rate ρ n * 1 * |v n|)
      = fun n => S.inflow (fun n => |v n|) n - S.exitRate n * |v n| := by
    funext n
    rw [S.inflow_eq, S.exitRate_eq, sum_mul]; simp only [mul_one]
  have h5 := (hasSum_zero_iff_of_nonneg fun n => ?_).1 h3
  · have habs : ∀ n, S.exitRate n * |v n| = S.inflow (fun n => |v n|) n := by
      intro n
      have h6 := congrFun (h4.symm.trans h5) n
      simp only [Pi.zero_apply] at h6
      linarith
    have hv0 : HasSum v 0 := by simpa using hp.sum_one.sub hq.sum_one
    by_cases hex : ∃ n, v n ≤ 0
    · obtain ⟨n₀, hn₀⟩ := hex
      have h7 : ∀ n, |v n| + v n = 0 := by
        refine S.eq_zero_of_eq_zero (w := fun n => |v n| + v n) (n₀ := n₀)
          (fun n => by linarith [neg_abs_le (v n)]) (fun n => ?_) (by simp [abs_of_nonpos hn₀])
        rw [mul_add, habs, hvb]
        simp only [S.inflow_eq, mul_add, sum_add_distrib]
      have h8 : ∀ n, 0 ≤ -v n := fun n => by linarith [h7 n, abs_nonneg (v n)]
      have h9 := (hasSum_zero_iff_of_nonneg h8).1 (by simpa using hv0.neg)
      funext n
      have := congrFun h9 n
      simp only [v, Pi.zero_apply] at this
      linarith
    · push Not at hex
      exact absurd (congrFun ((hasSum_zero_iff_of_nonneg fun n => (hex n).le).1 hv0) 0)
        (hex 0).ne'
  · have := hle n
    rw [S.inflow_eq, S.exitRate_eq, sum_mul] at this
    simp only [mul_one]
    linarith

/-- The monotonicity of the logarithm, in the form that the proof of `IsSteady.unique` sums over the
species. -/
theorem sub_mul_log_nonneg {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    0 ≤ (s - t) * (Real.log s - Real.log t) := by
  rcases le_total s t with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h) (sub_nonpos.2 (Real.log_le_log hs h))
  · exact mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (Real.log_le_log ht h))

theorem IsSteady.unique {S : Net d} {x y : Fin d → ℝ} (hx : IsSteady S x) (hy : IsSteady S y) :
    x = y := by
  let l : Fin d → ℝ := fun i => Real.log (x i) - Real.log (y i)
  have hex : ∀ i, S.k i = x i + ∑ j, S.a i j * (x i * x j) := fun i => by
    rw [hx.eq i, mul_add, mul_one, mul_sum]
    congr 1; exact sum_congr rfl fun j _ => by simp only [Net.a]; ring
  have hey : ∀ i, S.k i = y i + ∑ j, S.a i j * (y i * y j) := fun i => by
    rw [hy.eq i, mul_add, mul_one, mul_sum]
    congr 1; exact sum_congr rfl fun j _ => by simp only [Net.a]; ring
  let q : Fin d → Fin d → ℝ := fun i j => S.a i j * (x i * x j - y i * y j)
  have hq : ∀ i j, q i j = q j i := fun i j => by simp only [q]; rw [S.a_symm]; ring
  have h1 : ∑ i, (x i - y i) * l i + ∑ i, ∑ j, q i j * l i = 0 := by
    rw [← sum_add_distrib]
    refine sum_eq_zero fun i _ => ?_
    have h := (hex i).symm.trans (hey i)
    have h2 : ∑ j, q i j = ∑ j, S.a i j * (x i * x j) - ∑ j, S.a i j * (y i * y j) := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun j _ => by simp only [q]; ring
    rw [← sum_mul, h2, ← add_mul]
    rw [show x i - y i + (∑ j, S.a i j * (x i * x j) - ∑ j, S.a i j * (y i * y j)) = 0 by linarith,
      zero_mul]
  have h2 : ∑ i, ∑ j, q i j * l i = ∑ i, ∑ j, q i j * l j := by
    rw [sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hq]
  have h3 : 0 ≤ ∑ i, ∑ j, q i j * (l i + l j) := by
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
    have h := sub_mul_log_nonneg (mul_pos (hx.pos i) (hx.pos j)) (mul_pos (hy.pos i) (hy.pos j))
    rw [Real.log_mul (hx.pos i).ne' (hx.pos j).ne', Real.log_mul (hy.pos i).ne' (hy.pos j).ne'] at h
    have h4 := mul_nonneg (S.a_nonneg i j) h
    simp only [q, l]
    linarith
  simp only [mul_add, sum_add_distrib] at h3
  have h4 : ∀ i ∈ univ, 0 ≤ (x i - y i) * l i := fun i _ => sub_mul_log_nonneg (hx.pos i) (hy.pos i)
  have h5 := (sum_eq_zero_iff_of_nonneg h4).1 (le_antisymm (by linarith) (sum_nonneg h4))
  funext i
  rcases mul_eq_zero.1 (h5 i (mem_univ i)) with h | h
  · linarith
  · exact Real.log_injOn_pos (hx.pos i) (hy.pos i) (by simp only [l] at h; linarith)

end OneSelfAnnihilationLoopTurnsSquareRootRate
