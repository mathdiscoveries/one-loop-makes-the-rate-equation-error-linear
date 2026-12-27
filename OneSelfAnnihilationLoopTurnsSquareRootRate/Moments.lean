/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OneSelfAnnihilationLoopTurnsSquareRootRate.Reactions
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# First moments of a stationary law

Every stationary law of a network satisfies `E[T + 2 pairRate] ≤ K`. In particular the mean total copy
number and the mean pair-removal flux are finite.
-/

@[expose] public section

open Finset

namespace OneSelfAnnihilationLoopTurnsSquareRootRate

/-- The mean pair-removal flux `E[∑_{i<j} c i j * N i * N j + ∑_i c i i * N i * (N i - 1)]` under the
law `p`. It is a series over all states. -/
noncomputable def meanFlux {d : ℕ} (S : Net d) (p : State d → ℝ) : ℝ := ∑' n, S.pairRate n * p n

/-- The pair-removal flux `∑_{i ≤ j} c i j * x i * x j` of the rate equation. -/
def odeFlux {d : ℕ} (S : Net d) (x : Fin d → ℝ) : ℝ :=
  (∑ i, S.c i i * x i ^ 2) + ∑ i, ∑ j, if i < j then S.c i j * x i * x j else 0

variable {d : ℕ}

theorem Net.pairRate_eq (S : Net d) (n : State d) :
    S.pairRate n = ∑ ρ : Fin d ⊕ (Fin d × Fin d), S.rate (.inr (.inr ρ)) n := by
  simp only [Net.pairRate, Fintype.sum_sum_type, Fintype.sum_prod_type, Net.rate]

theorem Net.pairRate_nonneg (S : Net d) (n : State d) : 0 ≤ S.pairRate n := by
  rw [S.pairRate_eq]; exact sum_nonneg fun ρ _ => S.rate_nonneg _ _

/-- A removal with positive rate takes two molecules away. -/
theorem Net.count_removal (S : Net d) (ρ : Fin d ⊕ (Fin d × Fin d)) (n : State d)
    (h : S.rate (.inr (.inr ρ)) n ≠ 0) : count (target (.inr (.inr ρ)) n) + 2 = count n := by
  have h1 := S.eq_source (.inr (.inr ρ)) rfl h
  conv_rhs => rw [h1]
  rcases ρ with i | ⟨i, j⟩ <;> simp only [source, count_add, count_e]

/-- The generator applied to the function `(R + 2 - T)⁺`. It vanishes outside a finite set, and up to the
constant `K` it dominates `T + 2 pairRate` on the states with at most `R` molecules. -/
theorem Net.gen_cutoff (S : Net d) (R : ℕ) (n : State d) :
    (if n ∈ box d R then (count n : ℝ) + 2 * S.pairRate n else 0) - S.K
      ≤ S.gen (fun m => ((R + 2 - count m : ℕ) : ℝ)) n := by
  have hb : ∀ i, -S.k i ≤ S.rate (.inl i) n
      * (((R + 2 - count (target (.inl i) n) : ℕ) : ℝ) - ((R + 2 - count n : ℕ) : ℝ)) := by
    intro i
    simp only [Net.rate, target, count_add, count_e]
    have h1 : ((R + 2 - count n : ℕ) : ℝ) ≤ ((R + 2 - (count n + 1) : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : R + 2 - count n ≤ R + 2 - (count n + 1) + 1)
    nlinarith [S.k_pos i]
  have hd : ∀ i, (if n ∈ box d R then (n i : ℝ) else 0) ≤ S.rate (.inr (.inl i)) n
      * (((R + 2 - count (target (.inr (.inl i)) n) : ℕ) : ℝ) - ((R + 2 - count n : ℕ) : ℝ)) := by
    intro i
    simp only [Net.rate, target]
    rcases Nat.eq_zero_or_pos (n i) with h | h
    · simp [h]
    have h1 := count_sub_e h
    split_ifs with h2
    · rw [mem_box] at h2
      have h3 : ((R + 2 - count (n - e i) : ℕ) : ℝ) = ((R + 2 - count n : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : R + 2 - count (n - e i) = R + 2 - count n + 1)
      rw [h3]; linarith
    · have h3 : ((R + 2 - count n : ℕ) : ℝ) ≤ ((R + 2 - count (n - e i) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : R + 2 - count n ≤ R + 2 - count (n - e i))
      exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 h3)
  have hr : ∀ ρ, (if n ∈ box d R then 2 * S.rate (.inr (.inr ρ)) n else 0)
      ≤ S.rate (.inr (.inr ρ)) n * (((R + 2 - count (target (.inr (.inr ρ)) n) : ℕ) : ℝ)
        - ((R + 2 - count n : ℕ) : ℝ)) := by
    intro ρ
    by_cases h : S.rate (.inr (.inr ρ)) n = 0
    · simp [h]
    have h1 := S.count_removal ρ n h
    split_ifs with h2
    · rw [mem_box] at h2
      have h3 : ((R + 2 - count (target (.inr (.inr ρ)) n) : ℕ) : ℝ)
          = ((R + 2 - count n : ℕ) : ℝ) + 2 := by
        exact_mod_cast (by omega : R + 2 - count (target (.inr (.inr ρ)) n) = R + 2 - count n + 2)
      rw [h3]; linarith
    · have h3 : ((R + 2 - count n : ℕ) : ℝ)
          ≤ ((R + 2 - count (target (.inr (.inr ρ)) n) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : R + 2 - count n ≤ R + 2 - count (target (.inr (.inr ρ)) n))
      exact mul_nonneg (S.rate_nonneg _ _) (sub_nonneg.2 h3)
  have hb' := sum_le_sum fun i (_ : i ∈ univ) => hb i
  have hd' := sum_le_sum fun i (_ : i ∈ univ) => hd i
  have hr' := sum_le_sum fun ρ (_ : ρ ∈ univ) => hr ρ
  simp only [Net.gen]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 : ∑ i, -S.k i = -S.K := by simp [Net.K]
  have h2 : (if n ∈ box d R then (count n : ℝ) + 2 * S.pairRate n else 0)
      = (∑ i, if n ∈ box d R then (n i : ℝ) else 0)
        + ∑ ρ, if n ∈ box d R then 2 * S.rate (.inr (.inr ρ)) n else 0 := by
    split_ifs
    · rw [S.pairRate_eq, mul_sum]; simp [count]
    · simp
  rw [h2]
  linarith

/-- `E[T + 2 pairRate] ≤ K` for every stationary law, as a bound for all finite partial sums. -/
theorem IsStationary.sum_le {S : Net d} {p : State d → ℝ} (hp : IsStationary S p)
    (F : Finset (State d)) : ∑ n ∈ F, ((count n : ℝ) + 2 * S.pairRate n) * p n ≤ S.K := by
  obtain ⟨R, hR⟩ : ∃ R, F ⊆ box d R :=
    ⟨F.sup count, fun n hn => mem_box.2 (le_sup (f := count) hn)⟩
  have h0 : ∀ n, 0 ≤ ((count n : ℝ) + 2 * S.pairRate n) * p n := fun n =>
    mul_nonneg (by have := S.pairRate_nonneg n; positivity) (hp.nonneg n)
  refine (sum_le_sum_of_subset_of_nonneg hR fun n _ _ => h0 n).trans ?_
  have h1 := hp.hasSum_gen (fun m => ((R + 2 - count m : ℕ) : ℝ)) (box d (R + 2)) fun n hn => by
    rw [mem_box, not_le] at hn
    simp [Nat.sub_eq_zero_of_le hn.le]
  have h2 : HasSum (fun n => if n ∈ box d R then ((count n : ℝ) + 2 * S.pairRate n) * p n else 0)
      (∑ n ∈ box d R, ((count n : ℝ) + 2 * S.pairRate n) * p n) := by
    have h : ∑ n ∈ box d R, ((count n : ℝ) + 2 * S.pairRate n) * p n = ∑ n ∈ box d R,
        if n ∈ box d R then ((count n : ℝ) + 2 * S.pairRate n) * p n else 0 :=
      sum_congr rfl fun n hn => by simp only [hn, ite_true]
    rw [h]
    exact hasSum_sum_of_ne_finset_zero fun n hn => by simp [hn]
  have h3 := hasSum_le (fun n => ?_) (h2.sub (hp.sum_one.mul_left S.K)) h1
  · linarith
  · have h4 := mul_le_mul_of_nonneg_left (S.gen_cutoff R n) (hp.nonneg n)
    refine le_trans (le_of_eq ?_) h4
    split_ifs <;> ring

theorem IsStationary.summable_count {S : Net d} {p : State d → ℝ} (hp : IsStationary S p) :
    Summable fun n => (count n : ℝ) * p n :=
  summable_of_sum_le (fun n => mul_nonneg (Nat.cast_nonneg _) (hp.nonneg n)) (c := S.K) fun F =>
    (sum_le_sum fun n _ => mul_le_mul_of_nonneg_right
      (by linarith [S.pairRate_nonneg n]) (hp.nonneg n)).trans (hp.sum_le F)

theorem IsStationary.summable_pairRate {S : Net d} {p : State d → ℝ} (hp : IsStationary S p) :
    Summable fun n => S.pairRate n * p n :=
  summable_of_sum_le (fun n => mul_nonneg (S.pairRate_nonneg n) (hp.nonneg n)) (c := S.K) fun F =>
    (sum_le_sum fun n _ => mul_le_mul_of_nonneg_right
      (by linarith [S.pairRate_nonneg n, (Nat.cast_nonneg (count n) : (0 : ℝ) ≤ count n)])
      (hp.nonneg n)).trans (hp.sum_le F)

/-- One half of molecule balance. -/
theorem IsStationary.meanTotal_add_le {S : Net d} {p : State d → ℝ} (hp : IsStationary S p) :
    meanTotal p + 2 * meanFlux S p ≤ S.K := by
  have h := hp.summable_count.hasSum.add (hp.summable_pairRate.hasSum.mul_left 2)
  refine hasSum_le_of_sum_le h fun F => ?_
  refine le_trans (le_of_eq (sum_congr rfl fun n _ => ?_)) (hp.sum_le F)
  ring

theorem IsStationary.meanTotal_nonneg {S : Net d} {p : State d → ℝ} (hp : IsStationary S p) :
    0 ≤ meanTotal p := tsum_nonneg fun n => mul_nonneg (Nat.cast_nonneg _) (hp.nonneg n)

theorem IsStationary.meanFlux_nonneg {S : Net d} {p : State d → ℝ} (hp : IsStationary S p) :
    0 ≤ meanFlux S p := tsum_nonneg fun n => mul_nonneg (S.pairRate_nonneg n) (hp.nonneg n)

theorem odeFlux_nonneg (S : Net d) {x : Fin d → ℝ} (hx : ∀ i, 0 ≤ x i) : 0 ≤ odeFlux S x := by
  refine add_nonneg (sum_nonneg fun i _ => mul_nonneg (S.c_nonneg i i) (sq_nonneg _))
    (sum_nonneg fun i _ => sum_nonneg fun j _ => ?_)
  split_ifs
  · exact mul_nonneg (mul_nonneg (S.c_nonneg i j) (hx i)) (hx j)
  · exact le_rfl

theorem IsSteady.total_le {S : Net d} {x : Fin d → ℝ} (hx : IsSteady S x) : odeTotal x ≤ S.K := by
  refine sum_le_sum fun i _ => ?_
  rw [hx.eq i]
  refine le_mul_of_one_le_right (hx.pos i).le (le_add_of_nonneg_right (sum_nonneg fun j _ => ?_))
  have h1 := S.c_nonneg i j
  have h2 := (hx.pos j).le
  split_ifs <;> positivity

end OneSelfAnnihilationLoopTurnsSquareRootRate
