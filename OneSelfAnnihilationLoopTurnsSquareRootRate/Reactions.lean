/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OneSelfAnnihilationLoopTurnsSquareRootRate.Defs
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Reactions and the generator

The transitions of the chain are indexed by one finite type `Rx d` of reactions. Each reaction `ρ` has a
rate `S.rate ρ n` and a target `target ρ n` in the state `n`, and its reversal is described by
`S.inRate ρ n` and `source ρ n`: the reaction leads from `m` to `n` with positive rate only if
`m = source ρ n`. The main result `IsStationary.hasSum_gen` is the stationary identity `E[L f(N)] = 0` for
functions `f` that vanish outside a finite set.
-/

@[expose] public section

open Finset

namespace OneSelfAnnihilationLoopTurnsSquareRootRate

variable {d : ℕ}

/-- The reactions: birth of one molecule, dilution of one molecule, removal of two molecules of one
species, and removal of a pair of species `(i, j)`, which has rate zero unless `i < j`. -/
abbrev Rx (d : ℕ) : Type := Fin d ⊕ Fin d ⊕ Fin d ⊕ (Fin d × Fin d)

/-- The rate of a reaction in the state `n`. -/
def Net.rate (S : Net d) : Rx d → State d → ℝ
  | .inl i, _ => S.k i
  | .inr (.inl i), n => (n i : ℝ)
  | .inr (.inr (.inl i)), n => S.c i i * (n i : ℝ) * ((n i : ℝ) - 1)
  | .inr (.inr (.inr (i, j))), n => if i < j then S.c i j * (n i : ℝ) * (n j : ℝ) else 0

/-- The state after a reaction in the state `n`. -/
def target : Rx d → State d → State d
  | .inl i, n => n + e i
  | .inr (.inl i), n => n - e i
  | .inr (.inr (.inl i)), n => n - e i - e i
  | .inr (.inr (.inr (i, j))), n => n - e i - e j

/-- The rate at which a reaction leads from `source ρ n` to `n`. It is zero if the reaction cannot reach `n` from
there, which happens for a birth of a species that is absent from `n`. -/
def Net.inRate (S : Net d) : Rx d → State d → ℝ
  | .inl i, n => if 0 < n i then S.k i else 0
  | .inr (.inl i), n => (n i : ℝ) + 1
  | .inr (.inr (.inl i)), n => S.c i i * ((n i : ℝ) + 2) * ((n i : ℝ) + 1)
  | .inr (.inr (.inr (i, j))), n => if i < j then S.c i j * ((n i : ℝ) + 1) * ((n j : ℝ) + 1) else 0

/-- The candidate for the state before the reaction, if the state after it is `n`. Every transition to `n` by this
reaction with positive rate starts there. -/
def source : Rx d → State d → State d
  | .inl i, n => n - e i
  | .inr (.inl i), n => n + e i
  | .inr (.inr (.inl i)), n => n + e i + e i
  | .inr (.inr (.inr (i, j))), n => n + e i + e j

/-- The generator `L` of the chain. -/
def Net.gen (S : Net d) (f : State d → ℝ) (n : State d) : ℝ :=
  ∑ ρ, S.rate ρ n * (f (target ρ n) - f n)

theorem e_self (i : Fin d) : (e i : State d) i = 1 := by simp [e]

theorem e_of_ne {i j : Fin d} (h : j ≠ i) : (e i : State d) j = 0 := by simp [e, h]

theorem count_add (m n : State d) : count (m + n) = count m + count n := by
  simp [count, sum_add_distrib]

theorem count_e (i : Fin d) : count (e i : State d) = 1 := by simp [count, e]

theorem le_count (n : State d) (i : Fin d) : n i ≤ count n :=
  single_le_sum (f := fun i => n i) (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem count_mono {m n : State d} (h : m ≤ n) : count m ≤ count n := sum_le_sum fun i _ => h i

theorem sub_add_e {n : State d} {i : Fin d} (h : 0 < n i) : n - e i + e i = n := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [e_self]; omega
  · simp [e_of_ne hj]

theorem add_sub_e (n : State d) (i : Fin d) : n + e i - e i = n := by
  funext j; simp

theorem count_sub_e {n : State d} {i : Fin d} (h : 0 < n i) : count (n - e i) + 1 = count n := by
  conv_rhs => rw [← sub_add_e h, count_add, count_e]

theorem Net.exitRate_eq (S : Net d) (n : State d) : S.exitRate n = ∑ ρ, S.rate ρ n := by
  simp only [Net.exitRate, Net.pairRate, Fintype.sum_sum_type, Fintype.sum_prod_type, Net.rate,
    sum_add_distrib]
  ring

theorem Net.inflow_eq (S : Net d) (p : State d → ℝ) (n : State d) :
    S.inflow p n = ∑ ρ, S.inRate ρ n * p (source ρ n) := by
  simp only [Net.inflow, Fintype.sum_sum_type, Fintype.sum_prod_type, Net.inRate, source,
    sum_add_distrib, ite_mul, zero_mul]
  ring

theorem mul_pred_nonneg (n : ℕ) : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by
  rcases n with _ | n
  · simp
  · push_cast; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem Net.rate_nonneg (S : Net d) (ρ : Rx d) (n : State d) : 0 ≤ S.rate ρ n := by
  rcases ρ with i | i | i | ⟨i, j⟩
  · exact (S.k_pos i).le
  · exact Nat.cast_nonneg _
  · simp only [Net.rate, mul_assoc]
    exact mul_nonneg (S.c_nonneg i i) (mul_pred_nonneg _)
  · simp only [Net.rate]
    split_ifs
    · have := S.c_nonneg i j; positivity
    · exact le_rfl

/-- A reaction with positive rate leads to `n` only from `source ρ n`. -/
theorem Net.eq_source (S : Net d) (ρ : Rx d) {m n : State d} (h : target ρ m = n)
    (hr : S.rate ρ m ≠ 0) : m = source ρ n := by
  rcases ρ with i | i | i | ⟨i, j⟩ <;> simp only [target, source, Net.rate] at h hr ⊢
  · rw [← h, add_sub_e]
  · have h0 : 0 < m i := Nat.pos_of_ne_zero fun h => hr (by simp [h])
    rw [← h, sub_add_e h0]
  · have h0 : 2 ≤ m i := by
      by_contra h2
      have h3 : m i = 0 ∨ m i = 1 := by omega
      rcases h3 with h3 | h3 <;> simp [h3] at hr
    have h2 : 0 < (m - e i) i := by simp [e_self]; omega
    rw [← h, sub_add_e h2, sub_add_e (by omega)]
  · split_ifs at hr with hij
    · have h0 : 0 < m i := Nat.pos_of_ne_zero fun h => hr (by simp [h])
      have h0' : 0 < m j := Nat.pos_of_ne_zero fun h => hr (by simp [h])
      have h2 : 0 < (m - e i) j := by simpa [e_of_ne hij.ne'] using h0'
      rw [add_right_comm, ← h, sub_add_e h2, sub_add_e h0]
    · exact absurd rfl hr

/-- `inRate` is the rate in the state `source ρ n`, if the reaction leads from there to `n`. -/
theorem Net.rate_source (S : Net d) (ρ : Rx d) {n : State d} (h : target ρ (source ρ n) = n) :
    S.rate ρ (source ρ n) = S.inRate ρ n := by
  rcases ρ with i | i | i | ⟨i, j⟩ <;> simp only [target, source, Net.rate, Net.inRate] at h ⊢
  · have h0 : 0 < n i := by rw [← h]; simp [e_self]
    simp [h0]
  · simp [e_self]
  · simp only [Pi.add_apply, e_self]; push_cast; ring
  · split_ifs with hij
    · simp [e_self, e_of_ne hij.ne, e_of_ne hij.ne']
    · rfl

/-- `inRate` vanishes if the reaction does not lead from `source ρ n` to `n`. This happens only for a
birth of a species that is absent from `n`. -/
theorem Net.inRate_eq_zero (S : Net d) (ρ : Rx d) {n : State d} (h : target ρ (source ρ n) ≠ n) :
    S.inRate ρ n = 0 := by
  rcases ρ with i | i | i | ⟨i, j⟩ <;> simp only [target, source, Net.inRate] at h ⊢
  · split_ifs with h0
    · exact absurd (sub_add_e h0) h
    · rfl
  · exact absurd (add_sub_e n i) h
  · exact absurd (by rw [add_sub_e, add_sub_e]) h
  · exact absurd (by rw [add_right_comm, add_sub_e, add_sub_e]) h

/-- The reversal of one reaction. It turns the flow out of the states into the flow into them. -/
theorem Net.rate_ite (S : Net d) (ρ : Rx d) (m n : State d) :
    (if target ρ m = n then S.rate ρ m else 0) = if m = source ρ n then S.inRate ρ n else 0 := by
  by_cases h : m = source ρ n
  · by_cases h1 : target ρ m = n
    · simp only [h1, ite_true]
      subst h
      simp only [ite_true, S.rate_source ρ h1]
    · subst h
      simp only [h1, ite_true, ite_false, S.inRate_eq_zero ρ h1]
  · simp only [h, ite_false]
    split_ifs with h1
    · by_contra h2
      exact h (S.eq_source ρ h1 h2)
    · rfl

/-- The states with at most `M` molecules, a finite set. -/
def box (d M : ℕ) : Finset (State d) :=
  (Fintype.piFinset fun _ : Fin d => range (M + 1)).filter fun n => count n ≤ M

theorem mem_box {M : ℕ} {n : State d} : n ∈ box d M ↔ count n ≤ M := by
  simp only [box, mem_filter, Fintype.mem_piFinset, mem_range, and_iff_right_iff_imp]
  exact fun h i => Nat.lt_succ_of_le ((le_count n i).trans h)

/-- The flow through one reaction, seen from its targets, for a test function that vanishes outside a
finite set. -/
theorem Net.hasSum_target (S : Net d) (ρ : Rx d) (p f : State d → ℝ) (F : Finset (State d))
    (hf : ∀ n ∉ F, f n = 0) :
    HasSum (fun m => p m * (S.rate ρ m * f (target ρ m)))
      (∑ n ∈ F, S.inRate ρ n * p (source ρ n) * f n) := by
  have h : ∀ m, p m * (S.rate ρ m * f (target ρ m))
      = ∑ n ∈ F, if m = source ρ n then S.inRate ρ n * p (source ρ n) * f n else 0 := by
    intro m
    have h1 : ∀ n ∈ F, (if m = source ρ n then S.inRate ρ n * p (source ρ n) * f n else 0)
        = if target ρ m = n then S.rate ρ m * p m * f n else 0 := by
      intro n _
      have h2 := S.rate_ite ρ m n
      by_cases h3 : m = source ρ n
      · simp only [h3, ite_true] at h2 ⊢
        rw [← h2]; split_ifs <;> ring
      · simp only [h3, ite_false] at h2 ⊢
        split_ifs at h2 ⊢ with h4
        · rw [h2]; ring
        · rfl
    rw [sum_congr rfl h1, sum_ite_eq]
    split_ifs with h2
    · ring
    · rw [hf _ h2]; ring
  simp_rw [h]
  exact hasSum_sum fun n _ => hasSum_ite_eq _ _

/-- The stationary identity `E[L f(N)] = 0` for functions that vanish outside a finite set. -/
theorem IsStationary.hasSum_gen {S : Net d} {p : State d → ℝ} (hp : IsStationary S p)
    (f : State d → ℝ) (F : Finset (State d)) (hf : ∀ n ∉ F, f n = 0) :
    HasSum (fun n => p n * S.gen f n) 0 := by
  have h1 : HasSum (fun n => ∑ ρ, p n * (S.rate ρ n * f (target ρ n)))
      (∑ ρ, ∑ n ∈ F, S.inRate ρ n * p (source ρ n) * f n) :=
    hasSum_sum fun ρ _ => S.hasSum_target ρ p f F hf
  have h2 : HasSum (fun n => S.exitRate n * p n * f n) (∑ n ∈ F, S.exitRate n * p n * f n) :=
    hasSum_sum_of_ne_finset_zero fun n hn => by rw [hf n hn, mul_zero]
  have h3 : ∑ ρ, ∑ n ∈ F, S.inRate ρ n * p (source ρ n) * f n
      = ∑ n ∈ F, S.exitRate n * p n * f n := by
    rw [sum_comm]
    exact sum_congr rfl fun n _ => by rw [hp.balance n, S.inflow_eq, sum_mul]
  have h4 := h1.sub h2
  rw [h3, sub_self] at h4
  convert h4 using 1
  funext n
  simp only [Net.gen, S.exitRate_eq, mul_sub, sum_sub_distrib, mul_sum, sum_mul]
  congr 1
  exact sum_congr rfl fun ρ _ => by ring

end OneSelfAnnihilationLoopTurnsSquareRootRate
