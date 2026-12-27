/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OneSelfAnnihilationLoopTurnsSquareRootRate.FiniteChain
public import OneSelfAnnihilationLoopTurnsSquareRootRate.Reactions
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Compactness.Compact

/-!
# Existence of a stationary law

The chain in which births stop at `M` molecules lives on a finite set and has a stationary law `P M`. Its
mean total copy number is at most `K` for every `M`, so no mass is lost along an ultrafilter limit
`M → ∞`, and the limit is a stationary law of the full chain (`exists_isStationary`).
-/

@[expose] public section

open Finset Filter Topology

namespace OneSelfAnnihilationLoopTurnsSquareRootRate

variable {d : ℕ}

/-- The rates of the chain in which births stop as soon as there are `M` molecules. -/
def Net.cutRate (S : Net d) (M : ℕ) : Rx d → State d → ℝ
  | .inl i, n => if count n < M then S.k i else 0
  | .inr ρ, n => S.rate (.inr ρ) n

theorem Net.cutRate_nonneg (S : Net d) (M : ℕ) (ρ : Rx d) (n : State d) : 0 ≤ S.cutRate M ρ n := by
  rcases ρ with i | ρ
  · simp only [Net.cutRate]; split_ifs
    · exact (S.k_pos i).le
    · exact le_rfl
  · exact S.rate_nonneg _ _

theorem target_inr_le (ρ : Fin d ⊕ Fin d ⊕ (Fin d × Fin d)) (n : State d) :
    target (.inr ρ) n ≤ n := by
  rcases ρ with i | i | ⟨i, j⟩ <;> intro l <;> simp only [target, Pi.sub_apply] <;> omega

theorem Net.cutRate_target (S : Net d) {M : ℕ} (ρ : Rx d) {n : State d} (hn : n ∈ box d M)
    (h : S.cutRate M ρ n ≠ 0) : target ρ n ∈ box d M := by
  rw [mem_box] at hn ⊢
  rcases ρ with i | ρ
  · simp only [Net.cutRate] at h
    split_ifs at h with h1
    · simp only [target, count_add, count_e]; omega
    · exact absurd rfl h
  · exact (count_mono (target_inr_le ρ n)).trans hn

/-- The stationary law of the chain in which births stop at `M` molecules. -/
theorem Net.exists_cut (S : Net d) (M : ℕ) :
    ∃ P : State d → ℝ, (∀ n, 0 ≤ P n) ∧ (∀ n ∉ box d M, P n = 0) ∧ ∑ n ∈ box d M, P n = 1 ∧
      ∀ f : State d → ℝ,
        ∑ n ∈ box d M, P n * ∑ ρ, S.cutRate M ρ n * (f (target ρ n) - f n) = 0 := by
  have hne : Nonempty (box d M) := ⟨⟨0, by simp [mem_box, count]⟩⟩
  obtain ⟨p, hp0, hp1, hp⟩ := exists_finite_stationary
    (fun a b : box d M => ∑ ρ, if target ρ a.1 = b.1 then S.cutRate M ρ a.1 else 0)
    (fun a b => sum_nonneg fun ρ _ => by
      split_ifs
      · exact S.cutRate_nonneg M ρ _
      · exact le_rfl)
  let P : State d → ℝ := fun n => if h : n ∈ box d M then p ⟨n, h⟩ else 0
  have hP : ∀ a : box d M, P a.1 = p a := fun a => by simp [P]
  refine ⟨P, fun n => ?_, fun n hn => by simp [P, hn], ?_, fun f => ?_⟩
  · simp only [P]; split_ifs
    · exact hp0 _
    · exact le_rfl
  · rw [← hp1, ← sum_coe_sort]
    exact sum_congr rfl fun a _ => hP a
  · rw [← sum_coe_sort, ← hp fun a => f a.1]
    refine sum_congr rfl fun a _ => ?_
    rw [hP]
    congr 1
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun ρ _ => ?_
    by_cases h : S.cutRate M ρ a.1 = 0
    · simp [h]
    · have h1 := S.cutRate_target ρ a.2 h
      rw [sum_eq_single (⟨target ρ a.1, h1⟩ : box d M)]
      · simp
      · intro b _ hb
        have h2 : target ρ a.1 ≠ b.1 := fun h => hb (Subtype.ext h.symm)
        simp [h2]
      · exact fun h => absurd (mem_univ _) h

/-- A reaction other than a birth does not raise the total copy number, and a dilution lowers it by one.
This is the reason for the bound `K` on the mean total copy number. -/
theorem Net.cut_count_le (S : Net d) (M : ℕ) (n : State d) :
    ∑ ρ, S.cutRate M ρ n * ((count (target ρ n) : ℝ) - count n) ≤ S.K - count n := by
  have h1 : ∀ i, S.cutRate M (.inl i) n * ((count (target (.inl i) n) : ℝ) - count n) ≤ S.k i := by
    intro i
    simp only [Net.cutRate, target, count_add, count_e]
    push_cast
    split_ifs
    · linarith
    · simpa using (S.k_pos i).le
  have h2 : ∀ i, S.cutRate M (.inr (.inl i)) n * ((count (target (.inr (.inl i)) n) : ℝ) - count n)
      = -(n i : ℝ) := by
    intro i
    simp only [Net.cutRate, Net.rate, target]
    rcases Nat.eq_zero_or_pos (n i) with h | h
    · simp [h]
    · have h3 : (count n : ℝ) = count (n - e i) + 1 := by exact_mod_cast (count_sub_e h).symm
      rw [h3]; ring
  have h3 : ∀ ρ, S.cutRate M (.inr (.inr ρ)) n
      * ((count (target (.inr (.inr ρ)) n) : ℝ) - count n) ≤ 0 := fun ρ =>
    mul_nonpos_of_nonneg_of_nonpos (S.cutRate_nonneg M _ _)
      (sub_nonpos.2 (by exact_mod_cast count_mono (target_inr_le (.inr ρ) n)))
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h4 : ∑ i, -(n i : ℝ) = -(count n : ℝ) := by simp [count]
  have h5 := sum_le_sum fun i (_ : i ∈ univ) => h1 i
  have h6 := sum_nonpos fun ρ (_ : ρ ∈ univ) => h3 ρ
  rw [sum_congr rfl fun i _ => h2 i, h4]
  simp only [Net.K]
  linarith

/-- Every network has a stationary law. -/
theorem exists_isStationary (S : Net d) : ∃ p : State d → ℝ, IsStationary S p := by
  choose P hP0 hPbox hP1 hPf using S.exists_cut
  have hmean : ∀ M, ∑ n ∈ box d M, P M n * (count n : ℝ) ≤ S.K := by
    intro M
    have h1 := hPf M fun n => (count n : ℝ)
    have h2 : ∑ n ∈ box d M, P M n * ∑ ρ, S.cutRate M ρ n * ((count (target ρ n) : ℝ) - count n)
        ≤ ∑ n ∈ box d M, P M n * (S.K - count n) :=
      sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (S.cut_count_le M n) (hP0 M n)
    rw [h1] at h2
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hP1, one_mul] at h2
    linarith
  have hPle : ∀ M n, P M n ≤ 1 := by
    intro M n
    by_cases h : n ∈ box d M
    · rw [← hP1 M]; exact single_le_sum (fun m _ => hP0 M m) h
    · rw [hPbox M n h]; exact zero_le_one
  have hsub : ∀ M (F : Finset (State d)), ∑ n ∈ F, P M n ≤ 1 := by
    intro M F
    calc ∑ n ∈ F, P M n = ∑ n ∈ F ∩ box d M, P M n := by
          refine (sum_subset inter_subset_left fun n hn h => hPbox M n fun h1 => h ?_).symm
          exact mem_inter.2 ⟨hn, h1⟩
      _ ≤ ∑ n ∈ box d M, P M n := sum_le_sum_of_subset_of_nonneg inter_subset_right
          fun n _ _ => hP0 M n
      _ = 1 := hP1 M
  -- the limit along an ultrafilter
  have hcomp : IsCompact (Set.pi Set.univ fun _ : State d => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  let U : Ultrafilter ℕ := hyperfilter ℕ
  obtain ⟨p, -, hp⟩ := hcomp.ultrafilter_le_nhds (U.map P) (by
    rw [le_principal_iff]
    exact Ultrafilter.mem_map.2 (Filter.univ_mem' fun M => fun n _ => ⟨hP0 M n, hPle M n⟩))
  have hlim : ∀ n, Tendsto (fun M => P M n) U (𝓝 (p n)) := fun n =>
    (tendsto_pi_nhds.1 (show Tendsto P U (𝓝 p) from hp)) n
  have hev : ∀ N : ℕ, ∀ᶠ M in (U : Filter ℕ), N ≤ M := fun N =>
    Nat.hyperfilter_le_atTop (eventually_ge_atTop N)
  have hp0 : ∀ n, 0 ≤ p n := fun n => ge_of_tendsto' (hlim n) fun M => hP0 M n
  have hsum_le : ∀ F : Finset (State d), ∑ n ∈ F, p n ≤ 1 := fun F =>
    le_of_tendsto' (tendsto_finsetSum F fun n _ => hlim n) fun M => hsub M F
  have hsummable : Summable p := summable_of_sum_le hp0 hsum_le
  have htail : ∀ R : ℕ, 1 - S.K / (R + 1) ≤ ∑ n ∈ box d R, p n := by
    intro R
    refine ge_of_tendsto (tendsto_finsetSum _ fun n _ => hlim n) ((hev R).mono fun M hM => ?_)
    have hbox : box d R ⊆ box d M := fun n hn => mem_box.2 ((mem_box.1 hn).trans hM)
    have hR : (0 : ℝ) < R + 1 := by positivity
    have h1 := sum_sdiff (f := P M) hbox
    have h2 : (∑ n ∈ box d M \ box d R, P M n) * (R + 1) ≤ S.K := by
      calc (∑ n ∈ box d M \ box d R, P M n) * (R + 1)
          ≤ ∑ n ∈ box d M \ box d R, P M n * (count n : ℝ) := by
            rw [sum_mul]
            refine sum_le_sum fun n hn => mul_le_mul_of_nonneg_left ?_ (hP0 M n)
            have := (mem_sdiff.1 hn).2
            rw [mem_box, not_le] at this
            exact_mod_cast this
        _ ≤ ∑ n ∈ box d M, P M n * (count n : ℝ) :=
            sum_le_sum_of_subset_of_nonneg sdiff_subset fun n _ _ =>
              mul_nonneg (hP0 M n) (Nat.cast_nonneg _)
        _ ≤ S.K := hmean M
    rw [hP1 M] at h1
    rw [← le_div_iff₀ hR] at h2
    linarith
  refine ⟨p, hp0, ?_, fun n => ?_⟩
  · have hge : 1 ≤ ∑' n, p n := by
      have h1 : Tendsto (fun R : ℕ => 1 - S.K / ((R : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat S.K |>.comp
          (tendsto_add_atTop_nat 1) |>.congr fun R => by simp)
      rw [sub_zero] at h1
      exact le_of_tendsto' h1 fun R => (htail R).trans (hsummable.sum_le_tsum _ fun n _ => hp0 n)
    have h2 := hsummable.hasSum
    rwa [le_antisymm (hsummable.tsum_le_of_sum_le hsum_le) hge] at h2
  · -- the balance equation at `n` holds for `P M` as soon as `M` exceeds the count of `n`
    have hbal : ∀ M, count n < M → S.exitRate n * P M n = S.inflow (P M) n := by
      intro M hM
      have hn : n ∈ box d M := mem_box.2 hM.le
      have hcut : ∀ ρ, S.cutRate M ρ n = S.rate ρ n := by
        rintro (i | ρ)
        · simp [Net.cutRate, Net.rate, hM]
        · rfl
      have h1 := hPf M fun m => if m = n then 1 else 0
      simp only [mul_sub, sum_sub_distrib, mul_sum] at h1
      rw [sub_eq_zero] at h1
      have h2 : ∑ m ∈ box d M, ∑ ρ, P M m * (S.cutRate M ρ m * if m = n then 1 else 0)
          = S.exitRate n * P M n := by
        rw [sum_eq_single_of_mem n hn fun m _ hm => by simp [hm]]
        simp only [ite_true, mul_one, hcut, ← mul_sum, S.exitRate_eq]
        ring
      have h3 : ∑ m ∈ box d M, ∑ ρ, P M m * (S.cutRate M ρ m * if target ρ m = n then 1 else 0)
          = S.inflow (P M) n := by
        rw [sum_comm, S.inflow_eq]
        refine sum_congr rfl fun ρ _ => ?_
        have h4 : ∀ m ∈ box d M, P M m * (S.cutRate M ρ m * if target ρ m = n then 1 else 0)
            = if m = source ρ n then S.inRate ρ n * P M (source ρ n) else 0 := by
          intro m _
          have h5 : (S.cutRate M ρ m * if target ρ m = n then 1 else 0)
              = if target ρ m = n then S.rate ρ m else 0 := by
            rcases ρ with i | ρ
            · split_ifs with h6
              · have h7 : count m < M := by
                  have := congrArg count h6
                  simp only [target, count_add, count_e] at this
                  omega
                simp [Net.cutRate, Net.rate, h7]
              · ring
            · simp [Net.cutRate]
          rw [h5, S.rate_ite]
          split_ifs with h6
          · rw [h6]; ring
          · ring
        rw [sum_congr rfl h4, sum_ite_eq']
        split_ifs with h5
        · rfl
        · rw [hPbox M _ h5, mul_zero]
      rw [← h2, ← h1, h3]
    have h1 : Tendsto (fun M => S.exitRate n * P M n) U (𝓝 (S.exitRate n * p n)) :=
      (hlim n).const_mul _
    have h2 : Tendsto (fun M => S.inflow (P M) n) U (𝓝 (S.inflow p n)) := by
      simp only [S.inflow_eq]
      exact tendsto_finsetSum _ fun ρ _ => (hlim _).const_mul _
    exact tendsto_nhds_unique (h1.congr' ((hev (count n + 1)).mono fun M hM => hbal M hM)) h2

end OneSelfAnnihilationLoopTurnsSquareRootRate
