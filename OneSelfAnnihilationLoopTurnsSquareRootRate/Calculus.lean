/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OneSelfAnnihilationLoopTurnsSquareRootRate.Existence
public import OneSelfAnnihilationLoopTurnsSquareRootRate.Moments
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp

/-!
# All moments of a stationary law, and the stationary identity

`Tame f` says that `f` grows at most exponentially in the total copy number. Under a stationary law
`P(T = m) ≤ K ^ m / m!`, so every tame function has a finite mean `Ex p f`. The stationary identity `E[L f(N)] = 0` holds for every tame `f` (`IsStationary.Ex_gen`).
-/

@[expose] public section

open Finset

namespace OneSelfAnnihilationLoopTurnsSquareRootRate

variable {d : ℕ}

/-! ## Functions of at most exponential growth -/

/-- `|f n| ≤ C * R ^ T(n)` for some `C ≥ 0` and `R ≥ 1`, where `T(n)` is the total copy number. -/
def Tame (f : State d → ℝ) : Prop :=
  ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ n, |f n| ≤ C * R ^ count n

theorem Tame.const (a : ℝ) : Tame fun _ : State d => a :=
  ⟨|a|, 1, abs_nonneg a, le_rfl, fun n => by simp⟩

theorem Tame.mono {f g : State d → ℝ} (hg : Tame g) (h : ∀ n, |f n| ≤ |g n|) : Tame f := by
  obtain ⟨C, R, hC, hR, hb⟩ := hg
  exact ⟨C, R, hC, hR, fun n => (h n).trans (hb n)⟩

theorem Tame.add {f g : State d → ℝ} (hf : Tame f) (hg : Tame g) : Tame fun n => f n + g n := by
  obtain ⟨C, R, hC, hR, hb⟩ := hf
  obtain ⟨C', R', hC', hR', hb'⟩ := hg
  refine ⟨C + C', R * R', by positivity, one_le_mul_of_one_le_of_one_le hR hR', fun n => ?_⟩
  have h1 : (1 : ℝ) ≤ R ^ count n := one_le_pow₀ hR
  have h2 : (1 : ℝ) ≤ R' ^ count n := one_le_pow₀ hR'
  have h3 := (abs_add_le (f n) (g n)).trans (add_le_add (hb n) (hb' n))
  rw [mul_pow]
  have h4 : C * R ^ count n ≤ C * (R ^ count n * R' ^ count n) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) h2) hC
  have h5 : C' * R' ^ count n ≤ C' * (R ^ count n * R' ^ count n) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) h1) hC'
  linarith

theorem Tame.mul {f g : State d → ℝ} (hf : Tame f) (hg : Tame g) : Tame fun n => f n * g n := by
  obtain ⟨C, R, hC, hR, hb⟩ := hf
  obtain ⟨C', R', hC', hR', hb'⟩ := hg
  refine ⟨C * C', R * R', by positivity, one_le_mul_of_one_le_of_one_le hR hR', fun n => ?_⟩
  rw [abs_mul, mul_pow]
  calc |f n| * |g n| ≤ (C * R ^ count n) * (C' * R' ^ count n) :=
        mul_le_mul (hb n) (hb' n) (abs_nonneg _) (by positivity)
    _ = C * C' * (R ^ count n * R' ^ count n) := by ring

theorem Tame.neg {f : State d → ℝ} (hf : Tame f) : Tame fun n => -f n :=
  hf.mono fun n => by rw [abs_neg]

theorem Tame.sub {f g : State d → ℝ} (hf : Tame f) (hg : Tame g) : Tame fun n => f n - g n := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Tame.div_const {f : State d → ℝ} (hf : Tame f) (a : ℝ) : Tame fun n => f n / a := by
  simpa only [div_eq_mul_inv] using hf.mul (Tame.const a⁻¹)

theorem Tame.abs {f : State d → ℝ} (hf : Tame f) : Tame fun n => |f n| :=
  hf.mono fun n => by rw [abs_abs]

theorem Tame.pow {f : State d → ℝ} (hf : Tame f) (m : ℕ) : Tame fun n => f n ^ m := by
  induction m with
  | zero => simpa using Tame.const (1 : ℝ)
  | succ m ih => simpa only [pow_succ] using ih.mul hf

theorem Tame.sum {ι : Type} (s : Finset ι) {f : ι → State d → ℝ} (hf : ∀ i, Tame (f i)) :
    Tame fun n => ∑ i ∈ s, f i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Tame.const (0 : ℝ)
  | insert i s hi ih => simpa only [sum_insert hi] using (hf i).add ih

theorem Tame.total : Tame fun n : State d => (count n : ℝ) :=
  ⟨1, 2, zero_le_one, one_le_two, fun n => by
    rw [abs_of_nonneg (Nat.cast_nonneg _), one_mul]
    have h := (Nat.lt_two_pow_self (n := count n)).le
    show (count n : ℝ) ≤ 2 ^ count n
    exact_mod_cast h⟩

theorem Tame.coord (i : Fin d) : Tame fun n : State d => (n i : ℝ) :=
  Tame.total.mono fun n => by
    rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast le_count n i

theorem Tame.ite {f g : State d → ℝ} (P : State d → Prop) [DecidablePred P] (hf : Tame f)
    (hg : Tame g) : Tame fun n => if P n then f n else g n :=
  (hf.abs.add hg.abs).mono fun n => by
    have h1 := abs_nonneg (f n)
    have h2 := abs_nonneg (g n)
    rw [abs_of_nonneg (add_nonneg h1 h2)]
    split_ifs <;> linarith

theorem Tame.ite_prop {f g : State d → ℝ} (P : Prop) [Decidable P] (hf : Tame f)
    (hg : Tame g) : Tame fun n => if P then f n else g n := by
  split_ifs
  exacts [hf, hg]

theorem Tame.max {f g : State d → ℝ} (hf : Tame f) (hg : Tame g) : Tame fun n => max (f n) (g n) :=
  (hf.abs.add hg.abs).mono fun n => by
    have h1 := abs_nonneg (f n)
    have h2 := abs_nonneg (g n)
    rw [abs_of_nonneg (add_nonneg h1 h2)]
    rcases max_cases (f n) (g n) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

theorem Tame.min {f g : State d → ℝ} (hf : Tame f) (hg : Tame g) : Tame fun n => min (f n) (g n) :=
  (hf.abs.add hg.abs).mono fun n => by
    have h1 := abs_nonneg (f n)
    have h2 := abs_nonneg (g n)
    rw [abs_of_nonneg (add_nonneg h1 h2)]
    rcases min_cases (f n) (g n) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

-- With these rules `aesop` proves that a function built from coordinates and constants by the operations
-- above is tame.
attribute [aesop safe apply] Tame.const Tame.coord Tame.total Tame.add Tame.sub Tame.mul Tame.neg
  Tame.div_const Tame.pow Tame.abs Tame.max Tame.min Tame.sum Tame.ite_prop Tame.ite

theorem Net.rate_tame (S : Net d) (ρ : Rx d) : Tame fun n => S.rate ρ n := by
  rcases ρ with i | i | i | ⟨i, j⟩ <;> simp only [Net.rate] <;> aesop

theorem Net.pairRate_tame (S : Net d) : Tame S.pairRate := by
  show Tame fun n => S.pairRate n
  unfold Net.pairRate; aesop

theorem count_target_le (ρ : Rx d) (n : State d) : count (target ρ n) ≤ count n + 1 := by
  rcases ρ with i | ρ
  · simp only [target, count_add, count_e, le_refl]
  · refine (count_mono ?_).trans (Nat.le_succ _)
    rcases ρ with i | i | ⟨i, j⟩ <;> intro l <;> simp only [target, Pi.sub_apply] <;> omega

theorem Tame.comp_target {f : State d → ℝ} (hf : Tame f) (ρ : Rx d) :
    Tame fun n => f (target ρ n) := by
  obtain ⟨C, R, hC, hR, hb⟩ := hf
  refine ⟨C * R, R, by positivity, hR, fun n => (hb _).trans ?_⟩
  calc C * R ^ count (target ρ n) ≤ C * R ^ (count n + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (count_target_le ρ n)) hC
    _ = C * R * R ^ count n := by ring

theorem Net.gen_tame (S : Net d) {f : State d → ℝ} (hf : Tame f) : Tame (S.gen f) :=
  Tame.sum _ fun ρ => (S.rate_tame ρ).mul ((hf.comp_target ρ).sub hf)

/-! ## The levels of a stationary law -/

/-- The probability of the level `T = m`. -/
def level (p : State d → ℝ) (m : ℕ) : ℝ := ∑ n ∈ box d m with count n = m, p n

theorem hasSum_level (p : State d → ℝ) (m : ℕ) :
    HasSum (fun n => if count n = m then p n else 0) (level p m) := by
  have h : level p m = ∑ n ∈ box d m, if count n = m then p n else 0 := by
    rw [level, sum_filter]
  rw [h]
  refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
  rw [mem_box] at hn
  simp only [ite_eq_right_iff]
  omega

/-- The flow from the level `m + 1` down by dilution alone is at most the flow up from the level `m`. This
takes the place of the comparison with a Poisson variable in Section 1 of the written proof. -/
theorem IsStationary.level_succ_le {S : Net d} {p : State d → ℝ} (hp : IsStationary S p) (m : ℕ) :
    ((m : ℝ) + 1) * level p (m + 1) ≤ S.K * level p m := by
  let f : State d → ℝ := fun n => if count n ≤ m then 1 else 0
  have h1 := hp.hasSum_gen f (box d m) fun n hn => by
    rw [mem_box] at hn; simp [f, hn]
  have h2 := ((hasSum_level p (m + 1)).mul_left ((m : ℝ) + 1)).sub ((hasSum_level p m).mul_left S.K)
  have h3 := hasSum_le (fun n => ?_) h2 h1
  · linarith
  have hr : ∀ ρ : Fin d ⊕ (Fin d × Fin d),
      0 ≤ S.rate (.inr (.inr ρ)) n * (f (target (.inr (.inr ρ)) n) - f n) := by
    intro ρ
    refine mul_nonneg (S.rate_nonneg _ _) ?_
    have := count_mono (target_inr_le (.inr ρ) n)
    simp only [f]
    split_ifs <;> first | omega | norm_num
  have hd : ∀ i, (if count n = m + 1 then (n i : ℝ) else 0)
      ≤ S.rate (.inr (.inl i)) n * (f (target (.inr (.inl i)) n) - f n) := by
    intro i
    rcases Nat.eq_zero_or_pos (n i) with h | h
    · simp [Net.rate, h]
    have h1 := count_sub_e h
    simp only [Net.rate, target, f]
    have h0 : (0 : ℝ) ≤ n i := Nat.cast_nonneg _
    split_ifs <;> first | omega | simp
  have hb : ∀ i, (if count n = m then -S.k i else 0)
      ≤ S.rate (.inl i) n * (f (target (.inl i) n) - f n) := by
    intro i
    have h0 := (S.k_pos i).le
    simp only [Net.rate, target, f, count_add, count_e]
    split_ifs <;> first | omega | simp
  have hr' := sum_nonneg fun ρ (_ : ρ ∈ univ) => hr ρ
  have hd' := sum_le_sum fun i (_ : i ∈ univ) => hd i
  have hb' := sum_le_sum fun i (_ : i ∈ univ) => hb i
  have h4 : (if count n = m + 1 then (m : ℝ) + 1 else 0) - (if count n = m then S.K else 0)
      ≤ S.gen f n := by
    simp only [Net.gen]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h5 : (if count n = m + 1 then (m : ℝ) + 1 else 0)
        = ∑ i, if count n = m + 1 then (n i : ℝ) else 0 := by
      split_ifs with h
      · have : ((count n : ℕ) : ℝ) = (m : ℝ) + 1 := by rw [h]; push_cast; ring
        rw [← this]; simp [count]
      · simp
    have h6 : -(if count n = m then S.K else 0) = ∑ i, if count n = m then -S.k i else 0 := by
      split_ifs <;> simp [Net.K]
    rw [h5]; linarith
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h4 (hp.nonneg n))
  split_ifs <;> ring

theorem Net.K_nonneg (S : Net d) : 0 ≤ S.K := sum_nonneg fun i _ => (S.k_pos i).le

theorem IsStationary.level_le {S : Net d} {p : State d → ℝ} (hp : IsStationary S p) (m : ℕ) :
    level p m ≤ S.K ^ m / m.factorial := by
  induction m with
  | zero =>
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    refine hasSum_le (fun n => ?_) (hasSum_level p 0) hp.sum_one
    split_ifs
    · exact le_rfl
    · exact hp.nonneg n
  | succ m ih =>
    have h1 := hp.level_succ_le m
    have h2 := mul_le_mul_of_nonneg_left ih S.K_nonneg
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hf : ((m + 1).factorial : ℝ) = (m + 1) * m.factorial := by
      push_cast [Nat.factorial_succ]; ring
    have hf0 : (0 : ℝ) < m.factorial := by positivity
    rw [hf, le_div_iff₀ (by positivity)]
    calc level p (m + 1) * ((m + 1) * m.factorial)
        = ((m : ℝ) + 1) * level p (m + 1) * m.factorial := by ring
      _ ≤ S.K * (S.K ^ m / m.factorial) * m.factorial :=
          mul_le_mul_of_nonneg_right (h1.trans h2) hf0.le
      _ = S.K ^ (m + 1) := by field_simp; ring

theorem IsStationary.summable_pow {S : Net d} {p : State d → ℝ} (hp : IsStationary S p) {R : ℝ}
    (hR : 0 ≤ R) : Summable fun n => R ^ count n * p n := by
  refine summable_of_sum_le (fun n => mul_nonneg (by positivity) (hp.nonneg n))
    (c := Real.exp (R * S.K)) fun F => ?_
  obtain ⟨M, hM⟩ : ∃ M, F ⊆ box d M :=
    ⟨F.sup count, fun n hn => mem_box.2 (le_sup (f := count) hn)⟩
  calc ∑ n ∈ F, R ^ count n * p n ≤ ∑ n ∈ box d M, R ^ count n * p n :=
        sum_le_sum_of_subset_of_nonneg hM fun n _ _ => mul_nonneg (by positivity) (hp.nonneg n)
    _ = ∑ m ∈ range (M + 1), ∑ n ∈ box d M with count n = m, R ^ count n * p n :=
        (sum_fiberwise_of_maps_to (fun n hn => mem_range.2 (Nat.lt_succ_of_le (mem_box.1 hn))) _).symm
    _ = ∑ m ∈ range (M + 1), R ^ m * level p m := by
        refine sum_congr rfl fun m hm => ?_
        rw [level, mul_sum]
        have hs : {n ∈ box d M | count n = m} = {n ∈ box d m | count n = m} := by
          ext n
          simp only [mem_filter, mem_box, mem_range] at hm ⊢
          omega
        rw [hs]
        exact sum_congr rfl fun n hn => by rw [(mem_filter.1 hn).2]
    _ ≤ ∑ m ∈ range (M + 1), (R * S.K) ^ m / m.factorial := by
        refine sum_le_sum fun m _ => ?_
        rw [mul_pow, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (hp.level_le m) (by positivity)
    _ ≤ Real.exp (R * S.K) := Real.sum_le_exp_of_nonneg (mul_nonneg hR S.K_nonneg) _

theorem IsStationary.summable_tame {S : Net d} {p : State d → ℝ} (hp : IsStationary S p)
    {f : State d → ℝ} (hf : Tame f) : Summable fun n => f n * p n := by
  obtain ⟨C, R, hC, hR, hb⟩ := hf
  refine Summable.of_norm_bounded ((hp.summable_pow (by linarith : 0 ≤ R)).mul_left C) fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp.nonneg n), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb n) (hp.nonneg n)

/-! ## Means -/

/-- The mean of `f` under the weights `p`. -/
noncomputable def Ex (p : State d → ℝ) (f : State d → ℝ) : ℝ := ∑' n, f n * p n

section Means

variable {S : Net d} {p : State d → ℝ} (hp : IsStationary S p)
include hp

theorem IsStationary.hasSum_Ex {f : State d → ℝ} (hf : Tame f) :
    HasSum (fun n => f n * p n) (Ex p f) := (hp.summable_tame hf).hasSum

theorem IsStationary.Ex_const (a : ℝ) : Ex p (fun _ => a) = a := by
  exact (hp.sum_one.mul_left a).tsum_eq.trans (mul_one a)

theorem IsStationary.Ex_add {f g : State d → ℝ} (hf : Tame f) (hg : Tame g) :
    Ex p (fun n => f n + g n) = Ex p f + Ex p g := by
  rw [← ((hp.hasSum_Ex hf).add (hp.hasSum_Ex hg)).tsum_eq]
  exact tsum_congr fun n => by ring

theorem IsStationary.Ex_sub {f g : State d → ℝ} (hf : Tame f) (hg : Tame g) :
    Ex p (fun n => f n - g n) = Ex p f - Ex p g := by
  rw [← ((hp.hasSum_Ex hf).sub (hp.hasSum_Ex hg)).tsum_eq]
  exact tsum_congr fun n => by ring

omit hp in
theorem Ex_const_mul (a : ℝ) (f : State d → ℝ) : Ex p (fun n => a * f n) = a * Ex p f := by
  simp only [Ex, mul_assoc, tsum_mul_left]

omit hp in
theorem Ex_mul_const (a : ℝ) (f : State d → ℝ) : Ex p (fun n => f n * a) = Ex p f * a := by
  rw [mul_comm, ← Ex_const_mul]
  exact tsum_congr fun n => by ring

omit hp in
theorem Ex_div_const (a : ℝ) (f : State d → ℝ) : Ex p (fun n => f n / a) = Ex p f / a := by
  simp only [div_eq_mul_inv, Ex_mul_const]

omit hp in
theorem Ex_neg (f : State d → ℝ) : Ex p (fun n => -f n) = -Ex p f := by
  simp only [Ex, neg_mul, tsum_neg]

theorem IsStationary.Ex_sum {ι : Type} (s : Finset ι) {f : ι → State d → ℝ} (hf : ∀ i, Tame (f i)) :
    Ex p (fun n => ∑ i ∈ s, f i n) = ∑ i ∈ s, Ex p (f i) := by
  rw [← (hasSum_sum fun i _ => hp.hasSum_Ex (hf i)).tsum_eq]
  exact tsum_congr fun n => by rw [sum_mul]

theorem IsStationary.Ex_mono {f g : State d → ℝ} (hf : Tame f) (hg : Tame g) (h : ∀ n, f n ≤ g n) :
    Ex p f ≤ Ex p g :=
  hasSum_le (fun n => mul_le_mul_of_nonneg_right (h n) (hp.nonneg n)) (hp.hasSum_Ex hf)
    (hp.hasSum_Ex hg)

theorem IsStationary.Ex_nonneg {f : State d → ℝ} (h : ∀ n, 0 ≤ f n) : 0 ≤ Ex p f :=
  tsum_nonneg fun n => mul_nonneg (h n) (hp.nonneg n)

/-- Cauchy's inequality for means. -/
theorem IsStationary.Ex_mul_sq_le {f g : State d → ℝ} (hf : Tame f) (hg : Tame g) :
    Ex p (fun n => f n * g n) ^ 2 ≤ Ex p (fun n => f n ^ 2) * Ex p (fun n => g n ^ 2) := by
  have h : ∀ t : ℝ, 0 ≤ Ex p (fun n => g n ^ 2) * (t * t) + (2 * Ex p fun n => f n * g n) * t
      + Ex p (fun n => f n ^ 2) := by
    intro t
    have h1 : 0 ≤ Ex p fun n => (f n + t * g n) ^ 2 := hp.Ex_nonneg fun n => sq_nonneg _
    have h2 : (fun n => (f n + t * g n) ^ 2)
        = fun n => (f n ^ 2 + (2 * t) * (f n * g n)) + (t * t) * g n ^ 2 := by funext n; ring
    rw [h2, hp.Ex_add (by aesop) (by aesop), hp.Ex_add (by aesop) (by aesop), Ex_const_mul,
      Ex_const_mul] at h1
    linarith
  have := discrim_le_zero h
  rw [discrim] at this
  nlinarith

theorem IsStationary.Ex_sq_le {f : State d → ℝ} (hf : Tame f) :
    Ex p f ^ 2 ≤ Ex p (fun n => f n ^ 2) := by
  have h := hp.Ex_mul_sq_le hf (Tame.const 1)
  simpa [hp.Ex_const] using h

end Means

/-! ## The stationary identity -/

/-- The flow through one reaction, seen from its sources and from its targets, for arbitrary weights. -/
theorem Net.hasSum_target_iff (S : Net d) (ρ : Rx d) (w f : State d → ℝ) {a : ℝ} :
    HasSum (fun m => S.rate ρ m * f (target ρ m) * w m) a ↔
      HasSum (fun n => S.inRate ρ n * w (source ρ n) * f n) a := by
  have hback : ∀ n, S.inRate ρ n ≠ 0 → target ρ (source ρ n) = n := fun n h => by
    by_contra h1
    exact h (S.inRate_eq_zero ρ h1)
  have hne : ∀ x : Function.support fun n => S.inRate ρ n * w (source ρ n) * f n,
      S.inRate ρ x.1 ≠ 0 := fun x h => x.2 (by simp [h])
  refine hasSum_iff_hasSum_of_ne_zero_bij (fun x => source ρ x.1) ?_ ?_ ?_
  · intro x y hxy
    rw [Subtype.ext_iff, ← hback _ (hne x), ← hback _ (hne y)]
    exact congrArg (target ρ) hxy
  · intro m hm
    have hr : S.rate ρ m ≠ 0 := fun h => hm (by simp [h])
    have h1 : m = source ρ (target ρ m) := S.eq_source ρ rfl hr
    have h2 : S.rate ρ m = S.inRate ρ (target ρ m) := by
      conv_lhs => rw [h1]
      exact S.rate_source ρ (by rw [← h1])
    refine ⟨⟨target ρ m, ?_⟩, h1.symm⟩
    intro h3
    refine hm ?_
    simp only [← h1, ← h2] at h3
    simp only
    linarith
  · intro x
    simp only [S.rate_source ρ (hback _ (hne x)), hback _ (hne x)]
    ring

/-- **The stationary identity** `E[L f(N)] = 0`, the balance of `f` in Section 1 of the written proof. -/
theorem IsStationary.Ex_gen {S : Net d} {p : State d → ℝ} (hp : IsStationary S p)
    {f : State d → ℝ} (hf : Tame f) : Ex p (S.gen f) = 0 := by
  have h1 : ∀ ρ, HasSum (fun m => S.rate ρ m * f (target ρ m) * p m)
      (Ex p fun m => S.rate ρ m * f (target ρ m)) := fun ρ =>
    hp.hasSum_Ex ((S.rate_tame ρ).mul (hf.comp_target ρ))
  have h2 := hasSum_sum fun ρ (_ : ρ ∈ univ) => (S.hasSum_target_iff ρ p f).1 (h1 ρ)
  have h3 : HasSum (fun n => S.exitRate n * f n * p n)
      (∑ ρ, Ex p fun m => S.rate ρ m * f (target ρ m)) := by
    convert h2 using 1
    funext n
    rw [← sum_mul, ← S.inflow_eq, ← hp.balance n]; ring
  have h4 := (hasSum_sum fun ρ (_ : ρ ∈ univ) => h1 ρ).sub h3
  rw [sub_self] at h4
  rw [← h4.tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [Net.gen, S.exitRate_eq, mul_sub, sum_sub_distrib, sub_mul, sum_mul]

/-- The form in which the stationary identity is used: a bound for `L f` from above has nonnegative
mean. -/
theorem IsStationary.nonneg_of_gen_le {S : Net d} {p : State d → ℝ} (hp : IsStationary S p)
    {f g : State d → ℝ} (hf : Tame f) (hg : Tame g) (h : ∀ n, S.gen f n ≤ g n) : 0 ≤ Ex p g := by
  rw [← hp.Ex_gen hf]
  exact hp.Ex_mono (S.gen_tame hf) hg h

theorem IsStationary.nonpos_of_le_gen {S : Net d} {p : State d → ℝ} (hp : IsStationary S p)
    {f g : State d → ℝ} (hf : Tame f) (hg : Tame g) (h : ∀ n, g n ≤ S.gen f n) : Ex p g ≤ 0 := by
  rw [← hp.Ex_gen hf]
  exact hp.Ex_mono hg (S.gen_tame hf) h

end OneSelfAnnihilationLoopTurnsSquareRootRate
