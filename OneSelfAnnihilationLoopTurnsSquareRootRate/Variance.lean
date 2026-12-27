/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OneSelfAnnihilationLoopTurnsSquareRootRate.Resolvent
public import OneSelfAnnihilationLoopTurnsSquareRootRate.Setting

/-!
# Lemma 1: the variance of one copy number

Under a stationary law, a function `f` with `0 ≤ f ≤ T + c`, where `T` is the total copy number and
`c ≥ 0`, that changes by at most `1` when one molecule is added has variance at most `3 K / 2`
(`IsStationary.var_le`). In place of the semigroup, the proof
iterates a step from `f` to `u`. For `lam > 0` and an `f` with `0 ≤ f ≤ T + c` that changes by at most `l` when
one molecule is added, it constructs a solution of `lam * u - L u = lam * f` with `0 ≤ u ≤ T + c + K / lam` that
changes by at most `lam / (lam + 1) * l`. The loss of variance in one step is bounded with the stationary
identity for `u ^ 2`. Then `lam → ∞`.
-/

@[expose] public section

open Finset Filter Topology

namespace OneSelfAnnihilationLoopTurnsSquareRootRate

variable {d : ℕ}

/-- The sum of rate times squared size over all reactions, where a birth or a dilution has size `1` and a
pair removal has size `2`. -/
def Net.activity (S : Net d) (n : State d) : ℝ := S.K + count n + 4 * S.pairRate n

/-- The size of a reaction: the number of molecules that it adds or takes away. -/
def rxSize : Rx d → ℝ
  | .inl _ => 1
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

theorem Net.activity_eq (S : Net d) (n : State d) :
    S.activity n = ∑ ρ, S.rate ρ n * rxSize ρ ^ 2 := by
  have h1 := Fintype.sum_sum_type fun ρ : Rx d => S.rate ρ n * rxSize ρ ^ 2
  rw [Fintype.sum_sum_type fun ρ => S.rate (.inr ρ) n * rxSize (.inr ρ) ^ 2] at h1
  rw [Net.activity, S.pairRate_eq, h1]
  have h : ∑ ρ, S.rate (.inr (.inr ρ)) n * rxSize (.inr (.inr ρ)) ^ 2
      = 4 * ∑ ρ, S.rate (.inr (.inr ρ)) n := by
    rw [mul_sum]; exact sum_congr rfl fun ρ _ => by simp only [rxSize]; ring
  rw [h]
  simp only [rxSize, Net.rate, Net.K, count, one_pow, mul_one]
  push_cast; ring

/-- One reaction changes a Lipschitz function by at most the Lipschitz constant times its size. -/
theorem Net.abs_rate_mul_le (S : Net d) {u : State d → ℝ} {l : ℝ}
    (hu : ∀ i n, |u (n + e i) - u n| ≤ l) (ρ : Rx d) (n : State d) :
    S.rate ρ n ≠ 0 → |u (target ρ n) - u n| ≤ l * rxSize ρ := by
  intro h
  have h1 := S.eq_source ρ rfl h
  rcases ρ with i | i | i | ⟨i, j⟩
  · simpa [target, rxSize] using hu i n
  · have := hu i (target (.inr (.inl i)) n)
    rw [abs_sub_comm]
    simp only [rxSize, mul_one]
    have h2 : u n = u (target (.inr (.inl i)) n + e i) := congrArg u h1
    rw [h2]; exact this
  · have a := hu i (target (.inr (.inr (.inl i))) n)
    have b := hu i (target (.inr (.inr (.inl i))) n + e i)
    rw [abs_sub_comm]
    simp only [rxSize]
    have h2 : u n = u (target (.inr (.inr (.inl i))) n + e i + e i) := congrArg u h1
    rw [h2]
    have := abs_sub_le (u (target (.inr (.inr (.inl i))) n + e i + e i))
      (u (target (.inr (.inr (.inl i))) n + e i)) (u (target (.inr (.inr (.inl i))) n))
    linarith
  · have a := hu i (target (.inr (.inr (.inr (i, j)))) n)
    have b := hu j (target (.inr (.inr (.inr (i, j)))) n + e i)
    rw [abs_sub_comm]
    simp only [rxSize]
    have h2 : u n = u (target (.inr (.inr (.inr (i, j)))) n + e i + e j) := congrArg u h1
    rw [h2]
    have := abs_sub_le (u (target (.inr (.inr (.inr (i, j)))) n + e i + e j))
      (u (target (.inr (.inr (.inr (i, j)))) n + e i)) (u (target (.inr (.inr (.inr (i, j)))) n))
    linarith

/-- The remainder `L(u ^ 2) - 2 u L u` is at most the squared Lipschitz constant times the activity. -/
theorem Net.gen_sq_le (S : Net d) {u : State d → ℝ} {l : ℝ}
    (hu : ∀ i n, |u (n + e i) - u n| ≤ l) (n : State d) :
    S.gen (fun n => u n ^ 2) n ≤ 2 * (u n * S.gen u n) + l ^ 2 * S.activity n := by
  rw [S.activity_eq]
  simp only [Net.gen, mul_sum]
  rw [← sum_add_distrib]
  refine sum_le_sum fun ρ _ => ?_
  by_cases h : S.rate ρ n = 0
  · simp [h]
  · have h1 := sq_le_sq' (by linarith [(abs_le.1 (S.abs_rate_mul_le hu ρ n h)).1])
      (abs_le.1 (S.abs_rate_mul_le hu ρ n h)).2
    have h2 := mul_le_mul_of_nonneg_left h1 (S.rate_nonneg ρ n)
    linarith

theorem Net.gen_sq_activity (S : Net d) {u : State d → ℝ} {l : ℝ} (hl : 0 ≤ l)
    (hu : ∀ i n, |u (n + e i) - u n| ≤ l) (n : State d) :
    S.gen u n ^ 2 ≤ l ^ 2 * S.activity n ^ 2 := by
  have h : |S.gen u n| ≤ l * S.activity n := by
    rw [S.activity_eq, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ρ _ => ?_)
    by_cases h : S.rate ρ n = 0
    · simp [h]
    · rw [abs_mul, abs_of_nonneg (S.rate_nonneg ρ n)]
      have h1 := S.abs_rate_mul_le hu ρ n h
      have h2 : l * rxSize ρ ≤ l * rxSize ρ ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ hl
        rcases ρ with i | i | i <;> norm_num [rxSize]
      have := mul_le_mul_of_nonneg_left (h1.trans h2) (S.rate_nonneg ρ n)
      linarith
  rw [← mul_pow]
  exact sq_le_sq' (by linarith [(abs_le.1 h).1]) (abs_le.1 h).2

theorem Net.activity_tame (S : Net d) : Tame S.activity := by
  show Tame fun n => S.activity n
  unfold Net.activity
  exact ((Tame.const _).add Tame.total).add ((Tame.const _).mul S.pairRate_tame)

section

variable {S : Net d} {p : State d → ℝ} (hp : IsStationary S p)
include hp

/-- The number `ρ = K + E T + 4 A` in the proof of Lemma 1. -/
theorem IsStationary.Ex_activity_le : Ex p S.activity ≤ 3 * S.K := by
  have h : Ex p S.activity = S.K + meanTotal p + 4 * meanFlux S p := by
    show Ex p (fun n => S.K + (count n : ℝ) + 4 * S.pairRate n) = _
    rw [hp.Ex_add ((Tame.const _).add Tame.total) ((Tame.const _).mul S.pairRate_tame),
      hp.Ex_add (Tame.const _) Tame.total, hp.Ex_const, Ex_const_mul]
    rfl
  have h1 := hp.meanTotal_eq_sub
  have h2 : 0 ≤ meanTotal p := hp.meanTotal_nonneg
  linarith

/-- One step of the iteration. -/
theorem IsStationary.resolvent_step {lam : ℝ} (hlam : 0 < lam) {f : State d → ℝ} {l c : ℝ} (hl : 0 ≤ l)
    (hc : 0 ≤ c) (h0 : ∀ n, 0 ≤ f n) (h1 : ∀ n, f n ≤ count n + c)
    (hf : ∀ i n, |f (n + e i) - f n| ≤ l) :
    ∃ u : State d → ℝ, (∀ n, 0 ≤ u n) ∧ (∀ n, u n ≤ count n + (c + S.K / lam)) ∧
      (∀ i n, |u (n + e i) - u n| ≤ lam / (lam + 1) * l) ∧ Tame u ∧ Ex p u = Ex p f ∧
      Ex p (fun n => f n ^ 2) ≤ Ex p (fun n => u n ^ 2)
        + (lam / (lam + 1) * l) ^ 2 * (3 * S.K / lam + Ex p (fun n => S.activity n ^ 2) / lam ^ 2) := by
  have hK := S.K_nonneg
  have hc' : 0 ≤ c + S.K / lam := by positivity
  obtain ⟨u, u0, u1, u2⟩ := S.exists_resolvent hlam (f := fun n => lam * f n)
    (V := fun n => (count n : ℝ) + (c + S.K / lam)) (fun n => mul_nonneg hlam.le (h0 n))
    (fun n => by positivity) (fun n => by
      have a1 : S.gen (fun n => (count n : ℝ) + (c + S.K / lam)) n
          = S.gen (fun n => (count n : ℝ)) n := by
        simp only [Net.gen, add_sub_add_right_eq_sub]
      have a2 := S.gen_count_le n
      have a3 : lam * (S.K / lam) = S.K := mul_div_cancel₀ _ hlam.ne'
      have a4 : (0 : ℝ) ≤ count n := Nat.cast_nonneg _
      have a5 := mul_le_mul_of_nonneg_left (h1 n) hlam.le
      rw [a1, mul_add, mul_add, a3]; linarith)
  have hlip := S.resolvent_lipschitz hlam (f := fun n => lam * f n) (w := u) (C := 1 + (c + S.K / lam))
    (c := lam / (lam + 1) * l) (by positivity) (fun n => by
      rw [abs_of_nonneg (u0 n)]
      have : 0 ≤ (c + S.K / lam) * count n := by positivity
      linarith [u1 n]) u2 (fun i n => by
      rw [← mul_sub, abs_mul, abs_of_pos hlam]
      have : (lam + 1) * (lam / (lam + 1) * l) = lam * l := by field_simp
      rw [this]; exact mul_le_mul_of_nonneg_left (hf i n) hlam.le)
  have hu : Tame u := (Tame.total.add (Tame.const (c + S.K / lam))).mono fun n => by
    rw [abs_of_nonneg (u0 n), abs_of_nonneg (by positivity)]; exact u1 n
  have hgu := S.gen_tame hu
  have hfe : f = fun n => u n - S.gen u n / lam := by
    funext n; have := u2 n; field_simp; linarith
  refine ⟨u, u0, u1, hlip, hu, ?_, ?_⟩
  · rw [hfe, hp.Ex_sub hu (hgu.div_const _), Ex_div_const, hp.Ex_gen hu]; simp
  · set l' := lam / (lam + 1) * l with hl'
    have e1 := hp.nonneg_of_gen_le (hu.pow 2)
      (((Tame.const 2).mul (hu.mul hgu)).add ((Tame.const (l' ^ 2)).mul S.activity_tame))
      (S.gen_sq_le hlip)
    rw [hp.Ex_add ((Tame.const 2).mul (hu.mul hgu)) ((Tame.const (l' ^ 2)).mul S.activity_tame),
      Ex_const_mul, Ex_const_mul] at e1
    have e2 := hp.Ex_mono (hgu.pow 2) ((Tame.const (l' ^ 2)).mul (S.activity_tame.pow 2))
      (S.gen_sq_activity (by positivity) hlip)
    rw [Ex_const_mul] at e2
    have e3 : Ex p (fun n => f n ^ 2) = Ex p (fun n => u n ^ 2)
        - 2 / lam * Ex p (fun n => u n * S.gen u n) + 1 / lam ^ 2 * Ex p (fun n => S.gen u n ^ 2) := by
      rw [← Ex_const_mul, ← Ex_const_mul, ← hp.Ex_sub (hu.pow 2) ((Tame.const _).mul (hu.mul hgu)),
        ← hp.Ex_add ((hu.pow 2).sub ((Tame.const _).mul (hu.mul hgu))) ((Tame.const _).mul (hgu.pow 2))]
      refine congrArg (Ex p) (funext fun n => ?_)
      have := congrFun hfe n
      rw [this]; field_simp; ring
    have e4 := hp.Ex_activity_le
    have e5 := mul_le_mul_of_nonneg_left e4 (sq_nonneg l')
    have e6 : -(2 / lam * Ex p (fun n => u n * S.gen u n)) ≤ l' ^ 2 * (3 * S.K / lam) := by
      have : 0 ≤ (2 * Ex p (fun n => u n * S.gen u n) + l' ^ 2 * (3 * S.K)) / lam :=
        div_nonneg (by linarith) hlam.le
      have h : (2 * Ex p (fun n => u n * S.gen u n) + l' ^ 2 * (3 * S.K)) / lam
        = 2 / lam * Ex p (fun n => u n * S.gen u n) + l' ^ 2 * (3 * S.K / lam) := by ring
      linarith
    have e7 : 1 / lam ^ 2 * Ex p (fun n => S.gen u n ^ 2)
        ≤ l' ^ 2 * (Ex p (fun n => S.activity n ^ 2) / lam ^ 2) := by
      have := mul_le_mul_of_nonneg_left e2 (by positivity : 0 ≤ 1 / lam ^ 2)
      refine this.trans (le_of_eq ?_); ring
    rw [e3, mul_add]; linarith

/-- The iteration, with the geometric sum of the losses. -/
theorem IsStationary.var_iter {lam : ℝ} (hlam : 0 < lam) (M : ℕ) : ∀ (f : State d → ℝ) (l c : ℝ), 0 ≤ l →
    0 ≤ c → (∀ n, 0 ≤ f n) → (∀ n, f n ≤ count n + c) → (∀ i n, |f (n + e i) - f n| ≤ l) →
    Ex p (fun n => f n ^ 2) - Ex p f ^ 2 ≤ l ^ 2 * (lam / 2 * (3 * S.K / lam
      + Ex p (fun n => S.activity n ^ 2) / lam ^ 2)
      + (lam / (lam + 1)) ^ (2 * M) * Ex p (fun n => (count n : ℝ) ^ 2)) := by
  have hK := S.K_nonneg
  have hG : 0 ≤ Ex p (fun n => S.activity n ^ 2) := hp.Ex_nonneg fun n => sq_nonneg _
  have hA : 0 ≤ 3 * S.K / lam + Ex p (fun n => S.activity n ^ 2) / lam ^ 2 := by positivity
  set A := 3 * S.K / lam + Ex p (fun n => S.activity n ^ 2) / lam ^ 2
  induction M with
  | zero =>
    intro f l c hl hc h0 h1 hf
    have hft : Tame f := (Tame.total.add (Tame.const c)).mono fun n => by
      rw [abs_of_nonneg (h0 n), abs_of_nonneg (by positivity)]; exact h1 n
    have h2 : ∀ n, |f n - f 0| ≤ l * count n := by
      have h : ∀ m, ∀ n : State d, count n = m → |f n - f 0| ≤ l * m := by
        intro m
        induction m with
        | zero =>
          intro n h
          have : n = 0 := funext fun i => (sum_eq_zero_iff.1 h) i (mem_univ i)
          simp [this]
        | succ m ih =>
          intro n h
          obtain ⟨i, hi⟩ : ∃ i, 0 < n i := by
            by_contra h1
            push Not at h1
            have : count n = 0 := sum_eq_zero fun i _ => Nat.le_zero.1 (h1 i)
            omega
          have h1 := count_sub_e hi
          have h2 := ih (n - e i) (by omega)
          have h3 := hf i (n - e i)
          rw [sub_add_e hi] at h3
          have h4 := abs_sub_le (f n) (f (n - e i)) (f 0)
          push_cast; linarith
      exact fun n => h _ n rfl
    have h3 := hp.Ex_mono (f := fun n => (f n - f 0) ^ 2) (g := fun n => l ^ 2 * (count n : ℝ) ^ 2)
      ((hft.sub (Tame.const _)).pow 2) ((Tame.const _).mul (Tame.total.pow 2)) (fun n => by
        rw [← mul_pow]
        exact sq_le_sq' (by linarith [(abs_le.1 (h2 n)).1]) (abs_le.1 (h2 n)).2)
    rw [Ex_const_mul] at h3
    have h4 : Ex p (fun n => (f n - f 0) ^ 2)
        = Ex p (fun n => f n ^ 2) - 2 * f 0 * Ex p f + f 0 ^ 2 := by
      rw [← Ex_const_mul, ← hp.Ex_sub (hft.pow 2) ((Tame.const _).mul hft)]
      conv_rhs => rw [← hp.Ex_const (f 0 ^ 2)]
      rw [← hp.Ex_add ((hft.pow 2).sub ((Tame.const _).mul hft)) (Tame.const _)]
      exact congrArg (Ex p) (funext fun n => by ring)
    have h5 : 0 ≤ l ^ 2 * (lam / 2 * A) := by positivity
    simp only [mul_zero, pow_zero, one_mul]
    nlinarith [sq_nonneg (Ex p f - f 0)]
  | succ M ih =>
    intro f l c hl hc h0 h1 hf
    obtain ⟨u, u0, u1, u2, -, u3, u4⟩ := hp.resolvent_step hlam hl hc h0 h1 hf
    have h2 := ih u _ _ (by positivity) (by positivity) u0 u1 u2
    rw [u3] at h2
    set θ := lam / (lam + 1) with hθ
    have h3 : θ ^ 2 * (A + lam / 2 * A) ≤ lam / 2 * A := by
      have : θ ^ 2 * (1 + lam / 2) ≤ lam / 2 := by
        rw [hθ, div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
      nlinarith
    have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg l)
    have h5 : θ ^ (2 * (M + 1)) = θ ^ 2 * θ ^ (2 * M) := by ring
    rw [h5]
    have h6 : (θ * l) ^ 2 = θ ^ 2 * l ^ 2 := by ring
    rw [h6] at h2 u4
    nlinarith

/-- **Lemma 1**, for one Lipschitz function. -/
theorem IsStationary.var_le {f : State d → ℝ} {c : ℝ} (hc : 0 ≤ c) (h0 : ∀ n, 0 ≤ f n)
    (h1 : ∀ n, f n ≤ count n + c) (hf : ∀ i n, |f (n + e i) - f n| ≤ 1) :
    Ex p (fun n => f n ^ 2) - Ex p f ^ 2 ≤ 3 * S.K / 2 := by
  have h2 : ∀ lam : ℝ, 0 < lam → Ex p (fun n => f n ^ 2) - Ex p f ^ 2
      ≤ 3 * S.K / 2 + Ex p (fun n => S.activity n ^ 2) / 2 * lam⁻¹ := by
    intro lam hlam
    have hθ : lam / (lam + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
    have h3 : Tendsto (fun M : ℕ => 1 ^ 2 * (lam / 2 * (3 * S.K / lam
        + Ex p (fun n => S.activity n ^ 2) / lam ^ 2)
        + (lam / (lam + 1)) ^ (2 * M) * Ex p (fun n => (count n : ℝ) ^ 2))) atTop
        (𝓝 (1 ^ 2 * (lam / 2 * (3 * S.K / lam
        + Ex p (fun n => S.activity n ^ 2) / lam ^ 2) + 0 * Ex p (fun n => (count n : ℝ) ^ 2)))) := by
      refine ((((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hθ).comp
        (tendsto_id.const_mul_atTop' two_pos)).mul_const _).const_add _).const_mul _
    have h4 := ge_of_tendsto' h3 fun M => hp.var_iter hlam M f 1 c zero_le_one hc h0 h1 hf
    refine h4.trans (le_of_eq ?_)
    field_simp; ring
  have h3 : Tendsto (fun lam : ℝ => 3 * S.K / 2 + Ex p (fun n => S.activity n ^ 2) / 2 * lam⁻¹) atTop
      (𝓝 (3 * S.K / 2 + Ex p (fun n => S.activity n ^ 2) / 2 * 0)) :=
    (tendsto_inv_atTop_zero.const_mul _).const_add _
  have h4 := ge_of_tendsto h3 ((eventually_gt_atTop 0).mono h2)
  simpa using h4

/-- **Lemma 1.** -/
theorem IsStationary.var_coord_le (v : Fin d) :
    Ex p (fun n => ((n v : ℝ) - Ex p fun n => (n v : ℝ)) ^ 2) ≤ 3 * S.K / 2 := by
  have h := hp.var_le (f := fun n => (n v : ℝ)) le_rfl (fun n => Nat.cast_nonneg _)
    (fun n => by rw [add_zero]; exact_mod_cast le_count n v) (fun i n => by
      simp only [Pi.add_apply, e_apply]; split_ifs <;> simp)
  have ht := Tame.coord (d := d) v
  set m := Ex p fun n => (n v : ℝ) with hm
  have h2 : Ex p (fun n => ((n v : ℝ) - m) ^ 2) = Ex p (fun n => (n v : ℝ) ^ 2) - m ^ 2 := by
    have : Ex p (fun n => ((n v : ℝ) - m) ^ 2)
        = Ex p (fun n => (n v : ℝ) ^ 2) - 2 * m * Ex p (fun n => (n v : ℝ)) + m ^ 2 := by
      rw [← Ex_const_mul, ← hp.Ex_sub (ht.pow 2) ((Tame.const _).mul ht)]
      conv_rhs => rw [← hp.Ex_const (m ^ 2)]
      rw [← hp.Ex_add ((ht.pow 2).sub ((Tame.const _).mul ht)) (Tame.const _)]
      exact congrArg (Ex p) (funext fun n => by ring)
    rw [this, ← hm]; ring
  rw [h2]; exact h

/-- The covariance bound of Lemma 1. -/
theorem IsStationary.abs_cov_le (v w : Fin d) :
    |Ex p (fun n => (n v : ℝ) * n w) - Ex p (fun n => (n v : ℝ)) * Ex p (fun n => (n w : ℝ))|
      ≤ 3 * S.K / 2 := by
  have hv := Tame.coord (d := d) v
  have hw := Tame.coord (d := d) w
  have a1 := hp.var_coord_le v
  have a2 := hp.var_coord_le w
  set m := Ex p fun n => (n v : ℝ) with hm
  set m' := Ex p fun n => (n w : ℝ) with hm'
  have h := hp.Ex_mul_sq_le (hv.sub (Tame.const m)) (hw.sub (Tame.const m'))
  have h1 : Ex p (fun n => ((n v : ℝ) - m) * ((n w : ℝ) - m')) = Ex p (fun n => (n v : ℝ) * n w) - m * m' := by
    have h0 : (fun n : State d => ((n v : ℝ) - m) * ((n w : ℝ) - m'))
        = fun n => ((n v : ℝ) * n w - m' * n v) - m * n w + m * m' := by funext n; ring
    rw [h0, hp.Ex_add (((hv.mul hw).sub ((Tame.const _).mul hv)).sub ((Tame.const _).mul hw))
      (Tame.const _), hp.Ex_sub ((hv.mul hw).sub ((Tame.const _).mul hv)) ((Tame.const _).mul hw),
      hp.Ex_sub (hv.mul hw) ((Tame.const _).mul hv), Ex_const_mul, Ex_const_mul, hp.Ex_const,
      ← hm, ← hm']
    ring
  rw [h1] at h
  have hK := S.K_nonneg
  have h2 := hp.Ex_nonneg (f := fun n => ((n v : ℝ) - m) ^ 2) fun n => sq_nonneg _
  have h3 : (Ex p (fun n => (n v : ℝ) * n w) - m * m') ^ 2 ≤ (3 * S.K / 2) ^ 2 := by
    refine h.trans ?_
    rw [sq (3 * S.K / 2)]
    exact mul_le_mul a1 a2 (hp.Ex_nonneg fun n => sq_nonneg _) (by positivity)
  exact abs_le_of_sq_le_sq h3 (by positivity)

end

end OneSelfAnnihilationLoopTurnsSquareRootRate
