/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OneSelfAnnihilationLoopTurnsSquareRootRate.Calculus

/-!
# Molecule balance and the generator on polynomials

The rates of pair removal enter through `S.a i j`, which is `c i j` for `i ≠ j` and `2 * c i i` for `i = j`,
and through `pr i j`, the function `N_i N_j` for `i ≠ j` and `N_i (N_i - 1)` for `i = j`. With these the
balance of species `i` reads `k i = E[N_i] + ∑ j, a i j * E[pr i j]`, and the two fluxes are
`R = (1/2) ∑ a i j * E[pr i j]` and `R_ode = (1/2) ∑ a i j * x i * x j`.
-/

@[expose] public section

open Finset

namespace OneSelfAnnihilationLoopTurnsSquareRootRate

variable {d : ℕ}

/-- The change of the copy numbers, as real numbers, in a reaction. -/
def jump : Rx d → Fin d → ℝ
  | .inl i, l => if l = i then 1 else 0
  | .inr (.inl i), l => -if l = i then 1 else 0
  | .inr (.inr (.inl i)), l => -2 * if l = i then 1 else 0
  | .inr (.inr (.inr (i, j))), l => -(if l = i then 1 else 0) - if l = j then 1 else 0

/-- The copy numbers as real numbers. -/
def toReal (n : State d) : Fin d → ℝ := fun l => (n l : ℝ)

theorem e_apply (i l : Fin d) : (e i : State d) l = if l = i then 1 else 0 := by
  simp [e, Pi.single_apply]

/-- In a reaction with positive rate no copy number is cut off at zero, so natural subtraction agrees
with real subtraction. -/
theorem Net.toReal_target (S : Net d) (ρ : Rx d) (n : State d) (h : S.rate ρ n ≠ 0) :
    toReal (target ρ n) = toReal n + jump ρ := by
  have h1 := S.eq_source ρ rfl h
  funext l
  have h2 : (n l : ℝ) = (source ρ (target ρ n) l : ℕ) := by rw [← h1]
  simp only [toReal, Pi.add_apply]
  rcases ρ with i | i | i | ⟨i, j⟩
  · simp only [target, Pi.add_apply, e_apply, jump]; push_cast; ring
  all_goals
    simp only [source, Pi.add_apply, e_apply] at h2
    simp only [jump]
    push_cast at h2
    rw [h2]; ring

/-- The generator on a function of the real copy numbers, without natural subtraction. -/
theorem Net.gen_real (S : Net d) (F : (Fin d → ℝ) → ℝ) (n : State d) :
    S.gen (fun n => F (toReal n)) n = ∑ ρ, S.rate ρ n * (F (toReal n + jump ρ) - F (toReal n)) := by
  refine sum_congr rfl fun ρ _ => ?_
  by_cases h : S.rate ρ n = 0
  · simp [h]
  · simp only [S.toReal_target ρ n h]

/-! ## Sums over pairs -/

theorem two_mul_sum_lt {q : Fin d → Fin d → ℝ} (hq : ∀ i j, q i j = q j i) :
    2 * ∑ i, ∑ j, (if i < j then q i j else 0) = ∑ i, ∑ j, q i j - ∑ i, q i i := by
  have h1 : ∑ i, ∑ j, q i j = ∑ i, ∑ j, (if i < j then q i j else 0)
      + ∑ i, ∑ j, (if j < i then q i j else 0) + ∑ i, ∑ j, (if i = j then q i j else 0) := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.not_gt, h.ne]
    · simp [h]
    · simp [h, h.not_gt, h.ne']
  have h2 : ∑ i, ∑ j, (if j < i then q i j else 0) = ∑ i, ∑ j, (if i < j then q i j else 0) := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hq]
  have h3 : ∑ i, ∑ j, (if i = j then q i j else 0) = ∑ i, q i i := by simp
  rw [h1, h2, h3]; ring

/-- The coefficients of the rate equations: `c i j` off the diagonal and `2 * c i i` on it. -/
def Net.a (S : Net d) (i j : Fin d) : ℝ := (if i = j then 2 else 1) * S.c i j

theorem Net.a_symm (S : Net d) (i j : Fin d) : S.a i j = S.a j i := by
  simp only [Net.a, S.c_symm i j, eq_comm]

theorem Net.a_nonneg (S : Net d) (i j : Fin d) : 0 ≤ S.a i j := by
  have := S.c_nonneg i j
  simp only [Net.a]; split_ifs <;> positivity

/-- The number of ordered pairs of different molecules, the first of species `i` and the second of
species `j`. -/
def pr (i j : Fin d) (n : State d) : ℝ := (n i : ℝ) * n j - if i = j then (n i : ℝ) else 0

theorem pr_tame (i j : Fin d) : Tame (pr i j) := by
  show Tame fun n => pr i j n
  unfold pr; aesop

theorem pr_symm (i j : Fin d) : (pr i j : State d → ℝ) = pr j i := by
  funext n
  by_cases h : i = j
  · rw [h]
  · simp only [pr, h, Ne.symm h, ite_false]; ring

theorem pr_mono (i j : Fin d) {m n : State d} (h : m ≤ n) : pr i j m ≤ pr i j n := by
  have hi : (m i : ℝ) ≤ n i := by exact_mod_cast h i
  have hj : (m j : ℝ) ≤ n j := by exact_mod_cast h j
  have h0 : (0 : ℝ) ≤ m i := Nat.cast_nonneg _
  have h0' : (0 : ℝ) ≤ m j := Nat.cast_nonneg _
  by_cases hij : i = j
  · subst hij
    simp only [pr, ite_true]
    rcases Nat.eq_zero_or_pos (m i) with h1 | h1
    · have := mul_pred_nonneg (n i)
      simp only [h1, Nat.cast_zero]; linarith
    · have h2 : (1 : ℝ) ≤ m i := by exact_mod_cast h1
      nlinarith
  · simp only [pr, hij, ite_false, sub_zero]
    exact mul_le_mul hi hj h0' (h0.trans hi)

theorem pr_nonneg (i j : Fin d) (n : State d) : 0 ≤ pr i j n := by
  have := pr_mono i j (show (0 : State d) ≤ n from fun _ => Nat.zero_le _)
  simpa [pr] using this

theorem Net.two_mul_pairRate (S : Net d) (n : State d) :
    2 * S.pairRate n = ∑ i, ∑ j, S.a i j * pr i j n := by
  have h := two_mul_sum_lt (q := fun i j => S.c i j * (n i : ℝ) * n j)
    fun i j => by rw [S.c_symm]; ring
  have h1 : ∀ i j, S.a i j * pr i j n = S.c i j * (n i : ℝ) * n j
      + if i = j then S.c i i * (n i : ℝ) * n i - 2 * (S.c i i * n i) else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp only [Net.a, pr, ite_true]; ring
    · simp only [Net.a, pr, hij, ite_false]; ring
  simp only [h1, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
  rw [Net.pairRate, mul_add, h, mul_sum]
  have h2 : ∑ i, 2 * (S.c i i * (n i : ℝ) * ((n i : ℝ) - 1))
      = ∑ i, S.c i i * (n i : ℝ) * n i
        + ∑ i, (S.c i i * (n i : ℝ) * n i - 2 * (S.c i i * n i)) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [h2]; ring

theorem two_mul_odeFlux (S : Net d) (x : Fin d → ℝ) :
    2 * odeFlux S x = ∑ i, x i * ∑ j, S.a i j * x j := by
  have h := two_mul_sum_lt (q := fun i j => S.c i j * x i * x j)
    fun i j => by rw [S.c_symm]; ring
  have h1 : ∀ i, x i * ∑ j, S.a i j * x j = ∑ j, S.c i j * x i * x j + S.c i i * x i ^ 2 := by
    intro i
    have : ∀ j, S.a i j * x j = S.c i j * x j + if i = j then S.c i i * x i else 0 := by
      intro j
      by_cases hij : i = j
      · subst hij; simp only [Net.a, ite_true]; ring
      · simp only [Net.a, hij, ite_false]; ring
    simp only [this, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, mul_add, mul_sum]
    congr 1
    · exact sum_congr rfl fun j _ => by ring
    · ring
  simp only [h1, sum_add_distrib]
  rw [odeFlux, mul_add, h]
  have h2 : ∑ i, S.c i i * x i * x i = ∑ i, S.c i i * x i ^ 2 := sum_congr rfl fun i _ => by ring
  rw [h2]; ring

/-! ## The generator on first and second moments -/

/-- The effect of all pair removals on species `i`. -/
theorem Net.sum_removal_coord (S : Net d) (i : Fin d) (n : State d) :
    ∑ ρ : Fin d ⊕ (Fin d × Fin d), S.rate (.inr (.inr ρ)) n * jump (.inr (.inr ρ)) i
      = -∑ j, S.a i j * pr i j n := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Net.rate, jump]
  have h1 : ∑ l, S.c l l * (n l : ℝ) * ((n l : ℝ) - 1) * (-2 * if i = l then 1 else 0)
      = -2 * (S.c i i * n i * ((n i : ℝ) - 1)) := by
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]; ring
  let q : Fin d → Fin d → ℝ := fun a b => if a < b then S.c a b * (n a : ℝ) * n b else 0
  have h2 : ∑ a, ∑ b, q a b * (-(if i = a then 1 else 0) - if i = b then 1 else 0)
      = -(∑ b, q i b + ∑ a, q a i) := by
    have h3 : ∀ a b, q a b * (-(if i = a then 1 else 0) - if i = b then 1 else 0)
        = -(if i = a then q i b else 0) - if i = b then q a i else 0 := by
      intro a b
      split_ifs with h4 h5 h5
      · subst h4; subst h5; ring
      · subst h4; ring
      · subst h5; ring
      · ring
    simp only [h3, sum_sub_distrib, sum_neg_distrib, sum_ite_eq, mem_univ, ite_true]
    have h4 : ∑ a, ∑ b, (if i = a then q i b else 0) = ∑ b, q i b := by
      rw [sum_comm]; simp
    rw [h4]; ring
  rw [h1, h2, ← sum_add_distrib]
  have h5 : ∀ j, S.a i j * pr i j n = (q i j + q j i)
      + if i = j then 2 * (S.c i i * n i * ((n i : ℝ) - 1)) else 0 := by
    intro j
    rcases lt_trichotomy i j with h | h | h
    · simp only [Net.a, pr, q, h, h.not_gt, h.ne, ite_true, ite_false]; ring
    · subst h; simp only [Net.a, pr, q, lt_irrefl, ite_true, ite_false]; ring
    · simp only [Net.a, pr, q, h, h.not_gt, h.ne', ite_true, ite_false]; rw [S.c_symm]; ring
  simp only [h5, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
  ring

theorem Net.gen_coord (S : Net d) (i : Fin d) (n : State d) :
    S.gen (fun n => (n i : ℝ)) n = S.k i - n i - ∑ j, S.a i j * pr i j n := by
  have h := S.gen_real (fun x => x i) n
  simp only [toReal, Pi.add_apply, add_sub_cancel_left] at h
  rw [h, Fintype.sum_sum_type, Fintype.sum_sum_type, S.sum_removal_coord]
  simp only [Net.rate, jump, mul_neg, mul_ite, mul_one, mul_zero, sum_neg_distrib, sum_ite_eq,
    mem_univ, ite_true]
  ring

/-- An upper bound for the generator on second-order functions, for use with the stationary identity. -/
theorem Net.gen_pr_le (S : Net d) (i j : Fin d) (n : State d) :
    S.gen (pr i j) n ≤ S.k i * n j + S.k j * n i - 2 * pr i j n := by
  have hr : ∀ ρ : Fin d ⊕ (Fin d × Fin d),
      S.rate (.inr (.inr ρ)) n * (pr i j (target (.inr (.inr ρ)) n) - pr i j n) ≤ 0 := fun ρ =>
    mul_nonpos_of_nonneg_of_nonpos (S.rate_nonneg _ _)
      (sub_nonpos.2 (pr_mono i j (target_inr_le (.inr ρ) n)))
  let F : (Fin d → ℝ) → ℝ := fun x => x i * x j - if i = j then x i else 0
  have hF : ∀ ρ, S.rate ρ n * (pr i j (target ρ n) - pr i j n)
      = S.rate ρ n * (F (toReal n + jump ρ) - F (toReal n)) := by
    intro ρ
    by_cases h : S.rate ρ n = 0
    · simp [h]
    · rw [← S.toReal_target ρ n h]; rfl
  have hb : ∑ l, S.rate (.inl l) n * (pr i j (target (.inl l) n) - pr i j n)
      = S.k i * n j + S.k j * n i := by
    have h1 : ∀ l, S.rate (.inl l) n * (pr i j (target (.inl l) n) - pr i j n)
        = (if i = l then S.k l * n j else 0) + if j = l then S.k l * n i else 0 := by
      intro l
      rw [hF]
      by_cases h1 : i = l
      · by_cases h2 : j = l
        · subst h1; subst h2
          simp only [Net.rate, F, toReal, jump, Pi.add_apply, ite_true]; ring
        · have h3 : ¬ i = j := fun h => h2 (h ▸ h1)
          subst h1
          simp only [Net.rate, F, toReal, jump, Pi.add_apply, h2, h3, ite_true, ite_false]; ring
      · by_cases h2 : j = l
        · have h3 : ¬ i = j := fun h => h1 (h ▸ h2)
          subst h2
          simp only [Net.rate, F, toReal, jump, Pi.add_apply, h1, ite_true, ite_false]; ring
        · simp only [Net.rate, F, toReal, jump, Pi.add_apply, h1, h2, ite_false]; ring_nf
    simp only [h1, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
  have hd : ∑ l, S.rate (.inr (.inl l)) n * (pr i j (target (.inr (.inl l)) n) - pr i j n)
      = -(2 * pr i j n) := by
    have h1 : ∀ l, S.rate (.inr (.inl l)) n * (pr i j (target (.inr (.inl l)) n) - pr i j n)
        = -(if i = l then pr i j n else 0) - if j = l then pr i j n else 0 := by
      intro l
      rw [hF]
      by_cases h1 : i = l
      · by_cases h2 : j = l
        · subst h1; subst h2
          simp only [Net.rate, F, toReal, jump, Pi.add_apply, pr, ite_true]; ring
        · have h3 : ¬ i = j := fun h => h2 (h ▸ h1)
          subst h1
          simp only [Net.rate, F, toReal, jump, Pi.add_apply, pr, h2, h3, ite_true, ite_false]; ring
      · by_cases h2 : j = l
        · have h3 : ¬ i = j := fun h => h1 (h ▸ h2)
          subst h2
          simp only [Net.rate, F, toReal, jump, Pi.add_apply, pr, h1, ite_true, ite_false]; ring
        · simp only [Net.rate, F, toReal, jump, Pi.add_apply, h1, h2, ite_false]; ring_nf
    simp only [h1, sum_sub_distrib, sum_neg_distrib, sum_ite_eq, mem_univ, ite_true]; ring
  have hr' := sum_nonpos fun ρ (_ : ρ ∈ univ) => hr ρ
  simp only [Net.gen]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, hb, hd]
  linarith

/-! ## Balance of means -/

section Means

variable {S : Net d} {p : State d → ℝ} (hp : IsStationary S p)
include hp

/-- The balance of `N_i` in the written proof. -/
theorem IsStationary.balance_coord (i : Fin d) :
    S.k i = Ex p (fun n => (n i : ℝ)) + ∑ j, S.a i j * Ex p (pr i j) := by
  have h := hp.Ex_gen (Tame.coord i)
  have h1 : S.gen (fun n => (n i : ℝ)) = fun n => S.k i - n i - ∑ j, S.a i j * pr i j n :=
    funext fun n => S.gen_coord i n
  have h2 : ∀ j, Tame fun n => S.a i j * pr i j n := fun j => (Tame.const _).mul (pr_tame i j)
  rw [h1, hp.Ex_sub ((Tame.const _).sub (Tame.coord i)) (Tame.sum _ h2),
    hp.Ex_sub (Tame.const _) (Tame.coord i), hp.Ex_const, hp.Ex_sum _ h2] at h
  simp only [Ex_const_mul] at h
  linarith

theorem IsStationary.meanTotal_eq : meanTotal p = ∑ i, Ex p fun n => (n i : ℝ) := by
  rw [← hp.Ex_sum univ fun i => Tame.coord i]
  simp [meanTotal, Ex, count]

theorem IsStationary.two_mul_meanFlux : 2 * meanFlux S p = ∑ i, ∑ j, S.a i j * Ex p (pr i j) := by
  have h2 : ∀ i j, Tame fun n => S.a i j * pr i j n := fun i j => (Tame.const _).mul (pr_tame i j)
  have h : 2 * meanFlux S p = Ex p fun n => ∑ i, ∑ j, S.a i j * pr i j n := by
    simp only [← S.two_mul_pairRate, Ex_const_mul]; rfl
  rw [h, hp.Ex_sum _ fun i => Tame.sum _ (h2 i)]
  refine sum_congr rfl fun i _ => ?_
  rw [hp.Ex_sum _ (h2 i)]
  simp only [Ex_const_mul]

/-- Molecule balance `E[T] = K - 2R`. -/
theorem IsStationary.meanTotal_eq_sub : meanTotal p = S.K - 2 * meanFlux S p := by
  rw [hp.meanTotal_eq, hp.two_mul_meanFlux, Net.K, sum_congr rfl fun i _ => hp.balance_coord i,
    sum_add_distrib]
  ring

/-- `2 E[pr i j] ≤ k i * E[N_j] + k j * E[N_i]`, for `i = j` as well. It follows from the balance of `pr i j`. -/
theorem IsStationary.two_mul_Ex_pr_le (i j : Fin d) :
    2 * Ex p (pr i j) ≤ S.k i * Ex p (fun n => (n j : ℝ)) + S.k j * Ex p fun n => (n i : ℝ) := by
  have h := hp.nonneg_of_gen_le (pr_tame i j)
    ((((Tame.const _).mul (Tame.coord j)).add ((Tame.const _).mul (Tame.coord i))).sub
      ((Tame.const _).mul (pr_tame i j))) (S.gen_pr_le i j)
  rw [hp.Ex_sub (by aesop) ((Tame.const _).mul (pr_tame i j)), hp.Ex_add (by aesop) (by aesop)] at h
  simp only [Ex_const_mul] at h
  linarith

theorem IsStationary.Ex_coord_nonneg (i : Fin d) : 0 ≤ Ex p fun n => (n i : ℝ) :=
  hp.Ex_nonneg fun _ => Nat.cast_nonneg _

theorem IsStationary.Ex_pr_nonneg (i j : Fin d) : 0 ≤ Ex p (pr i j) := hp.Ex_nonneg (pr_nonneg i j)

theorem IsStationary.Ex_coord_le (i : Fin d) : Ex p (fun n => (n i : ℝ)) ≤ S.k i := by
  have h := hp.balance_coord i
  have h1 := sum_nonneg fun j (_ : j ∈ univ) => mul_nonneg (S.a_nonneg i j) (hp.Ex_pr_nonneg i j)
  linarith

/-- One term of the balance of `N_i` is at most the whole. -/
theorem IsStationary.a_mul_Ex_pr_le (i j : Fin d) : S.a i j * Ex p (pr i j) ≤ S.k i := by
  have h := hp.balance_coord i
  have h1 := single_le_sum (f := fun j => S.a i j * Ex p (pr i j))
    (fun j _ => mul_nonneg (S.a_nonneg i j) (hp.Ex_pr_nonneg i j)) (mem_univ j)
  have h2 := hp.Ex_coord_nonneg i
  linarith

end Means

/-- `T_ode = K - 2 R_ode`. -/
theorem IsSteady.odeTotal_eq_sub {S : Net d} {x : Fin d → ℝ} (hx : IsSteady S x) :
    odeTotal x = S.K - 2 * odeFlux S x := by
  rw [two_mul_odeFlux, Net.K, odeTotal, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [hx.eq i]; simp only [Net.a]; ring

end OneSelfAnnihilationLoopTurnsSquareRootRate
