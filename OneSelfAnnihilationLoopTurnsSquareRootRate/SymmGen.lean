/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OneSelfAnnihilationLoopTurnsSquareRootRate.Variance

/-!
# The generator as a symmetric sum, and the balance of linear functions

`Net.gen_symm` writes the pair removals of the generator as half of a sum over ordered pairs of species.
`IsStationary.a_mul_Ex_pr_le_prob` is Step 4 of Section 2 of the written proof for every pair `i, j`, with
`i = j` allowed: `a i j * E[pr i j] ≤ k i * P(N_j ≥ 1) + k j * P(N_i ≥ 1)`. `Net.ofCoeff` builds a network from the coefficients of its rate
equations, and `Balanced` is the common form of the balance of the means and of the rate equations.
-/

@[expose] public section

open Finset

namespace OneSelfAnnihilationLoopTurnsSquareRootRate

variable {d : ℕ}

theorem sub_e_comm (n : State d) (i j : Fin d) : n - e i - e j = n - e j - e i := by
  funext l; simp only [Pi.sub_apply]; omega

theorem Net.gen_symm (S : Net d) (f : State d → ℝ) (n : State d) :
    S.gen f n = ∑ i, S.k i * (f (n + e i) - f n) + ∑ i, (n i : ℝ) * (f (n - e i) - f n)
      + 1 / 2 * ∑ i, ∑ j, S.a i j * pr i j n * (f (n - e i - e j) - f n) := by
  have h := two_mul_sum_lt (q := fun i j => S.c i j * (n i : ℝ) * n j * (f (n - e i - e j) - f n))
    fun i j => by rw [S.c_symm, sub_e_comm]; ring
  have h1 : ∀ i j, S.a i j * pr i j n * (f (n - e i - e j) - f n)
      = S.c i j * (n i : ℝ) * n j * (f (n - e i - e j) - f n)
      + if i = j then (S.c i i * (n i : ℝ) * n i - 2 * (S.c i i * n i)) * (f (n - e i - e i) - f n)
        else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp only [Net.a, pr, ite_true]; ring
    · simp only [Net.a, pr, hij, ite_false]; ring
  simp only [h1, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
  simp only [Net.gen]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Net.rate, target, ite_mul, zero_mul]
  have h2 : ∑ i, S.c i i * (n i : ℝ) * ((n i : ℝ) - 1) * (f (n - e i - e i) - f n)
      = 1 / 2 * (∑ i, S.c i i * (n i : ℝ) * n i * (f (n - e i - e i) - f n)
        + ∑ i, (S.c i i * (n i : ℝ) * n i - 2 * (S.c i i * n i)) * (f (n - e i - e i) - f n)) := by
    rw [← sum_add_distrib, mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [h2]
  linarith

/-- The indicator of the presence of species `i`. -/
def pres (i : Fin d) (n : State d) : ℝ := if 1 ≤ n i then 1 else 0

theorem pres_tame (i : Fin d) : Tame (pres i) := (Tame.const 1).ite _ (Tame.const 0)

theorem pres_nonneg (i : Fin d) (n : State d) : 0 ≤ pres i n := by
  unfold pres; split_ifs <;> norm_num

/-- Used for `⌊N_i / 2⌋` and for `min N_i N_j` in Step 4 of Section 2 of the written proof. -/
theorem Net.gen_mono_le (S : Net d) {f : State d → ℝ} (hf : Monotone f) (i j : Fin d) (n : State d) :
    S.gen f n ≤ ∑ v, S.k v * (f (n + e v) - f n)
      - (if i = j then 1 / 2 else 1) * (S.a i j * pr i j n * (f n - f (n - e i - e j))) := by
  rw [S.gen_symm]
  have hle : ∀ v w, n - e v - e w ≤ n := fun v w l => (Nat.sub_le _ _).trans (Nat.sub_le _ _)
  have h1 : ∑ v, (n v : ℝ) * (f (n - e v) - f n) ≤ 0 := sum_nonpos fun v _ =>
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.2 (hf fun l => Nat.sub_le _ _))
  let t : Fin d → Fin d → ℝ := fun v w => S.a v w * pr v w n * (f n - f (n - e v - e w))
  have ht : ∀ v w, 0 ≤ t v w := fun v w =>
    mul_nonneg (mul_nonneg (S.a_nonneg v w) (pr_nonneg v w n)) (sub_nonneg.2 (hf (hle v w)))
  have ht' : ∀ v, 0 ≤ ∑ w, t v w := fun v => sum_nonneg fun w _ => ht v w
  have h2 : ∑ v, ∑ w, S.a v w * pr v w n * (f (n - e v - e w) - f n) = -∑ v, ∑ w, t v w := by
    simp only [← sum_neg_distrib, t]
    exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by ring
  have h3 : ∀ v w, t v w ≤ ∑ w, t v w := fun v w =>
    single_le_sum (f := fun w => t v w) (fun w _ => ht v w) (mem_univ w)
  rw [h2]
  by_cases hij : i = j
  · subst hij
    have h4 := single_le_sum (f := fun v => ∑ w, t v w) (fun v _ => ht' v) (mem_univ i)
    have h5 := h3 i i
    simp only [ite_true, t] at h4 h5 ⊢
    linarith
  · have h4 := add_le_sum (f := fun v => ∑ w, t v w) (fun v _ => ht' v) (mem_univ i) (mem_univ j) hij
    have h5 := h3 i j
    have h6 := h3 j i
    have h7 : t j i = t i j := by
      simp only [t]; rw [S.a_symm, pr_symm, sub_e_comm]
    rw [h7] at h6
    simp only [hij, ite_false, t] at h4 h5 h6 ⊢
    linarith

theorem IsStationary.a_mul_Ex_pr_le_prob {S : Net d} {p : State d → ℝ} (hp : IsStationary S p)
    (i j : Fin d) :
    S.a i j * Ex p (pr i j) ≤ S.k i * Ex p (pres j) + S.k j * Ex p (pres i) := by
  have hT : Tame fun n : State d => S.a i j * pr i j n := (Tame.const _).mul (pr_tame i j)
  by_cases hij : i = j
  · subst hij
    let f : State d → ℝ := fun n => ((n i / 2 : ℕ) : ℝ)
    have hf : Monotone f := fun m n h => by
      exact Nat.cast_le.2 (Nat.div_le_div_right (c := 2) (h i))
    have hft : Tame f := (Tame.coord i).mono fun n => by
      rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
      exact Nat.cast_le.2 (Nat.div_le_self _ _)
    have h := hp.nonneg_of_gen_le hft (g := fun n => S.k i * pres i n - 1 / 2 * (S.a i i * pr i i n))
      (((Tame.const _).mul (pres_tame i)).sub ((Tame.const _).mul hT)) fun n => by
        refine (S.gen_mono_le hf i i n).trans ?_
        have h1 : ∑ v, S.k v * (f (n + e v) - f n) = S.k i * (f (n + e i) - f n) := by
          refine sum_eq_single i (fun v _ hv => ?_) (fun h => absurd (mem_univ i) h)
          simp only [f, Pi.add_apply, e_of_ne (Ne.symm hv), add_zero, sub_self, mul_zero]
        have h2 : f (n + e i) - f n ≤ pres i n := by
          simp only [f, Pi.add_apply, e_self, pres]
          split_ifs with h3
          · have : (n i + 1) / 2 ≤ n i / 2 + 1 := by omega
            have : (((n i + 1) / 2 : ℕ) : ℝ) ≤ ((n i / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
            linarith
          · have : n i = 0 := by omega
            simp [this]
        have h3 : S.a i i * pr i i n * (f n - f (n - e i - e i)) = S.a i i * pr i i n := by
          by_cases h4 : 2 ≤ n i
          · have h5 : n i / 2 = (n i - 1 - 1) / 2 + 1 := by omega
            have h6 : f n - f (n - e i - e i) = 1 := by
              simp only [f, Pi.sub_apply, e_self]
              rw [h5]; push_cast; ring
            rw [h6, mul_one]
          · have h5 : pr i i n = 0 := by
              have : n i = 0 ∨ n i = 1 := by omega
              rcases this with h | h <;> simp [pr, h]
            simp [h5]
        rw [h1, h3]
        have := mul_le_mul_of_nonneg_left h2 (S.k_pos i).le
        simp only [ite_true]; linarith
    rw [hp.Ex_sub ((Tame.const _).mul (pres_tame i)) ((Tame.const _).mul hT)] at h
    simp only [Ex_const_mul] at h
    linarith
  · let f : State d → ℝ := fun n => ((min (n i) (n j) : ℕ) : ℝ)
    have hf : Monotone f := fun m n h => by
      exact Nat.cast_le.2 (min_le_min (h i) (h j))
    have hft : Tame f := (Tame.coord i).mono fun n => by
      rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
      exact Nat.cast_le.2 (min_le_left _ _)
    have hP := ((Tame.const (S.k i)).mul (pres_tame j)).add ((Tame.const (S.k j)).mul (pres_tame i))
    have h := hp.nonneg_of_gen_le hft
      (g := fun n => S.k i * pres j n + S.k j * pres i n - S.a i j * pr i j n) (hP.sub hT) fun n => by
        refine (S.gen_mono_le hf i j n).trans ?_
        have h1 : ∑ v, S.k v * (f (n + e v) - f n)
            ≤ ∑ v, ((if v = i then S.k i * pres j n else 0) + if v = j then S.k j * pres i n else 0) := by
          refine sum_le_sum fun v _ => ?_
          by_cases h1 : v = i
          · have h2 : v ≠ j := fun h => hij (h1.symm.trans h)
            subst h1
            simp only [ite_true, h2, ite_false, add_zero]
            refine mul_le_mul_of_nonneg_left ?_ (S.k_pos v).le
            simp only [f, Pi.add_apply, e_self, e_of_ne (Ne.symm h2), add_zero, pres]
            split_ifs with h3
            · have : min (n v + 1) (n j) ≤ min (n v) (n j) + 1 := by omega
              have : ((min (n v + 1) (n j) : ℕ) : ℝ) ≤ ((min (n v) (n j) : ℕ) : ℝ) + 1 := by
                exact_mod_cast this
              linarith
            · have : n j = 0 := by omega
              simp [this]
          · by_cases h2 : v = j
            · subst h2
              simp only [h1, ite_true, ite_false, zero_add]
              refine mul_le_mul_of_nonneg_left ?_ (S.k_pos v).le
              simp only [f, Pi.add_apply, e_self, e_of_ne (Ne.symm h1), add_zero, pres]
              split_ifs with h3
              · have : min (n i) (n v + 1) ≤ min (n i) (n v) + 1 := by omega
                have : ((min (n i) (n v + 1) : ℕ) : ℝ) ≤ ((min (n i) (n v) : ℕ) : ℝ) + 1 := by
                  exact_mod_cast this
                linarith
              · have : n i = 0 := by omega
                simp [this]
            · simp only [h1, h2, ite_false, f, Pi.add_apply, e_of_ne (Ne.symm h1), e_of_ne (Ne.symm h2),
                add_zero, sub_self, mul_zero, le_refl]
        have h3 : S.a i j * pr i j n * (f n - f (n - e i - e j)) = S.a i j * pr i j n := by
          by_cases h4 : 1 ≤ n i ∧ 1 ≤ n j
          · have h5 : min (n i) (n j) = min (n i - 1) (n j - 1) + 1 := by omega
            have h6 : f n - f (n - e i - e j) = 1 := by
              simp only [f, Pi.sub_apply, e_self, e_of_ne hij, e_of_ne (Ne.symm hij), Nat.sub_zero]
              rw [h5]; push_cast; ring
            rw [h6, mul_one]
          · have h5 : pr i j n = 0 := by
              have : n i = 0 ∨ n j = 0 := by omega
              rcases this with h | h <;> simp [pr, hij, h]
            simp [h5]
        rw [h3]
        simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true] at h1
        simp only [hij, ite_false, one_mul]; linarith
    rw [hp.Ex_sub hP hT, hp.Ex_add ((Tame.const _).mul (pres_tame j)) ((Tame.const _).mul (pres_tame i))]
      at h
    simp only [Ex_const_mul] at h
    linarith

/-! ## Networks given by the coefficients of the rate equations -/

/-- The network with synthesis rates `k` and rate equations `k i = x i (1 + ∑ j, a i j x j)`. -/
noncomputable def Net.ofCoeff (k : Fin d → ℝ) (a : Fin d → Fin d → ℝ) (hk : ∀ i, 0 < k i)
    (ha : ∀ i j, 0 ≤ a i j) (hs : ∀ i j, a i j = a j i) : Net d where
  k := k
  c i j := a i j / if i = j then 2 else 1
  k_pos := hk
  c_nonneg i j := div_nonneg (ha i j) (by split_ifs <;> norm_num)
  c_symm i j := by simp only [hs i j, eq_comm]

theorem Net.ofCoeff_a {k : Fin d → ℝ} {a : Fin d → Fin d → ℝ} (hk : ∀ i, 0 < k i)
    (ha : ∀ i j, 0 ≤ a i j) (hs : ∀ i j, a i j = a j i) (i j : Fin d) :
    (Net.ofCoeff k a hk ha hs).a i j = a i j := by
  simp only [Net.a, Net.ofCoeff]; split_ifs <;> ring

theorem Net.ofCoeff_c_pos {k : Fin d → ℝ} {a : Fin d → Fin d → ℝ} (hk : ∀ i, 0 < k i)
    (ha : ∀ i j, 0 ≤ a i j) (hs : ∀ i j, a i j = a j i) {i j : Fin d}
    (h : 0 < (Net.ofCoeff k a hk ha hs).c i j) : 0 < a i j := by
  refine lt_of_le_of_ne (ha i j) fun h0 => h.ne' ?_
  simp only [Net.ofCoeff, ← h0, zero_div]

/-- The equations `k v = m v + ∑ w, a v w * g v w` with a nonnegative `m` and a symmetric nonnegative `g`. They
hold for `m v = E[N_v]` and `g v w = E[pr v w]`, and for `m v = x v` and `g v w = x v * x w`. -/
structure Balanced (k : Fin d → ℝ) (a : Fin d → Fin d → ℝ) (m : Fin d → ℝ) (g : Fin d → Fin d → ℝ) :
    Prop where
  eq : ∀ v, k v = m v + ∑ w, a v w * g v w
  symm : ∀ v w, g v w = g w v
  m_nonneg : ∀ v, 0 ≤ m v
  g_nonneg : ∀ v w, 0 ≤ g v w

theorem IsStationary.balanced {S : Net d} {p : State d → ℝ} (hp : IsStationary S p) :
    Balanced S.k S.a (fun v => Ex p fun n => (n v : ℝ)) fun v w => Ex p (pr v w) :=
  ⟨hp.balance_coord, fun v w => by rw [pr_symm], hp.Ex_coord_nonneg, hp.Ex_pr_nonneg⟩

theorem IsSteady.balanced {S : Net d} {x : Fin d → ℝ} (hx : IsSteady S x) :
    Balanced S.k S.a x fun v w => x v * x w := by
  refine ⟨fun v => ?_, fun v w => mul_comm _ _, fun v => (hx.pos v).le,
    fun v w => mul_nonneg (hx.pos v).le (hx.pos w).le⟩
  rw [hx.eq v, mul_add, mul_one, mul_sum]
  congr 1
  exact sum_congr rfl fun w _ => by simp only [Net.a]; ring

/-- The balance of the linear function with weights `φ`. -/
theorem Balanced.sum {k : Fin d → ℝ} {a : Fin d → Fin d → ℝ} {m : Fin d → ℝ} {g : Fin d → Fin d → ℝ}
    (h : Balanced k a m g) (φ : Fin d → ℝ) :
    ∑ v, φ v * k v = ∑ v, φ v * m v + ∑ v, ∑ w, φ v * (a v w * g v w) := by
  rw [← sum_add_distrib]
  exact sum_congr rfl fun v _ => by rw [h.eq v, mul_add, mul_sum]

end OneSelfAnnihilationLoopTurnsSquareRootRate
