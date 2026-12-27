/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OneSelfAnnihilationLoopTurnsSquareRootRate.Balance

/-!
# The resolvent equation of the chain

For `lam > 0` the equation `lam * w - L w = f` has a solution `w` with `0 ≤ w ≤ V`, if `0 ≤ f` and `V ≥ 0`
satisfies `f ≤ lam * V - L V` (`exists_resolvent`). A minimum principle for finite systems of such
inequalities (`minimum_principle`) shows that `w` changes by at most `c` when one molecule is added, if `f`
changes by at most `(lam + 1) * c` and `|w|` is at most a multiple of `T + 1` (`resolvent_lipschitz`). These
facts are used in place of the semigroup and the coupling in the proof of Lemma 1.
-/

@[expose] public section

open Finset Filter Topology

namespace OneSelfAnnihilationLoopTurnsSquareRootRate

variable {d : ℕ}

theorem Net.exitRate_nonneg (S : Net d) (n : State d) : 0 ≤ S.exitRate n := by
  rw [S.exitRate_eq]; exact sum_nonneg fun ρ _ => S.rate_nonneg ρ n

theorem Net.gen_eq_sub (S : Net d) (f : State d → ℝ) (n : State d) :
    S.gen f n = ∑ ρ, S.rate ρ n * f (target ρ n) - S.exitRate n * f n := by
  simp only [Net.gen, mul_sub, sum_sub_distrib, S.exitRate_eq, sum_mul]

/-- Solutions of the resolvent equation, obtained by monotone iteration below a supersolution. -/
theorem Net.exists_resolvent (S : Net d) {lam : ℝ} (hlam : 0 < lam) {f V : State d → ℝ}
    (hf : ∀ n, 0 ≤ f n) (hV0 : ∀ n, 0 ≤ V n) (hV : ∀ n, f n ≤ lam * V n - S.gen V n) :
    ∃ w : State d → ℝ, (∀ n, 0 ≤ w n) ∧ (∀ n, w n ≤ V n) ∧ ∀ n, lam * w n - S.gen w n = f n := by
  have hD : ∀ n, 0 < lam + S.exitRate n := fun n => by linarith [S.exitRate_nonneg n]
  let J : (State d → ℝ) → State d → ℝ := fun u n =>
    (f n + ∑ ρ, S.rate ρ n * u (target ρ n)) / (lam + S.exitRate n)
  have hJmono : ∀ u v : State d → ℝ, (∀ n, u n ≤ v n) → ∀ n, J u n ≤ J v n := fun u v h n =>
    div_le_div_of_nonneg_right (add_le_add le_rfl (sum_le_sum fun ρ _ =>
      mul_le_mul_of_nonneg_left (h _) (S.rate_nonneg ρ n))) (hD n).le
  have hJV : ∀ n, J V n ≤ V n := fun n => by
    simp only [J]; rw [div_le_iff₀ (hD n)]
    have := hV n; rw [S.gen_eq_sub] at this; linarith
  let u : ℕ → State d → ℝ := fun m => J^[m] fun _ => 0
  have hu : ∀ m n, u (m + 1) n = J (u m) n := fun m n => by
    simp only [u, Function.iterate_succ_apply']
  have h0 : ∀ m n, 0 ≤ u m n := by
    intro m
    induction m with
    | zero => intro n; exact le_rfl
    | succ m ih =>
      intro n; rw [hu]
      exact div_nonneg (add_nonneg (hf n) (sum_nonneg fun ρ _ =>
        mul_nonneg (S.rate_nonneg ρ n) (ih _))) (hD n).le
  have hle : ∀ m n, u m n ≤ V n := by
    intro m
    induction m with
    | zero => intro n; exact hV0 n
    | succ m ih => intro n; rw [hu]; exact (hJmono _ _ ih n).trans (hJV n)
  have hmono : ∀ m n, u m n ≤ u (m + 1) n := by
    intro m
    induction m with
    | zero => intro n; exact h0 1 n
    | succ m ih => intro n; rw [hu, hu (m + 1)]; exact hJmono _ _ ih n
  have hlim : ∀ n, ∃ a, Tendsto (fun m => u m n) atTop (𝓝 a) := fun n =>
    ⟨_, tendsto_atTop_ciSup (monotone_nat_of_le_succ fun m => hmono m n)
      ⟨V n, by rintro _ ⟨m, rfl⟩; exact hle m n⟩⟩
  choose w hw using hlim
  refine ⟨w, fun n => ge_of_tendsto' (hw n) fun m => h0 m n,
    fun n => le_of_tendsto' (hw n) fun m => hle m n, fun n => ?_⟩
  have h1 : Tendsto (fun m => u (m + 1) n) atTop (𝓝 (J w n)) := by
    simp only [hu]
    exact (tendsto_const_nhds.add (tendsto_finsetSum _ fun ρ _ =>
      (hw _).const_mul _)).div_const _
  have h2 := tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).2 (hw n)) h1
  simp only [J] at h2
  rw [eq_div_iff (hD n).ne'] at h2
  rw [S.gen_eq_sub]; linarith

theorem Net.gen_count_le (S : Net d) (n : State d) :
    S.gen (fun n => (count n : ℝ)) n ≤ S.K - count n := by
  have h1 : ∀ m : State d, (count m : ℝ) = ∑ i, (m i : ℝ) := fun m => by simp [count]
  have h2 : S.gen (fun n => (count n : ℝ)) n = ∑ i, S.gen (fun n => (n i : ℝ)) n := by
    simp only [Net.gen, h1, ← sum_sub_distrib, mul_sum]
    rw [sum_comm]
  have h3 : ∀ i, S.gen (fun n => (n i : ℝ)) n ≤ S.k i - n i := fun i => by
    rw [S.gen_coord]
    have := sum_nonneg fun j (_ : j ∈ univ) => mul_nonneg (S.a_nonneg i j) (pr_nonneg i j n)
    linarith
  rw [h2, h1]
  refine (sum_le_sum fun i _ => h3 i).trans (le_of_eq ?_)
  rw [sum_sub_distrib, Net.K]

/-- Only births raise `T ^ 2`. -/
theorem Net.gen_count_sq_le (S : Net d) (n : State d) :
    S.gen (fun n => (count n : ℝ) ^ 2) n ≤ S.K * (2 * count n + 1) := by
  have h1 : ∀ ρ, S.rate (.inr ρ) n * ((count (target (.inr ρ) n) : ℝ) ^ 2 - (count n : ℝ) ^ 2) ≤ 0 :=
    fun ρ => mul_nonpos_of_nonneg_of_nonpos (S.rate_nonneg _ _) (sub_nonpos.2
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast count_mono (target_inr_le ρ n)) 2))
  have h2 : ∑ i, S.rate (.inl i) n * ((count (target (.inl i) n) : ℝ) ^ 2 - (count n : ℝ) ^ 2)
      = S.K * (2 * count n + 1) := by
    rw [Net.K, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    simp only [Net.rate, target, count_add, count_e]; push_cast; ring
  simp only [Net.gen]
  rw [Fintype.sum_sum_type, h2]
  linarith [sum_nonpos fun ρ (_ : ρ ∈ univ) => h1 ρ]

/-- A minimum principle for a finite family of functions `y i` on the states. The inequality for `y i` at
`n` may use lower bounds for the other functions, but only at states with at most as many molecules. -/
theorem Net.minimum_principle (S : Net d) {ι : Type} [Fintype ι] {lam : ℝ} (hlam : 0 < lam)
    (y : ι → State d → ℝ) (ω : ι → ℝ) (hω : ∀ i, 0 < ω i) (D : ι → State d → ℝ)
    (C : ℝ) (hC : ∀ i n, -(C * (count n + 1)) ≤ y i n)
    (h : ∀ i n t, 0 ≤ t → (∀ j n', count n' ≤ count n → -(t * ω j) ≤ y j n') →
      -(D i n * (t * ω i)) ≤ (lam + D i n) * y i n - S.gen (y i) n) :
    ∀ i n, 0 ≤ y i n := by
  by_contra hcon
  push Not at hcon
  obtain ⟨i₀, n₀, h₀⟩ := hcon
  let C₀ : ℝ := (S.K ^ 2 / lam + S.K) / lam
  let V : State d → ℝ := fun n => (count n : ℝ) ^ 2 + C₀
  have hC₀ : 0 ≤ C₀ := by have := S.K_nonneg; positivity
  have hV0 : ∀ n, 0 ≤ V n := fun n => by positivity
  have hgV : ∀ n, S.gen V n ≤ lam * V n := by
    intro n
    have h1 : S.gen V n = S.gen (fun n => (count n : ℝ) ^ 2) n := by
      simp only [Net.gen, V, add_sub_add_right_eq_sub]
    have h2 := S.gen_count_sq_le n
    have h3 : lam * C₀ = S.K ^ 2 / lam + S.K := mul_div_cancel₀ _ hlam.ne'
    have h4 : 0 ≤ (lam * count n - S.K) ^ 2 / lam := by positivity
    have h5 : (lam * count n - S.K) ^ 2 / lam
        = lam * (count n : ℝ) ^ 2 - 2 * S.K * count n + S.K ^ 2 / lam := by field_simp; ring
    rw [h1]; simp only [V, mul_add]; linarith
  -- the perturbed functions
  let ε : ℝ := -y i₀ n₀ / (2 * ω i₀ * (V n₀ + 1))
  have hε : 0 < ε := div_pos (neg_pos.2 h₀)
    (mul_pos (mul_pos two_pos (hω i₀)) (by linarith [hV0 n₀]))
  let z : ι × State d → ℝ := fun q => y q.1 q.2 / ω q.1 + ε * V q.2
  have hz₀ : z (i₀, n₀) < 0 := by
    have h1 : ε * V n₀ ≤ ε * (V n₀ + 1) := by nlinarith
    have h2 : ε * (V n₀ + 1) = -y i₀ n₀ / ω i₀ / 2 := by
      have := (hω i₀).ne'
      have h3 : V n₀ + 1 ≠ 0 := by linarith [hV0 n₀]
      simp only [ε]; field_simp
    have h3 : y i₀ n₀ / ω i₀ < 0 := div_neg_of_neg_of_pos h₀ (hω i₀)
    have h4 : -y i₀ n₀ / ω i₀ = -(y i₀ n₀ / ω i₀) := neg_div _ _
    simp only [z]; linarith
  -- outside a finite set they are nonnegative
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ i n, M < count n → 0 ≤ z (i, n) := by
    let B : ℝ := ∑ i, |C| / ω i
    have hB : ∀ i, |C| / ω i ≤ B := fun i =>
      single_le_sum (f := fun i => |C| / ω i) (fun i _ => div_nonneg (abs_nonneg _) (hω i).le)
        (mem_univ i)
    have hB0 : 0 ≤ B := sum_nonneg fun i _ => div_nonneg (abs_nonneg _) (hω i).le
    obtain ⟨M, hM⟩ := exists_nat_ge (2 * B / ε + 1)
    refine ⟨M, fun i n hn => ?_⟩
    have hn' : (M : ℝ) ≤ count n := by exact_mod_cast hn.le
    have h1 : (1 : ℝ) ≤ count n := by
      have : 0 ≤ 2 * B / ε := by positivity
      linarith
    have h2 : 2 * B ≤ ε * count n := by
      have h3 : 2 * B / ε ≤ count n := by linarith
      rw [div_le_iff₀ hε] at h3; linarith
    have h3 : -(B * (count n + 1)) ≤ y i n / ω i := by
      have h4 : -(|C| * (count n + 1)) ≤ y i n :=
        (neg_le_neg (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))).trans (hC i n)
      have h5 : -(|C| / ω i * (count n + 1)) ≤ y i n / ω i := by
        rw [le_div_iff₀ (hω i)]
        have h6 : -(|C| / ω i * (count n + 1)) * ω i = -(|C| * (count n + 1)) := by
          have := (hω i).ne'; field_simp
        rw [h6]; exact h4
      have h6 := mul_le_mul_of_nonneg_right (hB i) (by positivity : (0 : ℝ) ≤ (count n : ℝ) + 1)
      linarith
    have h7 : B * (count n + 1) ≤ ε * count n * count n := by nlinarith
    have h8 : 0 ≤ ε * C₀ := by positivity
    simp only [z, V]; nlinarith
  have hn₀ : n₀ ∈ box d M := by
    rw [mem_box]; by_contra hcon
    exact absurd (hM i₀ n₀ (not_le.1 hcon)) (not_le.2 hz₀)
  obtain ⟨⟨i, n⟩, -, hmin⟩ := (univ ×ˢ box d M).exists_min_image z
    ⟨(i₀, n₀), mem_product.2 ⟨mem_univ _, hn₀⟩⟩
  have hneg : z (i, n) < 0 := (hmin (i₀, n₀) (mem_product.2 ⟨mem_univ _, hn₀⟩)).trans_lt hz₀
  have hall : ∀ j n', z (i, n) ≤ z (j, n') := by
    intro j n'
    by_cases hn' : n' ∈ box d M
    · exact hmin (j, n') (mem_product.2 ⟨mem_univ _, hn'⟩)
    · rw [mem_box, not_le] at hn'
      exact hneg.le.trans (hM j n' hn')
  let t : ℝ := ε * V n - z (i, n)
  have ht : 0 < t := by have := mul_nonneg hε.le (hV0 n); simp only [t]; linarith
  have hyi : y i n = -(t * ω i) := by
    have := (hω i).ne'
    simp only [t, z]; field_simp; ring
  have h1 := h i n t ht.le fun j n' hn' => by
    have h2 : V n' ≤ V n := by
      have : (count n' : ℝ) ≤ count n := by exact_mod_cast hn'
      simp only [V]; nlinarith [(Nat.cast_nonneg (count n') : (0 : ℝ) ≤ count n')]
    have h3 := hall j n'
    have h4 : -t ≤ y j n' / ω j := by
      have := mul_le_mul_of_nonneg_left h2 hε.le
      simp only [t]; simp only [z] at h3 ⊢; linarith
    rw [le_div_iff₀ (hω j)] at h4; linarith
  have h2 : -(ω i * ε * S.gen V n) ≤ S.gen (y i) n := by
    simp only [Net.gen, mul_sum, ← sum_neg_distrib]
    refine sum_le_sum fun ρ _ => ?_
    have h3 := hall i (target ρ n)
    have h4 : -(ω i * ε * (V (target ρ n) - V n)) ≤ y i (target ρ n) - y i n := by
      simp only [z] at h3
      have h5 := mul_le_mul_of_nonneg_left h3 (hω i).le
      have h6 : ω i * (y i n / ω i) = y i n := mul_div_cancel₀ _ (hω i).ne'
      have h7 : ω i * (y i (target ρ n) / ω i) = y i (target ρ n) := mul_div_cancel₀ _ (hω i).ne'
      have h8 : ω i * (y i n / ω i + ε * V n) = y i n + ω i * ε * V n := by rw [mul_add, h6]; ring
      have h9 : ω i * (y i (target ρ n) / ω i + ε * V (target ρ n))
          = y i (target ρ n) + ω i * ε * V (target ρ n) := by rw [mul_add, h7]; ring
      rw [h8, h9] at h5
      linarith
    have := mul_le_mul_of_nonneg_left h4 (S.rate_nonneg ρ n)
    linarith
  rw [hyi] at h1
  have h3 : ω i * ε * S.gen V n ≤ ω i * ε * (lam * V n) :=
    mul_le_mul_of_nonneg_left (hgV n) (mul_pos (hω i) hε).le
  have h4 : ω i * (lam * z (i, n)) < 0 := mul_neg_of_pos_of_neg (hω i) (mul_neg_of_pos_of_neg hlam hneg)
  have h5 : t = ε * V n - z (i, n) := rfl
  rw [h5] at h1
  nlinarith

/-! ## Adding one molecule -/

theorem target_add (ρ : Rx d) (S : Net d) (i : Fin d) {n : State d} (h : S.rate ρ n ≠ 0) :
    target ρ (n + e i) = target ρ n + e i := by
  have h1 := S.eq_source ρ rfl h
  have h2 : ∀ m : State d, target ρ (source ρ m) = m ∨ S.inRate ρ m = 0 := fun m => by
    by_cases h : target ρ (source ρ m) = m
    · exact Or.inl h
    · exact Or.inr (S.inRate_eq_zero ρ h)
  rcases ρ with l | l | l | ⟨l, l'⟩
  · simp only [target]; exact add_right_comm _ _ _
  all_goals
    conv_lhs => rw [h1]
    simp only [source, target]
    funext j
    simp only [Pi.add_apply, Pi.sub_apply]
    omega

/-- How the generator commutes with adding one molecule of species `i`: the additional molecule is
diluted at rate `1`, and it reacts with a molecule of species `j` at rate `a i j * n j`. -/
theorem Net.gen_add_sub (S : Net d) (u : State d → ℝ) (i : Fin d) (n : State d) :
    S.gen u (n + e i) - S.gen u n = S.gen (fun n => u (n + e i) - u n) n
      - (u (n + e i) - u n) + ∑ j, S.a i j * n j * (u (n - e j) - u (n + e i)) := by
  have h1 : ∀ ρ, S.rate ρ (n + e i) * (u (target ρ (n + e i)) - u (n + e i))
      - S.rate ρ n * (u (target ρ n) - u n)
      = S.rate ρ n * ((u (target ρ n + e i) - u (target ρ n)) - (u (n + e i) - u n))
        + (S.rate ρ (n + e i) - S.rate ρ n) * (u (target ρ (n + e i)) - u (n + e i)) := by
    intro ρ
    by_cases h : S.rate ρ n = 0
    · rw [h]; ring
    · rw [target_add ρ S i h]; ring
  have h2 : ∑ ρ, (S.rate ρ (n + e i) - S.rate ρ n) * (u (target ρ (n + e i)) - u (n + e i))
      = -(u (n + e i) - u n) + ∑ j, S.a i j * n j * (u (n - e j) - u (n + e i)) := by
    have hsub : ∀ j, n + e i - e i - e j = n - e j := fun j => by rw [add_sub_e]
    have hsub' : ∀ j, j ≠ i → n + e i - e j - e i = n - e j := fun j hj => by
      funext l
      simp only [Pi.add_apply, Pi.sub_apply]
      by_cases hl : l = i
      · subst hl; rw [e_of_ne (Ne.symm hj)]; omega
      · rw [e_of_ne hl]; omega
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [Net.rate, target, sub_self, zero_mul, sum_const_zero, zero_add, Pi.add_apply, e_apply]
    have hd : ∑ l, (((n l + if l = i then 1 else 0 : ℕ) : ℝ) - n l)
        * (u (n + e i - e l) - u (n + e i)) = -(u (n + e i) - u n) := by
      rw [sum_eq_single i]
      · simp only [ite_true, add_sub_e]; push_cast; ring
      · intro l _ hl; simp [hl]
      · exact fun h => absurd (mem_univ i) h
    have hs : ∑ l, (S.c l l * ((n l + if l = i then 1 else 0 : ℕ) : ℝ)
          * (((n l + if l = i then 1 else 0 : ℕ) : ℝ) - 1) - S.c l l * n l * ((n l : ℝ) - 1))
        * (u (n + e i - e l - e l) - u (n + e i))
        = 2 * S.c i i * n i * (u (n - e i) - u (n + e i)) := by
      rw [sum_eq_single i]
      · simp only [ite_true, hsub]; push_cast; ring
      · intro l _ hl; simp [hl]
      · exact fun h => absurd (mem_univ i) h
    have hp : ∑ l, ∑ l', ((if l < l' then S.c l l' * ((n l + if l = i then 1 else 0 : ℕ) : ℝ)
          * ((n l' + if l' = i then 1 else 0 : ℕ) : ℝ) else 0)
          - if l < l' then S.c l l' * n l * n l' else 0) * (u (n + e i - e l - e l') - u (n + e i))
        = ∑ j, (if i = j then 0 else S.c i j * n j) * (u (n - e j) - u (n + e i)) := by
      let g : Fin d → ℝ := fun j => S.c i j * n j * (u (n - e j) - u (n + e i))
      have h3 : ∀ l l', ((if l < l' then S.c l l' * ((n l + if l = i then 1 else 0 : ℕ) : ℝ)
          * ((n l' + if l' = i then 1 else 0 : ℕ) : ℝ) else 0)
          - if l < l' then S.c l l' * n l * n l' else 0) * (u (n + e i - e l - e l') - u (n + e i))
          = (if i = l then (if i < l' then g l' else 0) else 0)
            + if i = l' then (if l < i then g l else 0) else 0 := by
        intro l l'
        by_cases hl : l < l'
        · by_cases h4 : l = i
          · subst h4
            simp only [hl, hl.ne, hl.ne', ite_true, ite_false, hsub, g]; push_cast; ring
          · by_cases h5 : l' = i
            · subst h5
              simp only [hl, h4, Ne.symm h4, ite_true, ite_false, hsub' l h4, g]
              rw [S.c_symm]; push_cast; ring
            · simp only [hl, h4, h5, Ne.symm h4, Ne.symm h5, ite_true, ite_false]; push_cast; ring
        · simp only [hl, ite_false, sub_self, zero_mul]
          split_ifs <;> first | (exfalso; subst_vars; exact hl ‹_›) | ring
      simp only [h3, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
      have h4 : ∑ l, ∑ l', (if i = l then (if i < l' then g l' else 0) else 0)
          = ∑ l', if i < l' then g l' else 0 := by rw [sum_comm]; simp
      rw [h4, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy i j with h | h | h
      · simp [h, h.not_gt, h.ne, g]
      · simp [h]
      · simp [h, h.not_gt, h.ne', g]
    rw [hd, hs, hp]
    congr 1
    have h5 : ∀ j, S.a i j * n j * (u (n - e j) - u (n + e i))
        = (if i = j then 2 * S.c i i * n i * (u (n - e i) - u (n + e i)) else 0)
          + (if i = j then 0 else S.c i j * n j) * (u (n - e j) - u (n + e i)) := by
      intro j
      by_cases h : i = j
      · subst h; simp only [Net.a, ite_true]; ring
      · simp only [Net.a, h, ite_false]; ring
    simp only [h5, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
  simp only [Net.gen]
  rw [← sum_sub_distrib, sum_congr rfl fun ρ _ => h1 ρ, sum_add_distrib, h2]
  ring

/-- A Lipschitz bound for solutions of the resolvent equation. It takes the place of the coupling in the
proof of Lemma 1, in which an additional molecule survives at rate `1`. -/
theorem Net.resolvent_lipschitz (S : Net d) {lam : ℝ} (hlam : 0 < lam) {f w : State d → ℝ} {C c : ℝ} (hc : 0 ≤ c)
    (hC : ∀ n, |w n| ≤ C * (count n + 1)) (hw : ∀ n, lam * w n - S.gen w n = f n)
    (hf : ∀ i n, |f (n + e i) - f n| ≤ (lam + 1) * c) (i : Fin d) (n : State d) :
    |w (n + e i) - w n| ≤ c := by
  let y : Fin d ⊕ Fin d → State d → ℝ := fun q n =>
    match q with
    | .inl i => c - (w (n + e i) - w n)
    | .inr i => c + (w (n + e i) - w n)
  have hC0 : 0 ≤ C := by
    have := (abs_nonneg _).trans (hC 0)
    simpa [count] using this
  have hbound : ∀ i n, |w (n + e i) - w n| ≤ 3 * C * (count n + 1) := by
    intro i n
    have h1 := hC (n + e i)
    rw [count_add, count_e] at h1
    push_cast at h1
    have h2 := abs_sub (w (n + e i)) (w n)
    have h3 := hC n
    have h4 : 0 ≤ C * count n := mul_nonneg hC0 (Nat.cast_nonneg _)
    linarith
  have hgen1 : ∀ (u : State d → ℝ) n, S.gen (fun n => c - u n) n = -S.gen u n := fun u n => by
    simp only [Net.gen, ← sum_neg_distrib]; exact sum_congr rfl fun ρ _ => by ring
  have hgen2 : ∀ (u : State d → ℝ) n, S.gen (fun n => c + u n) n = S.gen u n := fun u n => by
    simp only [Net.gen]; exact sum_congr rfl fun ρ _ => by ring
  -- the equation for the difference
  have heq : ∀ i n, lam * (w (n + e i) - w n) - S.gen (fun n => w (n + e i) - w n) n
      + (w (n + e i) - w n) - ∑ j, S.a i j * n j * (w (n - e j) - w (n + e i))
      = f (n + e i) - f n := by
    intro i n
    have h1 := S.gen_add_sub w i n
    have h2 := hw (n + e i)
    have h3 := hw n
    linarith
  have hy := S.minimum_principle hlam y (fun _ => 1) (fun _ => one_pos)
    (fun q n => 1 + ∑ j, S.a (q.elim id id) j * n j) (3 * C) (by
      rintro (i | i) n <;> simp only [y] <;> have := abs_le.1 (hbound i n) <;> linarith [this.1, this.2])
    (by
      intro q n t ht hlow
      have hA : ∀ i, 0 ≤ ∑ j, S.a i j * (n j : ℝ) := fun i =>
        sum_nonneg fun j _ => mul_nonneg (S.a_nonneg i j) (Nat.cast_nonneg _)
      -- the reacting molecule leaves a state with one molecule less
      have hstep : ∀ j, 0 < n j → w (n - e j) - w n = -(w (n - e j + e j) - w (n - e j)) := by
        intro j hj; rw [sub_add_e hj]; ring
      rcases q with i | i
      · simp only [y, Sum.elim_inl, id, mul_one]
        rw [hgen1]
        have h1 : -(t * ∑ j, S.a i j * (n j : ℝ)) ≤ ∑ j, S.a i j * n j
            * (c + (w n - w (n - e j))) := by
          rw [mul_sum, ← sum_neg_distrib]
          refine sum_le_sum fun j _ => ?_
          rcases Nat.eq_zero_or_pos (n j) with h | h
          · simp [h]
          · have h2 := hlow (.inr j) (n - e j) (by have := count_sub_e h; omega)
            simp only [y, sub_add_e h, mul_one] at h2
            have := mul_le_mul_of_nonneg_left h2 (mul_nonneg (S.a_nonneg i j) (Nat.cast_nonneg (n j)))
            linarith
        have h2 : ∑ j, S.a i j * n j * (w (n - e j) - w (n + e i))
            = -∑ j, S.a i j * n j * (c + (w n - w (n - e j)))
              + (∑ j, S.a i j * (n j : ℝ)) * (c - (w (n + e i) - w n)) := by
          rw [sum_mul, ← sum_neg_distrib, ← sum_add_distrib]
          exact sum_congr rfl fun j _ => by ring
        have h3 := heq i n
        have h4 := (abs_le.1 (hf i n)).2
        rw [h2] at h3
        nlinarith [hA i]
      · simp only [y, Sum.elim_inr, id, mul_one]
        rw [hgen2]
        have h1 : -(t * ∑ j, S.a i j * (n j : ℝ)) ≤ ∑ j, S.a i j * n j
            * (c - (w n - w (n - e j))) := by
          rw [mul_sum, ← sum_neg_distrib]
          refine sum_le_sum fun j _ => ?_
          rcases Nat.eq_zero_or_pos (n j) with h | h
          · simp [h]
          · have h2 := hlow (.inl j) (n - e j) (by have := count_sub_e h; omega)
            simp only [y, sub_add_e h, mul_one] at h2
            have := mul_le_mul_of_nonneg_left h2 (mul_nonneg (S.a_nonneg i j) (Nat.cast_nonneg (n j)))
            linarith
        have h2 : ∑ j, S.a i j * n j * (w (n - e j) - w (n + e i))
            = ∑ j, S.a i j * n j * (c - (w n - w (n - e j)))
              - (∑ j, S.a i j * (n j : ℝ)) * (c + (w (n + e i) - w n)) := by
          rw [sum_mul, ← sum_sub_distrib]
          exact sum_congr rfl fun j _ => by ring
        have h3 := heq i n
        have h4 := (abs_le.1 (hf i n)).1
        rw [h2] at h3
        nlinarith [hA i])
  have h1 := hy (.inl i) n
  have h2 := hy (.inr i) n
  simp only [y] at h1 h2
  rw [abs_le]; constructor <;> linarith

theorem lipschitz_count {w : State d → ℝ} (hw : ∀ i n, |w (n + e i) - w n| ≤ 1) (n : State d) :
    |w n - w 0| ≤ count n := by
  have h : ∀ m, ∀ n : State d, count n = m → |w n - w 0| ≤ m := by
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
      have h3 := hw i (n - e i)
      rw [sub_add_e hi] at h3
      have h4 := abs_sub_le (w n) (w (n - e i)) (w 0)
      push_cast; linarith
  exact h _ n rfl

end OneSelfAnnihilationLoopTurnsSquareRootRate
