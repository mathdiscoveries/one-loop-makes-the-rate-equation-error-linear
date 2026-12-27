/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OneSelfAnnihilationLoopTurnsSquareRootRate.PatternNet

/-!
# Theorem 1(a): the lower bound

`Pattern.lower` puts Steps 1 to 5 of Section 2 of the written proof together for one value of `K`, and
`Pattern.linear` lets `K` tend to infinity.
-/

@[expose] public section

open Finset Filter

namespace OneSelfAnnihilationLoopTurnsSquareRootRate

variable {d : ℕ}

theorem le_of_sq_mul_le {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y :=
  (abs_le_of_sq_le_sq' h hy).2

/-- Step 3 of the written proof for one species `u` and its partner `v`. -/
theorem IsStationary.Ex_pres_le {S : Net d} {p : State d → ℝ} (hp : IsStationary S p) {u v : Fin d}
    (huv : u ≠ v) (hm : 0 < Ex p fun n => (n v : ℝ)) (h1 : Ex p (pr u v) ≤ 1) :
    Ex p (pres u) ≤ 6 * S.K / Ex p (fun n => (n v : ℝ)) ^ 2 + 2 / Ex p (fun n => (n v : ℝ)) := by
  have hv := hp.var_coord_le v
  set m := Ex p fun n => (n v : ℝ) with hmdef
  have ht1 : Tame fun n : State d => 4 / m ^ 2 * ((n v : ℝ) - m) ^ 2 :=
    (Tame.const _).mul (((Tame.coord v).sub (Tame.const m)).pow 2)
  have ht2 : Tame fun n : State d => 2 / m * pr u v n := (Tame.const _).mul (pr_tame u v)
  have h := hp.Ex_mono (pres_tame u) (ht1.add ht2) fun n => by
    have a1 : 0 ≤ 4 / m ^ 2 * ((n v : ℝ) - m) ^ 2 := by positivity
    have a2 : 0 ≤ 2 / m * pr u v n := mul_nonneg (by positivity) (pr_nonneg u v n)
    unfold pres
    split_ifs with h2
    · rcases le_or_gt (n v : ℝ) (m / 2) with h3 | h3
      · have : 1 ≤ 4 / m ^ 2 * ((n v : ℝ) - m) ^ 2 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          nlinarith
        linarith
      · have h4 : (1 : ℝ) ≤ n u := by exact_mod_cast h2
        have : 1 ≤ 2 / m * pr u v n := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hm]
          simp only [pr, huv, ite_false, sub_zero]
          nlinarith
        linarith
    · linarith
  rw [hp.Ex_add ht1 ht2, Ex_const_mul, Ex_const_mul] at h
  have b1 := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 4 / m ^ 2)
  have b2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 / m)
  have e : 4 / m ^ 2 * (3 * S.K / 2) = 6 * S.K / m ^ 2 := by ring
  linarith

namespace Pattern

variable {ι : Type} [Fintype ι] (P : Pattern d ι)

theorem lower {G : LoopGraph d} (h1 : ∀ t, G.Adj (P.i t) (P.a t))
    (h2 : ∀ t, G.Adj (P.a t) (P.b t)) (h3 : ∀ t, G.Adj (P.i t) (P.i (P.σ t))) {K κ η C g : ℝ}
    (hK : 0 < K) (hκ : 0 < κ) (hκK : κ ≤ K) (hη : 0 ≤ η) (hC : 0 < C) (hg : 0 < g)
    (hsum : ∑ v, P.rate κ η v = K) (hm : (1 + C) * (g * K) ≤ η * κ - 3 * C / 2) :
    Fintype.card ι * (κ - 1 - 2 * (6 / g ^ 2 + 2 / g) - 2 * (K / √C)) ≤ worstUndercount G K := by
  have hw : 0 ≤ C / K := by positivity
  have hH : 0 < (1 + K ^ 2) ^ 3 * K := by positivity
  generalize hHd : (1 + K ^ 2) ^ 3 * K = H at hH
  let S : Net d := Net.ofCoeff (P.rate κ η) (P.coeff K (C / K) H) (P.rate_pos hκ hη)
    (P.coeff_nonneg hK.le hw hH.le) (P.coeff_symm K (C / K) H)
  have hSk : S.k = P.rate κ η := rfl
  have hSa : S.a = P.coeff K (C / K) H := funext fun u => funext fun v => Net.ofCoeff_a _ _ _ u v
  have hSK : S.K = K := hsum
  obtain ⟨p, hp⟩ := exists_isStationary S
  obtain ⟨x, hx⟩ := exists_isSteady S
  have hU := le_worstUndercount_of_support (G := G) (S₀ := S)
    (fun u v h => P.coeff_pos_adj h1 h2 h3 (Net.ofCoeff_c_pos _ _ _ h)) hp hx
  rw [hSK] at hU
  refine le_trans ?_ hU
  have bp := hp.balanced
  have bx := hx.balanced
  rw [hSk, hSa] at bp bx
  have hkK : ∀ v, S.k v ≤ K := fun v => by
    rw [← hSK]; exact single_le_sum (f := S.k) (fun v _ => (S.k_pos v).le) (mem_univ v)
  have hmK : ∀ v, Ex p (fun n => (n v : ℝ)) ≤ K := fun v => (hp.Ex_coord_le v).trans (hkK v)
  -- species `a t` stays abundant
  have hma : ∀ t, g * K ≤ Ex p fun n => (n (P.a t) : ℝ) := by
    intro t
    have a1 := P.row_a bp hH.le t
    have a2 := (abs_le.1 (hp.abs_cov_le (P.a t) (P.b t))).2
    have a3 : Ex p (pr (P.a t) (P.b t)) = Ex p fun n => (n (P.a t) : ℝ) * n (P.b t) := by
      refine congrArg (Ex p) (funext fun n => ?_)
      simp only [pr, P.ab t t, ite_false, sub_zero]
    have a4 := mul_le_mul_of_nonneg_left (hmK (P.b t)) (hp.Ex_coord_nonneg (P.a t))
    rw [hSK] at a2
    have a5 : C / K * Ex p (pr (P.a t) (P.b t)) ≤ C / K * (Ex p (fun n => (n (P.a t) : ℝ)) * K + 3 * K / 2) :=
      mul_le_mul_of_nonneg_left (by rw [a3]; linarith) hw
    have a6 : C / K * (Ex p (fun n => (n (P.a t) : ℝ)) * K + 3 * K / 2)
        = C * Ex p (fun n => (n (P.a t) : ℝ)) + 3 * C / 2 := by field_simp
    have a7 : (1 + C) * (g * K) ≤ (1 + C) * Ex p fun n => (n (P.a t) : ℝ) := by linarith
    exact le_of_mul_le_mul_left a7 (by linarith)
  -- species `i t` is almost always absent
  have hP : ∀ t, Ex p (pres (P.i t)) ≤ (6 / g ^ 2 + 2 / g) / K := by
    intro t
    have hgK : 0 < g * K := by positivity
    have hm0 := hgK.trans_le (hma t)
    have a1 := P.row_i bp t
    have a2 := hp.Ex_coord_nonneg (P.i t)
    have a3 := mul_nonneg hH.le (hp.Ex_pr_nonneg (P.i t) (P.i (P.σ t)))
    have a4 : Ex p (pr (P.i t) (P.a t)) ≤ 1 := by
      refine le_of_mul_le_mul_left ?_ hK
      linarith
    refine (hp.Ex_pres_le (P.ia t t) hm0 a4).trans ?_
    rw [hSK]
    have b1 : 6 * K / Ex p (fun n => (n (P.a t) : ℝ)) ^ 2 ≤ 6 * K / (g * K) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hgK.le (hma t) 2)
    have b2 : 2 / Ex p (fun n => (n (P.a t) : ℝ)) ≤ 2 / (g * K) :=
      div_le_div_of_nonneg_left (by positivity) hgK (hma t)
    have b3 : (6 / g ^ 2 + 2 / g) / K = 6 * K / (g * K) ^ 2 + 2 / (g * K) := by field_simp
    rw [b3]; exact add_le_add b1 b2
  -- the flux through the inner edge
  have hQ : ∀ t, H * Ex p (pr (P.i t) (P.i (P.σ t))) ≤ 2 * (6 / g ^ 2 + 2 / g) := by
    intro t
    have a1 := hp.a_mul_Ex_pr_le_prob (P.i t) (P.i (P.σ t))
    rw [hSa, hSk, P.rate_i, P.rate_i] at a1
    have a2 := mul_le_mul_of_nonneg_right (P.le_coeff hK.le hw hH.le t).2
      (hp.Ex_pr_nonneg (P.i t) (P.i (P.σ t)))
    have a3 : ∀ s, κ * Ex p (pres (P.i s)) ≤ 6 / g ^ 2 + 2 / g := fun s => by
      have b1 := mul_le_mul hκK (hP s) (hp.Ex_nonneg (pres_nonneg _)) hK.le
      rwa [mul_div_cancel₀ _ hK.ne'] at b1
    linarith [a3 t, a3 (P.σ t)]
  -- the rate equation
  have hxK : ∀ v, x v ≤ K := fun v => by
    have a1 := bx.eq v
    have a2 := sum_nonneg fun w (_ : w ∈ univ) =>
      mul_nonneg (P.coeff_nonneg hK.le hw hH.le v w) (bx.g_nonneg v w)
    have a3 := hkK v
    rw [hSk] at a3
    linarith
  have hxa : ∀ t, x (P.a t) ≤ K / √C := by
    intro t
    have a1 := bx.eq (P.a t)
    have a2 := single_le_sum (f := fun w => P.coeff K (C / K) H (P.a t) w * (x (P.a t) * x w))
      (fun w _ => mul_nonneg (P.coeff_nonneg hK.le hw hH.le _ w) (bx.g_nonneg _ w)) (mem_univ (P.b t))
    have a3 := hkK (P.a t)
    rw [hSk] at a3
    have a4 := mul_le_mul_of_nonneg_right (P.le_coeff hK.le hw hH.le t).1 (bx.g_nonneg (P.a t) (P.b t))
    have a5 := P.a_le_b bx hK.le t
    have a6 := (hx.pos (P.a t)).le
    have a7 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a5 a6) hw
    have a8 : C / K * (x (P.a t) * x (P.a t)) ≤ K := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hK] at a8
    rw [le_div_iff₀ (Real.sqrt_pos.2 hC)]
    refine le_of_sq_mul_le hK.le ?_
    rw [mul_pow, Real.sq_sqrt hC.le]
    linarith
  have hxi : ∀ t, κ - 1 ≤ H * (x (P.i t) * x (P.i (P.σ t))) := by
    intro t
    have a1 := P.row_i bx t
    have a2 := P.row_i bx (P.σ t)
    rw [P.invol] at a2
    have p1 := hx.pos (P.i t)
    have p2 := hx.pos (P.i (P.σ t))
    have p3 := (hx.pos (P.a t)).le
    have b1 := mul_le_mul_of_nonneg_left (hxK (P.a (P.σ t))) (mul_nonneg hK.le p2.le)
    have b2 := mul_nonneg (mul_nonneg hK.le p1.le) p3
    have b3 : x (P.i t) ≤ (1 + K ^ 2) * x (P.i (P.σ t)) := by linarith
    have b4 := mul_le_mul_of_nonneg_left b3 (mul_nonneg hH.le p1.le)
    have b5 : H * (x (P.i t) * x (P.i (P.σ t))) ≤ K := by
      have := mul_nonneg hK.le (mul_nonneg p1.le p3)
      linarith
    have b6 := mul_le_mul_of_nonneg_left b5 (by positivity : 0 ≤ 1 + K ^ 2)
    have b7 : (1 + K ^ 2) * x (P.i t) ≤ 1 := by
      refine le_of_sq_mul_le zero_le_one ?_
      have : (1 + K ^ 2) * K * ((1 + K ^ 2) * x (P.i t)) ^ 2 ≤ (1 + K ^ 2) * K * 1 ^ 2 := by
        calc _ = H * x (P.i t) * x (P.i t) := by rw [← hHd]; ring
          _ ≤ _ := by linarith
      exact le_of_mul_le_mul_left this (by positivity)
    have b8 := mul_le_mul_of_nonneg_left (hxK (P.a t)) (mul_nonneg hK.le p1.le)
    linarith
  -- both totals
  have c1 := P.sgn_balance bp
  have c2 := P.sgn_balance bx
  have c3 := P.sgn_le bp
  have c4 := P.le_sgn bx
  rw [hp.meanTotal_eq, odeTotal]
  have c5 : ∑ t : ι, (κ - 1 - 2 * (6 / g ^ 2 + 2 / g) - 2 * (K / √C))
      ≤ ∑ t, (H * (x (P.i t) * x (P.i (P.σ t))) - H * Ex p (pr (P.i t) (P.i (P.σ t)))
        - 2 * x (P.a t)) :=
    sum_le_sum fun t _ => by linarith [hxi t, hQ t, hxa t]
  rw [sum_const, card_univ, nsmul_eq_mul, sum_sub_distrib, sum_sub_distrib] at c5
  rw [mul_sum] at c4
  linarith

/-- Theorem 1(a) for the common description of its four graphs. -/
theorem linear [Nonempty ι] {G : LoopGraph d} (h1 : ∀ t, G.Adj (P.i t) (P.a t))
    (h2 : ∀ t, G.Adj (P.a t) (P.b t)) (h3 : ∀ t, G.Adj (P.i t) (P.i (P.σ t))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K : ℝ in atTop, (1 / 3 - ε) * K ≤ worstUndercount G K := by
  set r : ℝ := (Fintype.card ι : ℝ) with hr
  have hr1 : 1 ≤ r := by
    rw [hr]; exact_mod_cast Fintype.card_pos
  have hr0 : 0 < r := by linarith
  set O := ∑ v, P.out v with hO
  have hO0 : 0 ≤ O := sum_nonneg fun v _ => P.out_nonneg v
  let η : ℝ := min 1 ε
  have hη : 0 < η := lt_min one_pos hε
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηε : η ≤ ε := min_le_right _ _
  let C : ℝ := (6 * r / ε) ^ 2
  have hC : 0 < C := by positivity
  have hsC : √C = 6 * r / ε := Real.sqrt_sq (by positivity)
  let g : ℝ := η / (20 * r * (1 + C))
  have hg : 0 < g := by positivity
  let c0 : ℝ := O + r * (1 + 2 * (6 / g ^ 2 + 2 / g))
  filter_upwards [eventually_ge_atTop (2 * O), eventually_gt_atTop 0,
    eventually_ge_atTop (30 * C * r / η), eventually_ge_atTop (3 * c0 / ε)] with K e1 hK e2 e3
  let κ : ℝ := (K - O) / (r * (3 + 2 * η))
  have hden : 0 < r * (3 + 2 * η) := by positivity
  have hrκ : r * ((3 + 2 * η) * κ) = K - O := by simp only [κ]; field_simp
  have hκ1 : K / (10 * r) ≤ κ := by
    rw [div_le_div_iff₀ (by positivity) hden]
    have a1 : r * (3 + 2 * η) ≤ r * 5 := mul_le_mul_of_nonneg_left (by linarith) hr0.le
    have a2 := mul_le_mul_of_nonneg_left a1 hK.le
    have a3 : K / 2 * (10 * r) ≤ (K - O) * (10 * r) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hκ : 0 < κ := lt_of_lt_of_le (by positivity) hκ1
  have hκK : κ ≤ K := by
    have a1 : 1 * κ ≤ r * (3 + 2 * η) * κ := mul_le_mul_of_nonneg_right (by nlinarith) hκ.le
    linarith
  have hsum : ∑ v, P.rate κ η v = K := by
    rw [P.sum_rate, ← hr, hrκ]; ring
  have hm : (1 + C) * (g * K) ≤ η * κ - 3 * C / 2 := by
    have a1 : (1 + C) * (g * K) = η * K / (20 * r) := by simp only [g]; field_simp
    have a2 := mul_le_mul_of_nonneg_left hκ1 hη.le
    have a3 : η * (K / (10 * r)) = η * K / (20 * r) + η * K / (20 * r) := by field_simp; ring
    have a4 : 3 * C / 2 ≤ η * K / (20 * r) := by
      rw [div_le_iff₀ hη] at e2
      rw [div_le_div_iff₀ two_pos (by positivity)]
      linarith
    linarith
  have h := P.lower h1 h2 h3 hK hκ hκK hη.le hC hg hsum hm
  refine le_trans ?_ h
  rw [← hr, hsC]
  have b1 : K / (6 * r / ε) = ε * K / (6 * r) := by field_simp
  have b2 : r * (2 * (ε * K / (6 * r))) = ε * K / 3 := by field_simp; ring
  have b3 : c0 ≤ ε * K / 3 := by
    rw [div_le_iff₀ hε] at e3; linarith
  have b4 : (1 / 3 - ε / 3) * (K - O) ≤ r * κ := by
    have a1 : r * κ * (3 + 2 * η) = K - O := by rw [← hrκ]; ring
    have a2 : (1 / 3 - ε / 3) * (3 + 2 * η) ≤ 1 := by nlinarith
    have a3 : 0 ≤ r * κ := by positivity
    rw [← a1]
    nlinarith
  have b5 : (1 / 3 - ε / 3) * (K - O) ≥ (1 / 3 - ε / 3) * K - O := by nlinarith
  rw [b1]
  have b6 : r * (κ - 1 - 2 * (6 / g ^ 2 + 2 / g) - 2 * (ε * K / (6 * r)))
      = r * κ - r * (1 + 2 * (6 / g ^ 2 + 2 / g)) - r * (2 * (ε * K / (6 * r))) := by ring
  rw [b6, b2]
  simp only [c0] at b3
  linarith

end Pattern

end OneSelfAnnihilationLoopTurnsSquareRootRate
