/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OneSelfAnnihilationLoopTurnsSquareRootRate.PatternNet
public import OneSelfAnnihilationLoopTurnsSquareRootRate.Tail

/-!
# Theorem 1(b): a centre with a loop and two neighbours

A vertex `c` with a loop and two neighbours `b`, `j`. The construction keeps the three main pair-removal
rates of Section 3 of the written proof: those of `c` with `b`, with `j` and with itself. Every other
pair-removal rate is zero, also for further edges between `b` and `j` and further loops. The other vertices have
synthesis rate `1`, and the synthesis rate of `b` makes the sum equal to `K`. `Centre.flux_lower` is Steps 2 and
3 there, `Centre.ode_upper` is Step 4, and `Centre.linear` gives a constant `c₀` with
`K / 6728 - c₀ ≤ Under_G(K)` for all large `K`, if `G` has the edges `c b` and `c j` and the loop at `c`.
-/

@[expose] public section

open Finset Filter

namespace OneSelfAnnihilationLoopTurnsSquareRootRate

variable {d : ℕ}

/-- Three different vertices. -/
structure Centre (d : ℕ) where
  c : Fin d
  b : Fin d
  j : Fin d
  cb : c ≠ b
  cj : c ≠ j
  bj : b ≠ j

namespace Centre

variable (P : Centre d)

/-- The indicator of the other vertices. -/
def out (v : Fin d) : ℝ := if v = P.c ∨ v = P.b ∨ v = P.j then 0 else 1

theorem out_nonneg (v : Fin d) : 0 ≤ P.out v := by unfold out; split_ifs <;> norm_num

/-- The number of the other vertices, as a real number. -/
def outs : ℝ := ∑ v, P.out v

theorem outs_nonneg : 0 ≤ P.outs := sum_nonneg fun v _ => P.out_nonneg v

/-- The synthesis rates: `K / 4` at `c`, `(1 - ε) K / 4` at `j`, `1` at every other vertex except `b`, and at
`b` the rest of `K`. -/
noncomputable def rate (K ε : ℝ) (v : Fin d) : ℝ :=
  P.out v + K / 4 * ind P.c v + (1 - ε) * K / 4 * ind P.j v + (K / 2 + ε * K / 4 - P.outs) * ind P.b v

/-- The coefficients of the rate equations: `1` for `c` and `b`, `H` for `c` and `j`, `2 K` for `c` with itself,
and `0` for all other pairs. -/
def coeff (K H : ℝ) (u v : Fin d) : ℝ :=
  (ind P.c u * ind P.b v + ind P.b u * ind P.c v) + H * (ind P.c u * ind P.j v + ind P.j u * ind P.c v)
    + 2 * K * (ind P.c u * ind P.c v)

theorem coeff_nonneg {K H : ℝ} (hK : 0 ≤ K) (hH : 0 ≤ H) (u v : Fin d) : 0 ≤ P.coeff K H u v := by
  have h := fun s => ind_nonneg (d := d) s
  have := mul_nonneg (h P.c u) (h P.b v)
  have := mul_nonneg (h P.b u) (h P.c v)
  have := mul_nonneg (h P.c u) (h P.j v)
  have := mul_nonneg (h P.j u) (h P.c v)
  have := mul_nonneg (h P.c u) (h P.c v)
  unfold coeff; positivity

theorem coeff_symm (K H : ℝ) (u v : Fin d) : P.coeff K H u v = P.coeff K H v u := by
  unfold coeff; ring

theorem coeff_pos_adj {G : LoopGraph d} (h1 : G.Adj P.c P.b) (h2 : G.Adj P.c P.j) (h3 : G.Adj P.c P.c)
    {K H : ℝ} {u v : Fin d} (h : 0 < P.coeff K H u v) : G.Adj u v := by
  by_contra hn
  refine h.ne' ?_
  have key : ∀ s s' : Fin d, G.Adj s s' → ind s u * ind s' v = 0 := fun s s' hs => by
    unfold ind
    split_ifs with e1 e2 <;> simp
    exact hn (e1 ▸ e2 ▸ hs)
  rw [coeff, key _ _ h1, key _ _ (G.symm _ _ h1), key _ _ h2, key _ _ (G.symm _ _ h2), key _ _ h3]
  ring

theorem rate_pos {K ε : ℝ} (hK : 0 < K) (hK2 : 4 * P.outs ≤ K) (h0 : 0 < ε) (h1 : ε < 1) (v : Fin d) :
    0 < P.rate K ε v := by
  have hb : 0 < K / 2 + ε * K / 4 - P.outs := by
    have := mul_pos h0 hK
    linarith
  have hj : 0 < (1 - ε) * K / 4 := by
    have := mul_pos (sub_pos.2 h1) hK
    linarith
  have i1 := ind_nonneg P.c v
  have i2 := ind_nonneg P.j v
  have i3 := ind_nonneg P.b v
  have i4 := P.out_nonneg v
  have hc : 0 < K / 4 := by linarith
  have j1 := mul_nonneg hc.le i1
  have j2 := mul_nonneg hj.le i2
  have j3 := mul_nonneg hb.le i3
  unfold rate
  by_cases h : v = P.c ∨ v = P.b ∨ v = P.j
  · rcases h with h | h | h
    · have e : ind P.c v = 1 := by rw [h, ind_self]
      rw [e]; linarith
    · have e : ind P.b v = 1 := by rw [h, ind_self]
      rw [e]; linarith
    · have e : ind P.j v = 1 := by rw [h, ind_self]
      rw [e]; linarith
  · have : P.out v = 1 := by unfold out; rw [ite_eq_right h]
    linarith

theorem sum_rate_mul (K ε : ℝ) (φ : Fin d → ℝ) : ∑ v, φ v * P.rate K ε v
    = ∑ v, φ v * P.out v + K / 4 * φ P.c + (1 - ε) * K / 4 * φ P.j
      + (K / 2 + ε * K / 4 - P.outs) * φ P.b := by
  have h : ∀ (c : ℝ) (u : Fin d), ∑ v, φ v * (c * ind u v) = c * φ u := fun c u => by
    rw [← sum_mul_ind φ u, mul_sum]; exact sum_congr rfl fun v _ => by ring
  simp only [rate, mul_add, sum_add_distrib, h]

/-- A sum over ordered pairs, weighted with the coefficients. -/
theorem sum_coeff (K H : ℝ) (φ : Fin d → ℝ) {g : Fin d → Fin d → ℝ} (hg : ∀ u v, g u v = g v u) :
    ∑ v, ∑ w, φ v * (P.coeff K H v w * g v w)
      = (φ P.c + φ P.b) * g P.c P.b + H * (φ P.c + φ P.j) * g P.c P.j + 2 * K * φ P.c * g P.c P.c := by
  have h4 : ∀ v u, φ v * (P.coeff K H v u * g v u)
      = 1 * (φ v * (ind P.c v * ind P.b u * g v u)) + 1 * (φ v * (ind P.b v * ind P.c u * g v u))
        + H * (φ v * (ind P.c v * ind P.j u * g v u)) + H * (φ v * (ind P.j v * ind P.c u * g v u))
        + 2 * K * (φ v * (ind P.c v * ind P.c u * g v u)) := by
    intro v u; unfold coeff; ring
  have h6 : ∀ (c : ℝ) (u u' : Fin d), ∑ v, ∑ l, c * (φ v * (ind u v * ind u' l * g v l))
      = c * (φ u * g u u') := fun c u u' => by
    rw [← sum_sum_ind φ g u u', mul_sum]
    exact sum_congr rfl fun v _ => by rw [mul_sum]
  simp only [h4, sum_add_distrib, h6]
  rw [hg P.b P.c, hg P.j P.c]
  ring

theorem balance {K ε H : ℝ} {m : Fin d → ℝ} {g : Fin d → Fin d → ℝ}
    (h : Balanced (P.rate K ε) (P.coeff K H) m g) (φ : Fin d → ℝ) :
    ∑ v, φ v * P.out v + K / 4 * φ P.c + (1 - ε) * K / 4 * φ P.j + (K / 2 + ε * K / 4 - P.outs) * φ P.b
      = ∑ v, φ v * m v + ((φ P.c + φ P.b) * g P.c P.b + H * (φ P.c + φ P.j) * g P.c P.j
        + 2 * K * φ P.c * g P.c P.c) := by
  rw [← P.sum_rate_mul, h.sum φ, P.sum_coeff K H φ h.symm]

section Rows

variable {K ε H : ℝ} {m : Fin d → ℝ} {g : Fin d → Fin d → ℝ}
  (h : Balanced (P.rate K ε) (P.coeff K H) m g)
include h

theorem rows : K / 4 = m P.c + g P.c P.b + H * g P.c P.j + 2 * K * g P.c P.c ∧
    (1 - ε) * K / 4 = m P.j + H * g P.c P.j ∧
    K / 2 + ε * K / 4 - P.outs = m P.b + g P.c P.b := by
  have h5 : ∀ (u : Fin d) (f : Fin d → ℝ), ∑ v, ind u v * f v = f u := fun u f => by
    rw [← sum_mul_ind f]; exact sum_congr rfl fun v _ => mul_comm _ _
  have oc : P.out P.c = 0 := by simp [out]
  have ob : P.out P.b = 0 := by simp [out]
  have oj : P.out P.j = 0 := by simp [out]
  have h1 := P.balance h (ind P.c)
  have h2 := P.balance h (ind P.j)
  have h3 := P.balance h (ind P.b)
  simp only [h5, oc, ob, oj, ind_self, ind_ne P.cb, ind_ne P.cb.symm, ind_ne P.cj, ind_ne P.cj.symm,
    ind_ne P.bj, ind_ne P.bj.symm] at h1 h2 h3
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The weights `-1` on the centre and `1` on all other species. -/
def sgn (v : Fin d) : ℝ := if v = P.c then -1 else 1

/-- The balance of `T - 2 N_c`, in place of `N_b - N_c + N_j` in Step 1 of the written proof. -/
theorem total : ∑ v, m v = P.outs + (K / 2 + ε * K / 4 - P.outs) - K / 4 + (1 - ε) * K / 4
    + 2 * m P.c + 2 * K * g P.c P.c := by
  have h1 := P.balance h P.sgn
  have e1 : P.sgn P.c = -1 := by simp [sgn]
  have e2 : P.sgn P.b = 1 := by simp [sgn, P.cb.symm]
  have e3 : P.sgn P.j = 1 := by simp [sgn, P.cj.symm]
  have e4 : ∑ v, P.sgn v * P.out v = P.outs := sum_congr rfl fun v _ => by
    unfold sgn out; split_ifs <;> simp_all
  have e5 : ∑ v, P.sgn v * m v = ∑ v, m v - 2 * m P.c := by
    have : ∀ v, P.sgn v * m v = m v - 2 * (m v * ind P.c v) := fun v => by
      unfold sgn ind; split_ifs <;> ring
    simp only [this, sum_sub_distrib, ← mul_sum, sum_mul_ind]
  rw [e1, e2, e3, e4, e5] at h1
  linarith

end Rows

/-! ### The stochastic side -/

/-- The indicator of `N_c = N_j + 1`. -/
def one (n : State d) : ℝ := if n P.c = n P.j + 1 then 1 else 0

/-- The indicator of `N_c ≥ N_j + 2`. -/
def two (n : State d) : ℝ := if n P.j + 2 ≤ n P.c then 1 else 0

theorem one_tame : Tame P.one := (Tame.const 1).ite _ (Tame.const 0)

theorem two_tame : Tame P.two := (Tame.const 1).ite _ (Tame.const 0)

theorem two_mem (n : State d) : 0 ≤ P.two n ∧ P.two n ≤ 1 := by
  unfold two; split_ifs <;> norm_num

theorem pr_self (u : Fin d) (n : State d) : pr u u n = (n u : ℝ) * ((n u : ℝ) - 1) := by
  simp only [pr, ite_true]; ring

/-- The balance of the indicator of `N_c ≥ N_j + 2` in Step 3 of the written proof. -/
theorem gen_two_ge {S : Net d} {K H : ℝ} (hK : 0 ≤ K) (ha : S.a = P.coeff K H) (n : State d) :
    S.k P.c * P.one n - ((S.k P.j / 2 + 1 + 3 * K) * pr P.c P.c n + tail K n) ≤ S.gen P.two n := by
  rw [S.gen_symm, ha]
  obtain ⟨t0, t1⟩ := P.two_mem n
  have hq0 := pr_nonneg P.c P.c n
  have hq : 2 * P.two n ≤ pr P.c P.c n := by
    unfold two
    split_ifs with h
    · have : (2 : ℝ) ≤ n P.c := by exact_mod_cast (by omega : 2 ≤ n P.c)
      rw [pr_self]; nlinarith
    · linarith
  have hq2 : (n P.c : ℝ) * P.two n ≤ pr P.c P.c n := by
    unfold two
    split_ifs with h
    · have : (2 : ℝ) ≤ n P.c := by exact_mod_cast (by omega : 2 ≤ n P.c)
      rw [pr_self]; nlinarith
    · linarith
  have h1 : S.k P.c * P.one n - S.k P.j * P.two n ≤ ∑ v, S.k v * (P.two (n + e v) - P.two n) := by
    have h2 : ∀ v, S.k P.c * P.one n * ind P.c v - S.k P.j * P.two n * ind P.j v
        ≤ S.k v * (P.two (n + e v) - P.two n) := by
      intro v
      by_cases hc : v = P.c
      · subst hc
        rw [ind_self, ind_ne P.cj, mul_one, mul_zero, sub_zero]
        refine mul_le_mul_of_nonneg_left ?_ (S.k_pos _).le
        simp only [two, one, Pi.add_apply, e_self, e_of_ne P.cj.symm]
        split_ifs <;> first | omega | norm_num
      · by_cases hj : v = P.j
        · subst hj
          rw [ind_self, ind_ne P.cj.symm, mul_one, mul_zero, zero_sub, ← mul_neg]
          refine mul_le_mul_of_nonneg_left ?_ (S.k_pos _).le
          have := (P.two_mem (n + e P.j)).1
          linarith
        · have : P.two (n + e v) = P.two n := by
            simp only [two, Pi.add_apply, e_of_ne (Ne.symm hc), e_of_ne (Ne.symm hj), add_zero]
          rw [this, ind_ne hc, ind_ne hj]; simp
    refine le_trans (le_of_eq ?_) (sum_le_sum fun v _ => h2 v)
    rw [sum_sub_distrib, sum_mul_ind (fun _ => _), sum_mul_ind (fun _ => _)]
  have h3 : -((n P.c : ℝ) * P.two n) ≤ ∑ v, (n v : ℝ) * (P.two (n - e v) - P.two n) := by
    have h2 : ∀ v, -((n P.c : ℝ) * P.two n) * ind P.c v ≤ (n v : ℝ) * (P.two (n - e v) - P.two n) := by
      intro v
      by_cases hc : v = P.c
      · subst hc
        rw [ind_self, mul_one, ← mul_neg]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have := (P.two_mem (n - e P.c)).1
        linarith
      · rw [ind_ne hc, mul_zero]
        refine mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 ?_)
        simp only [two, Pi.sub_apply, e_of_ne (Ne.symm hc), Nat.sub_zero]
        split_ifs <;> first | omega | norm_num
    refine le_trans (le_of_eq ?_) (sum_le_sum fun v _ => h2 v)
    rw [sum_mul_ind (fun _ => _)]
  have h4 := P.sum_coeff K H (fun _ => 1)
    (g := fun v w => pr v w n * (P.two (n - e v - e w) - P.two n)) fun u v => by
      rw [pr_symm, sub_e_comm]
  have h5 : pr P.c P.j n * (P.two (n - e P.c - e P.j) - P.two n) = 0 := by
    by_cases h : 1 ≤ n P.c ∧ 1 ≤ n P.j
    · have : P.two (n - e P.c - e P.j) = P.two n := by
        simp only [two, Pi.sub_apply, e_self, e_of_ne P.cj, e_of_ne P.cj.symm, Nat.sub_zero]
        exact if_congr (by omega) rfl rfl
      rw [this, sub_self, mul_zero]
    · have : pr P.c P.j n = 0 := by
        have : n P.c = 0 ∨ n P.j = 0 := by omega
        rcases this with h | h <;> simp [pr, P.cj, h]
      rw [this, zero_mul]
  have h6 : -(2 * K * pr P.c P.c n + tail K n)
      ≤ pr P.c P.b n * (P.two (n - e P.c - e P.b) - P.two n) := by
    have a1 := (P.two_mem (n - e P.c - e P.b)).1
    have a2 := pr_nonneg P.c P.b n
    have a3 := mul_nonneg a2 a1
    have a4 : pr P.c P.b n * P.two n ≤ 2 * K * pr P.c P.c n + tail K n := by
      have b1 := mul_le_tail hK n P.c P.b
      have b2 := mul_le_mul_of_nonneg_left hq2 (by positivity : 0 ≤ 2 * K)
      have b3 := tail_nonneg K n
      have b4 : pr P.c P.b n = (n P.c : ℝ) * n P.b := by simp [pr, P.cb]
      have b5 := mul_le_mul_of_nonneg_right b1 t0
      have b6 := mul_le_mul_of_nonneg_left t1 b3
      rw [b4]; linarith
    linarith
  have h7 : -pr P.c P.c n ≤ pr P.c P.c n * (P.two (n - e P.c - e P.c) - P.two n) := by
    have a1 := (P.two_mem (n - e P.c - e P.c)).1
    have := mul_le_mul_of_nonneg_left (by linarith : -1 ≤ P.two (n - e P.c - e P.c) - P.two n) hq0
    linarith
  have h8 := mul_le_mul_of_nonneg_left h7 hK
  have h9 : ∑ v, ∑ w, P.coeff K H v w * pr v w n * (P.two (n - e v - e w) - P.two n)
      = ∑ v, ∑ w, 1 * (P.coeff K H v w * (pr v w n * (P.two (n - e v - e w) - P.two n))) :=
    sum_congr rfl fun v _ => sum_congr rfl fun w _ => by ring
  rw [h9, h4, h5]
  have h10 := mul_le_mul_of_nonneg_left hq (S.k_pos P.j).le
  linarith

theorem centre_le (n : State d) : (n P.c : ℝ) ≤ P.one n + pr P.c P.c n + pr P.c P.j n := by
  have h1 := pr_nonneg P.c P.c n
  have h2 : pr P.c P.j n = (n P.c : ℝ) * n P.j := by simp [pr, P.cj]
  have h0 : (0 : ℝ) ≤ n P.c := Nat.cast_nonneg _
  have h3 : 0 ≤ P.one n := by unfold one; split_ifs <;> norm_num
  rw [h2]
  rcases Nat.eq_zero_or_pos (n P.j) with h | h
  · rcases Nat.lt_or_ge (n P.c) 2 with h4 | h4
    · have : n P.c = 0 ∨ n P.c = 1 := by omega
      rcases this with h5 | h5
      · simp only [h5, Nat.cast_zero, zero_mul, add_zero]; linarith
      · have : P.one n = 1 := by simp [one, h, h5]
        rw [this]; simp only [h5, h]; push_cast; linarith
    · have : (2 : ℝ) ≤ n P.c := by exact_mod_cast h4
      rw [pr_self] at h1 ⊢
      simp only [h, Nat.cast_zero, mul_zero]
      nlinarith
  · have : (1 : ℝ) ≤ n P.j := by exact_mod_cast h
    nlinarith

/-- Steps 2 and 3 of Section 3 of the written proof, with explicit constants. -/
theorem flux_lower {S : Net d} {p : State d → ℝ} (hp : IsStationary S p) {K ε H : ℝ} (hK : 1 ≤ K)
    (hSK : S.K = K) (hk : S.k = P.rate K ε) (ha : S.a = P.coeff K H) (hε : 0 ≤ ε) (hH : K ^ 2 ≤ H) :
    ε * K / 58 - 82 ≤ 2 * K * Ex p (pr P.c P.c) := by
  have hK0 : 0 < K := by linarith
  have bp := hp.balanced
  rw [hk, ha] at bp
  obtain ⟨r1, r2, -⟩ := P.rows bp
  set q := Ex p (pr P.c P.c) with hq
  have hq0 : 0 ≤ q := hp.Ex_pr_nonneg _ _
  have hmj := hp.Ex_coord_nonneg P.j
  have hmc := hp.Ex_coord_nonneg P.c
  have hcb := hp.Ex_pr_nonneg P.c P.b
  have hcj := hp.Ex_pr_nonneg P.c P.j
  have hcj' := mul_le_mul_of_nonneg_right hH hcj
  have hεK := mul_nonneg hε hK0.le
  have hHcj := mul_nonneg ((sq_nonneg K).trans hH) hcj
  have hq8 : q ≤ 1 / 8 := by
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 * K)
    linarith
  have hτ : Ex p (tail K) ≤ 90 := by rw [← hSK]; exact hp.Ex_tail_le (hSK ▸ hK)
  have hτ0 : 0 ≤ Ex p (tail K) := hp.Ex_nonneg (tail_nonneg K)
  have hkc : S.k P.c = K / 4 := by rw [hk]; simp [rate, out, ind_self, ind_ne P.cb, ind_ne P.cj]
  have hkj : S.k P.j ≤ K / 4 := by
    rw [hk]
    simp only [rate, out, ind_self, ind_ne P.cj.symm, ind_ne P.bj.symm, or_true, ite_true]
    linarith
  -- the balance of the indicator
  have f1 : K / 4 * Ex p P.one ≤ (S.k P.j / 2 + 1 + 3 * K) * q + Ex p (tail K) := by
    have t1 : Tame fun n => S.k P.c * P.one n := (Tame.const _).mul P.one_tame
    have t2 : Tame fun n => (S.k P.j / 2 + 1 + 3 * K) * pr P.c P.c n := (Tame.const _).mul (pr_tame _ _)
    have h := hp.nonpos_of_le_gen P.two_tame (t1.sub (t2.add (tail_tame K)))
      (P.gen_two_ge hK0.le ha)
    rw [hp.Ex_sub t1 (t2.add (tail_tame K)), hp.Ex_add t2 (tail_tame K), Ex_const_mul, Ex_const_mul,
      hkc] at h
    linarith
  have f2 : Ex p (fun n => (n P.c : ℝ)) ≤ Ex p P.one + q + Ex p (pr P.c P.j) := by
    have t1 := P.one_tame.add (pr_tame P.c P.c)
    have h := hp.Ex_mono (Tame.coord P.c) (t1.add (pr_tame P.c P.j)) P.centre_le
    rwa [hp.Ex_add t1 (pr_tame _ _), hp.Ex_add P.one_tame (pr_tame _ _)] at h
  have f3 : Ex p (pr P.c P.b) ≤ 2 * K * Ex p (fun n => (n P.c : ℝ)) + Ex p (tail K) := by
    have t1 : Tame fun n : State d => 2 * K * (n P.c : ℝ) := (Tame.const _).mul (Tame.coord _)
    have h := hp.Ex_mono (pr_tame P.c P.b) (t1.add (tail_tame K)) fun n => by
      have := mul_le_tail hK0.le n P.c P.b
      simpa [pr, P.cb] using this
    rwa [hp.Ex_add t1 (tail_tame K), Ex_const_mul] at h
  -- the bound for `E[N_c]`
  have f4 : K * Ex p (fun n => (n P.c : ℝ)) ≤ 27 / 2 * K * q + 361 := by
    have b1 := mul_le_mul_of_nonneg_left f2 hK0.le
    have b2 : (S.k P.j / 2 + 1 + 3 * K) * q ≤ (25 / 8 * K + 1) * q :=
      mul_le_mul_of_nonneg_right (by linarith) hq0
    have b3 : K * Ex p (pr P.c P.j) ≤ 1 / 4 := by
      refine le_of_mul_le_mul_left ?_ hK0
      linarith
    linarith
  have f5 : Ex p (fun n => (n P.c : ℝ)) ≤ K * Ex p (fun n => (n P.c : ℝ)) :=
    le_mul_of_one_le_left hmc hK
  have f6 : Ex p (fun n => (n P.c : ℝ)) ≤ 363 := by
    refine le_of_mul_le_mul_left ?_ hK0
    have := mul_le_mul_of_nonneg_left hq8 hK0.le
    linarith
  linarith

/-- Step 4 of Section 3 of the written proof, with explicit constants. -/
theorem ode_upper {S : Net d} {x : Fin d → ℝ} (hx : IsSteady S x) {K ε H : ℝ}
    (hk : S.k = P.rate K ε) (ha : S.a = P.coeff K H) (h0 : 0 < ε) (h1 : ε < 1) (hK1 : 1 ≤ K)
    (hK : 8 * (P.outs + 2) ≤ K) (hH : K * (1 + K + 2 * K ^ 2) ≤ H) :
    x P.c ≤ 1 ∧ 2 * K * (x P.c * x P.c) ≤ K * ε ^ 2 / 2 + 4 * (P.outs + 2) + 8 * (P.outs + 2) ^ 2 := by
  have hK0 : 0 < K := by linarith
  have hO := P.outs_nonneg
  have bx := hx.balanced
  rw [hk, ha] at bx
  obtain ⟨r1, r2, r3⟩ := P.rows bx
  have pc := hx.pos P.c
  have pj := hx.pos P.j
  have pb := hx.pos P.b
  have hεK := mul_pos h0 hK0
  have hεK1 : ε * K ≤ K := by nlinarith
  have hcb := mul_pos pc pb
  have hbK : x P.b ≤ K := by linarith
  have hcK : x P.c ≤ K := by
    have a1 := mul_pos hK0 (mul_pos pc pc)
    have a2 : 0 ≤ H := (by positivity : 0 ≤ K * (1 + K + 2 * K ^ 2)).trans hH
    have a3 := mul_nonneg a2 (mul_pos pc pj).le
    linarith
  have hj1 : x P.j ≤ 1 := by
    by_contra hcon
    push Not at hcon
    have a1 : H * x P.c ≤ K := by
      have b1 : H * (x P.c * 1) ≤ H * (x P.c * x P.j) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcon.le pc.le)
          ((by positivity : 0 ≤ K * (1 + K + 2 * K ^ 2)).trans hH)
      linarith
    have a2 := mul_le_mul_of_nonneg_right hH pc.le
    have a3 : (1 + K + 2 * K ^ 2) * x P.c ≤ 1 := by
      refine le_of_mul_le_mul_left ?_ hK0
      linarith
    have a4 := mul_le_mul_of_nonneg_left hbK pc.le
    have a5 := mul_le_mul_of_nonneg_left hcK (mul_pos hK0 pc).le
    linarith
  have s1 : x P.c * x P.b ≤ ε * K / 4 + 1 := by
    have := mul_pos hK0 (mul_pos pc pc)
    linarith
  have s2 : K / 2 - P.outs - 1 ≤ x P.b := by linarith
  have s3 := mul_le_mul_of_nonneg_left s2 pc.le
  have s4 : x P.c ≤ 1 := by
    by_contra hcon
    push Not at hcon
    have : 1 * (K / 2 - P.outs - 1) < x P.c * (K / 2 - P.outs - 1) :=
      mul_lt_mul_of_pos_right hcon (by linarith)
    linarith
  refine ⟨s4, ?_⟩
  have s5 : K * x P.c ≤ ε * K / 2 + 2 * (P.outs + 2) := by
    have := mul_le_mul_of_nonneg_left s4 hO
    linarith
  set A := P.outs + 2 with hA
  have hA0 : 0 < A := by linarith
  have s6 : (K * x P.c) ^ 2 ≤ (ε * K / 2 + 2 * A) ^ 2 := pow_le_pow_left₀ (mul_pos hK0 pc).le s5 2
  refine le_of_mul_le_mul_left ?_ hK0
  have s7 : ε * K * A ≤ K * A := mul_le_mul_of_nonneg_right hεK1 hA0.le
  have s8 : 1 * A ^ 2 ≤ K * A ^ 2 := mul_le_mul_of_nonneg_right hK1 (sq_nonneg A)
  nlinarith

end Centre

/-- Theorem 1(b) of the written proof with an additive constant in place of the limit. -/
theorem Centre.linear (P : Centre d) {G : LoopGraph d} (h1 : G.Adj P.c P.b) (h2 : G.Adj P.c P.j)
    (h3 : G.Adj P.c P.c) :
    ∃ c₀ : ℝ, ∀ᶠ K : ℝ in atTop, 1 / 6728 * K - c₀ ≤ worstUndercount G K := by
  have hO := P.outs_nonneg
  refine ⟨84 + 4 * (P.outs + 2) + 8 * (P.outs + 2) ^ 2, ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (8 * (P.outs + 2))] with K hK1 hK2
  have hK0 : 0 < K := by linarith
  have e0 : (0 : ℝ) < 1 / 58 := by norm_num
  have e1 : (1 / 58 : ℝ) < 1 := by norm_num
  let H : ℝ := K * (1 + K + 2 * K ^ 2)
  have hH : 0 ≤ H := by positivity
  let S : Net d := Net.ofCoeff (P.rate K (1 / 58)) (P.coeff K H) (P.rate_pos hK0 (by linarith) e0 e1)
    (P.coeff_nonneg hK0.le hH) (P.coeff_symm K H)
  have hSk : S.k = P.rate K (1 / 58) := rfl
  have hSa : S.a = P.coeff K H := funext fun u => funext fun v => Net.ofCoeff_a _ _ _ u v
  have hSK : S.K = K := by
    have h := P.sum_rate_mul K (1 / 58) fun _ => 1
    simp only [one_mul, mul_one] at h
    change ∑ v, P.rate K (1 / 58) v = K
    rw [h, ← Centre.outs]; ring
  obtain ⟨p, hp⟩ := exists_isStationary S
  obtain ⟨x, hx⟩ := exists_isSteady S
  have hU := le_worstUndercount_of_support (G := G) (S₀ := S)
    (fun u v h => P.coeff_pos_adj h1 h2 h3 (Net.ofCoeff_c_pos _ _ _ h)) hp hx
  rw [hSK] at hU
  refine le_trans ?_ hU
  have f := P.flux_lower hp hK1 hSK hSk hSa e0.le (H := H) (by simp only [H]; nlinarith [sq_nonneg K])
  obtain ⟨o1, o2⟩ := P.ode_upper hx hSk hSa e0 e1 hK1 hK2 le_rfl
  have bp := hp.balanced
  have bx := hx.balanced
  rw [hSk, hSa] at bp bx
  have t1 := P.total bp
  have t2 := P.total bx
  have t3 := hp.Ex_coord_nonneg P.c
  rw [hp.meanTotal_eq, odeTotal]
  linarith

end OneSelfAnnihilationLoopTurnsSquareRootRate
