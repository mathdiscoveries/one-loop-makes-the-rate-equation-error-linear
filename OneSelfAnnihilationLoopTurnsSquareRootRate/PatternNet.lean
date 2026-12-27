/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OneSelfAnnihilationLoopTurnsSquareRootRate.SymmGen
public import OneSelfAnnihilationLoopTurnsSquareRootRate.Perturb

/-!
# Theorem 1(a): loss of flux through an inner edge

`Pattern` is the common description of the graphs `F1`, `F2`, `F3`, `F4` in Section 2 of the written proof.
An index `t` stands for a path `i t - a t - b t`; the inner edge joins `i t` and `i (σ t)`, and it is a loop
if `σ t = t`. The rates are sums over `t`, so that merged vertices get the sum of the rates. The vertices
outside the pattern have synthesis rate `1` and do not react; they add the same amount to `E[T]` and to
`T_ode`. This module has the balance equations of these networks, for the means and for the rate equations at
once. The module `LinearInner` draws the conclusions.
-/

@[expose] public section

open Finset Filter

namespace OneSelfAnnihilationLoopTurnsSquareRootRate

variable {d : ℕ}

/-- Paths `i t - a t - b t` whose first vertices are different and are joined in pairs, or to themselves, by
the involution `σ`. No `i s`, `a t`, `b u` coincide, and `b t` depends only on `a t`. -/
structure Pattern (d : ℕ) (ι : Type) where
  i : ι → Fin d
  a : ι → Fin d
  b : ι → Fin d
  σ : ι → ι
  invol : ∀ t, σ (σ t) = t
  inj : Function.Injective i
  ia : ∀ s t, i s ≠ a t
  ib : ∀ s t, i s ≠ b t
  ab : ∀ s t, a s ≠ b t
  dep : ∀ s t, a s = a t → b s = b t

/-- The indicator of the vertex `u`. -/
def ind (u v : Fin d) : ℝ := if v = u then 1 else 0

theorem ind_nonneg (u v : Fin d) : 0 ≤ ind u v := by unfold ind; split_ifs <;> norm_num

theorem ind_self (u : Fin d) : ind u u = 1 := by simp [ind]

theorem ind_ne {u v : Fin d} (h : v ≠ u) : ind u v = 0 := by simp [ind, h]

theorem sum_mul_ind (φ : Fin d → ℝ) (u : Fin d) : ∑ v, φ v * ind u v = φ u := by
  simp [ind]

theorem sum_sum_ind (φ : Fin d → ℝ) (g : Fin d → Fin d → ℝ) (u u' : Fin d) :
    ∑ v, ∑ w, φ v * (ind u v * ind u' w * g v w) = φ u * g u u' := by
  have h : ∀ v w, φ v * (ind u v * ind u' w * g v w) = if w = u' then φ v * g v w * ind u v else 0 := by
    intro v w; unfold ind; split_ifs <;> ring
  simp only [h, sum_ite_eq', mem_univ, ite_true]
  exact sum_mul_ind (fun v => φ v * g v u') u

namespace Pattern

variable {ι : Type} (P : Pattern d ι)

open scoped Classical in
/-- The indicator of the vertices outside the pattern. -/
noncomputable def out (v : Fin d) : ℝ := if ∃ t, v = P.i t ∨ v = P.a t ∨ v = P.b t then 0 else 1

theorem out_nonneg (v : Fin d) : 0 ≤ P.out v := by unfold out; split_ifs <;> norm_num

theorem out_i (t : ι) : P.out (P.i t) = 0 := by
  unfold out; rw [ite_eq_left ⟨t, Or.inl rfl⟩]

theorem out_a (t : ι) : P.out (P.a t) = 0 := by
  unfold out; rw [ite_eq_left ⟨t, Or.inr (Or.inl rfl)⟩]

theorem out_b (t : ι) : P.out (P.b t) = 0 := by
  unfold out; rw [ite_eq_left ⟨t, Or.inr (Or.inr rfl)⟩]

variable [Fintype ι]

/-- The synthesis rates: each `t` adds `κ` at `i t`, `(1 + η) κ` at `a t` and `(1 + η) κ` at `b t`, and a
vertex outside the pattern has rate `1`. -/
noncomputable def rate (κ η : ℝ) (v : Fin d) : ℝ :=
  P.out v + ∑ t, (κ * ind (P.i t) v + (1 + η) * κ * ind (P.a t) v + (1 + η) * κ * ind (P.b t) v)

/-- The coefficients of the rate equations: each `t` adds `K` to the pair `i t, a t`, `w` to the pair
`a t, b t`, both in both orders, and `H` to the ordered pair `i t, i (σ t)`. -/
def coeff (K w H : ℝ) (u v : Fin d) : ℝ :=
  ∑ t, (K * (ind (P.i t) u * ind (P.a t) v + ind (P.a t) u * ind (P.i t) v)
    + w * (ind (P.a t) u * ind (P.b t) v + ind (P.b t) u * ind (P.a t) v)
    + H * (ind (P.i t) u * ind (P.i (P.σ t)) v))

theorem rate_pos {κ η : ℝ} (hκ : 0 < κ) (hη : 0 ≤ η) (v : Fin d) : 0 < P.rate κ η v := by
  have h0 : ∀ t, 0 ≤ κ * ind (P.i t) v + (1 + η) * κ * ind (P.a t) v + (1 + η) * κ * ind (P.b t) v :=
    fun t => by
      have := ind_nonneg (P.i t) v
      have := ind_nonneg (P.a t) v
      have := ind_nonneg (P.b t) v
      positivity
  have h1 := sum_nonneg fun t (_ : t ∈ univ) => h0 t
  unfold rate
  by_cases h : ∃ t, v = P.i t ∨ v = P.a t ∨ v = P.b t
  · obtain ⟨t, ht⟩ := h
    have h2 := single_le_sum (f := fun t => κ * ind (P.i t) v + (1 + η) * κ * ind (P.a t) v
      + (1 + η) * κ * ind (P.b t) v) (fun t _ => h0 t) (mem_univ t)
    have h3 : κ ≤ κ * ind (P.i t) v + (1 + η) * κ * ind (P.a t) v + (1 + η) * κ * ind (P.b t) v := by
      have a1 := ind_nonneg (P.i t) v
      have a2 := ind_nonneg (P.a t) v
      have a3 := ind_nonneg (P.b t) v
      have hk : κ ≤ (1 + η) * κ := by nlinarith
      have b1 := mul_nonneg hκ.le a1
      have b2 := mul_nonneg (hκ.le.trans hk) a2
      have b3 := mul_nonneg (hκ.le.trans hk) a3
      rcases ht with h | h | h
      · have e : ind (P.i t) v = 1 := by rw [h, ind_self]
        rw [e]; linarith
      · have e : ind (P.a t) v = 1 := by rw [h, ind_self]
        rw [e]; linarith
      · have e : ind (P.b t) v = 1 := by rw [h, ind_self]
        rw [e]; linarith
    have := P.out_nonneg v
    linarith
  · have : P.out v = 1 := by unfold out; rw [ite_eq_right h]
    linarith

theorem coeff_nonneg {K w H : ℝ} (hK : 0 ≤ K) (hw : 0 ≤ w) (hH : 0 ≤ H) (u v : Fin d) :
    0 ≤ P.coeff K w H u v := sum_nonneg fun t _ => by
  have h := fun s => ind_nonneg (d := d) s
  have := mul_nonneg (h (P.i t) u) (h (P.a t) v)
  have := mul_nonneg (h (P.a t) u) (h (P.i t) v)
  have := mul_nonneg (h (P.a t) u) (h (P.b t) v)
  have := mul_nonneg (h (P.b t) u) (h (P.a t) v)
  have := mul_nonneg (h (P.i t) u) (h (P.i (P.σ t)) v)
  positivity

theorem coeff_symm (K w H : ℝ) (u v : Fin d) : P.coeff K w H u v = P.coeff K w H v u := by
  unfold coeff
  rw [sum_add_distrib, sum_add_distrib (f := fun t => _ + _)]
  congr 1
  · exact sum_congr rfl fun t _ => by ring
  · refine sum_bij' (fun t _ => P.σ t) (fun t _ => P.σ t) (by simp) (by simp) (by simp [P.invol])
      (by simp [P.invol]) fun t _ => ?_
    rw [P.invol]; ring

theorem coeff_pos_adj {G : LoopGraph d} (h1 : ∀ t, G.Adj (P.i t) (P.a t))
    (h2 : ∀ t, G.Adj (P.a t) (P.b t)) (h3 : ∀ t, G.Adj (P.i t) (P.i (P.σ t))) {K w H : ℝ} {u v : Fin d}
    (h : 0 < P.coeff K w H u v) : G.Adj u v := by
  by_contra hn
  refine h.ne' (sum_eq_zero fun t _ => ?_)
  have key : ∀ s s' : Fin d, G.Adj s s' → ind s u * ind s' v = 0 := fun s s' hs => by
    unfold ind
    split_ifs with e1 e2 <;> simp
    exact hn (e1 ▸ e2 ▸ hs)
  rw [key _ _ (h1 t), key _ _ (G.symm _ _ (h1 t)), key _ _ (h2 t), key _ _ (G.symm _ _ (h2 t)),
    key _ _ (h3 t)]
  ring

/-- The balance of a linear function, as a sum over the paths of the pattern. -/
theorem balance {κ η K w H : ℝ} {m : Fin d → ℝ} {g : Fin d → Fin d → ℝ}
    (h : Balanced (P.rate κ η) (P.coeff K w H) m g) (φ : Fin d → ℝ) :
    ∑ v, φ v * P.out v + ∑ t, (κ * φ (P.i t) + (1 + η) * κ * (φ (P.a t) + φ (P.b t)))
      = ∑ v, φ v * m v + ∑ t, (K * (φ (P.i t) + φ (P.a t)) * g (P.i t) (P.a t)
        + w * (φ (P.a t) + φ (P.b t)) * g (P.a t) (P.b t)
        + H * φ (P.i t) * g (P.i t) (P.i (P.σ t))) := by
  have h1 : ∑ v, φ v * P.rate κ η v
      = ∑ v, φ v * P.out v + ∑ t, (κ * φ (P.i t) + (1 + η) * κ * (φ (P.a t) + φ (P.b t))) := by
    simp only [rate, mul_add, sum_add_distrib, mul_sum]
    have h2 : ∀ (c : ℝ) (f : ι → Fin d), ∑ v, ∑ t, φ v * (c * ind (f t) v) = ∑ t, c * φ (f t) := by
      intro c f
      rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      rw [← sum_mul_ind φ (f t), mul_sum]
      exact sum_congr rfl fun v _ => by ring
    rw [h2, h2, h2]; ring
  have h3 : ∑ v, ∑ u, φ v * (P.coeff K w H v u * g v u)
      = ∑ t, (K * (φ (P.i t) + φ (P.a t)) * g (P.i t) (P.a t)
        + w * (φ (P.a t) + φ (P.b t)) * g (P.a t) (P.b t)
        + H * φ (P.i t) * g (P.i t) (P.i (P.σ t))) := by
    have h4 : ∀ v u, φ v * (P.coeff K w H v u * g v u)
        = ∑ t, (K * (φ v * (ind (P.i t) v * ind (P.a t) u * g v u))
          + K * (φ v * (ind (P.a t) v * ind (P.i t) u * g v u))
          + w * (φ v * (ind (P.a t) v * ind (P.b t) u * g v u))
          + w * (φ v * (ind (P.b t) v * ind (P.a t) u * g v u))
          + H * (φ v * (ind (P.i t) v * ind (P.i (P.σ t)) u * g v u))) := by
      intro v u
      rw [coeff, sum_mul, mul_sum]
      exact sum_congr rfl fun t _ => by ring
    have h5 : ∑ v, ∑ u, φ v * (P.coeff K w H v u * g v u)
        = ∑ t, ∑ v, ∑ u, (K * (φ v * (ind (P.i t) v * ind (P.a t) u * g v u))
          + K * (φ v * (ind (P.a t) v * ind (P.i t) u * g v u))
          + w * (φ v * (ind (P.a t) v * ind (P.b t) u * g v u))
          + w * (φ v * (ind (P.b t) v * ind (P.a t) u * g v u))
          + H * (φ v * (ind (P.i t) v * ind (P.i (P.σ t)) u * g v u))) := by
      simp only [h4]
      rw [sum_congr rfl fun v _ => sum_comm, sum_comm]
    rw [h5]
    refine sum_congr rfl fun t _ => ?_
    have h6 : ∀ (c : ℝ) (u u' : Fin d), ∑ v, ∑ l, c * (φ v * (ind u v * ind u' l * g v l))
        = c * (φ u * g u u') := fun c u u' => by
      rw [← sum_sum_ind φ g u u', mul_sum]
      exact sum_congr rfl fun v _ => by rw [mul_sum]
    simp only [sum_add_distrib, h6]
    rw [h.symm (P.a t) (P.i t), h.symm (P.b t) (P.a t)]
    ring
  rw [← h1, h.sum φ, h3]

section Rows

variable {κ η K w H : ℝ} {m : Fin d → ℝ} {g : Fin d → Fin d → ℝ}
  (h : Balanced (P.rate κ η) (P.coeff K w H) m g)
include h

/-- The balance of species `i t`. -/
theorem row_i (t : ι) :
    κ = m (P.i t) + K * g (P.i t) (P.a t) + H * g (P.i t) (P.i (P.σ t)) := by
  classical
  have h1 := P.balance h (ind (P.i t))
  have h2 : ∀ s, ind (P.i t) (P.i s) = if t = s then 1 else 0 := fun s => by
    simp only [ind, P.inj.eq_iff, eq_comm]
  have h3 : ∀ s, ind (P.i t) (P.a s) = 0 := fun s => ind_ne (P.ia t s).symm
  have h4 : ∀ s, ind (P.i t) (P.b s) = 0 := fun s => ind_ne (P.ib t s).symm
  have h5 : ∀ f : Fin d → ℝ, ∑ v, ind (P.i t) v * f v = f (P.i t) := fun f => by
    rw [← sum_mul_ind f]; exact sum_congr rfl fun v _ => mul_comm _ _
  simp only [h2, h3, h4, h5, P.out_i, add_zero, mul_zero, zero_mul, zero_add, mul_ite, mul_one, ite_mul,
    sum_add_distrib, sum_ite_eq, mem_univ, ite_true] at h1
  linarith

/-- The balance of species `a t`: Step 2 of the written proof before the lemma on the variance is used. -/
theorem row_a (hH : 0 ≤ H) (t : ι) :
    η * κ - w * g (P.a t) (P.b t) ≤ m (P.a t) := by
  classical
  have h1 := P.balance h (ind (P.a t))
  have h3 : ∀ s, ind (P.a t) (P.i s) = 0 := fun s => ind_ne (P.ia s t)
  have h4 : ∀ s, ind (P.a t) (P.b s) = 0 := fun s => ind_ne (P.ab t s).symm
  have h5 : ∀ f : Fin d → ℝ, ∑ v, ind (P.a t) v * f v = f (P.a t) := fun f => by
    rw [← sum_mul_ind f]; exact sum_congr rfl fun v _ => mul_comm _ _
  simp only [h3, h4, h5, P.out_a, add_zero, mul_zero, zero_mul, zero_add] at h1
  by_contra hcon
  have hm := h.m_nonneg (P.a t)
  have hpos : 0 < η * κ - w * g (P.a t) (P.b t) := by linarith
  have h6 : ∑ s, ind (P.a t) (P.a s) * (η * κ - w * g (P.a t) (P.b t)) ≤ m (P.a t) := by
    have h7 : ∀ s, ind (P.a t) (P.a s) * (η * κ - w * g (P.a t) (P.b t))
        ≤ (1 + η) * κ * ind (P.a t) (P.a s) - (K * ind (P.a t) (P.a s) * g (P.i s) (P.a s)
          + w * ind (P.a t) (P.a s) * g (P.a s) (P.b s)) := by
      intro s
      by_cases hs : P.a s = P.a t
      · have h8 := P.row_i h s
        have h9 := h.m_nonneg (P.i s)
        have h10 := mul_nonneg hH (h.g_nonneg (P.i s) (P.i (P.σ s)))
        rw [P.dep s t hs, hs] at *
        rw [ind_self]; linarith
      · rw [ind_ne hs]; simp
    have h8 := sum_le_sum fun s (_ : s ∈ univ) => h7 s
    rw [sum_sub_distrib] at h8
    linarith
  have h7 := single_le_sum (f := fun s => ind (P.a t) (P.a s) * (η * κ - w * g (P.a t) (P.b t)))
    (fun s _ => mul_nonneg (ind_nonneg _ _) hpos.le) (mem_univ t)
  simp only [ind_self, one_mul] at h7
  linarith

/-- In the rate equation `b t` is at least as abundant as `a t`. -/
theorem a_le_b (hK : 0 ≤ K) (t : ι) : m (P.a t) ≤ m (P.b t) := by
  classical
  let q : Fin d → ℝ := fun v => if ∃ s, v = P.a s ∧ P.b s = P.b t then 1 else 0
  have hq0 : ∀ v, 0 ≤ q v := fun v => by simp only [q]; split_ifs <;> norm_num
  have hqa : ∀ s, q (P.a s) = ind (P.b t) (P.b s) := fun s => by
    simp only [q, ind]
    refine if_congr ⟨fun ⟨r, h1, h2⟩ => (P.dep s r h1).trans h2, fun h => ⟨s, rfl, h⟩⟩ rfl rfl
  have hqi : ∀ s, q (P.i s) = 0 := fun s => ite_eq_right fun ⟨r, h1, _⟩ => P.ia s r h1
  have hqb : ∀ s, q (P.b s) = 0 := fun s => ite_eq_right fun ⟨r, h1, _⟩ => P.ab r s h1.symm
  have h1 := P.balance h fun v => ind (P.b t) v - q v
  have hbi : ∀ s, ind (P.b t) (P.i s) = 0 := fun s => ind_ne (P.ib s t)
  have hba : ∀ s, ind (P.b t) (P.a s) = 0 := fun s => ind_ne (P.ab s t)
  have h2 : ∑ v, (ind (P.b t) v - q v) * P.out v = 0 := sum_eq_zero fun v _ => by
    by_cases hv : ∃ t, v = P.i t ∨ v = P.a t ∨ v = P.b t
    · have : P.out v = 0 := by unfold out; rw [ite_eq_left hv]
      rw [this, mul_zero]
    · have e1 : ind (P.b t) v = 0 := ind_ne fun h => hv ⟨t, Or.inr (Or.inr h)⟩
      have e2 : q v = 0 := ite_eq_right fun ⟨r, h1, _⟩ => hv ⟨r, Or.inr (Or.inl h1)⟩
      rw [e1, e2]; ring
  simp only [hqa, hqi, hqb, hbi, hba, h2, sub_zero, zero_sub, mul_zero, zero_mul, add_zero, zero_add,
    neg_add_cancel, sum_const_zero] at h1
  have h3 : 0 ≤ ∑ s, K * ind (P.b t) (P.b s) * g (P.i s) (P.a s) := sum_nonneg fun s _ =>
    mul_nonneg (mul_nonneg hK (ind_nonneg _ _)) (h.g_nonneg _ _)
  have h4 : ∑ s, K * -ind (P.b t) (P.b s) * g (P.i s) (P.a s)
      = -∑ s, K * ind (P.b t) (P.b s) * g (P.i s) (P.a s) := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun s _ => by ring
  have h5 : ∑ v, (ind (P.b t) v - q v) * m v = m (P.b t) - ∑ v, q v * m v := by
    simp only [sub_mul, sum_sub_distrib]
    rw [← sum_mul_ind m (P.b t)]
    congr 1; exact sum_congr rfl fun v _ => mul_comm _ _
  have h6 := single_le_sum (f := fun v => q v * m v)
    (fun v _ => mul_nonneg (hq0 v) (h.m_nonneg v)) (mem_univ (P.a t))
  simp only [hqa, ind_self, one_mul] at h6
  rw [h4, h5] at h1
  linarith

open scoped Classical in
/-- The weights `-1` on the species `a t` and `1` on all others. -/
noncomputable def sgn (v : Fin d) : ℝ := if ∃ t, v = P.a t then -1 else 1

/-- Step 1 of the written proof as an identity. -/
theorem sgn_balance : ∑ v, P.sgn v * P.out v + Fintype.card ι * κ
    = ∑ v, P.sgn v * m v + ∑ t, H * g (P.i t) (P.i (P.σ t)) := by
  have h1 := P.balance h P.sgn
  have hi : ∀ t, P.sgn (P.i t) = 1 := fun t => ite_eq_right fun ⟨s, hs⟩ => P.ia t s hs
  have hb : ∀ t, P.sgn (P.b t) = 1 := fun t => ite_eq_right fun ⟨s, hs⟩ => P.ab s t hs.symm
  have ha : ∀ t, P.sgn (P.a t) = -1 := fun t => ite_eq_left ⟨t, rfl⟩
  simp only [hi, hb, ha, neg_add_cancel, add_neg_cancel, mul_zero, zero_mul, add_zero, zero_add, mul_one,
    sum_const, card_univ, nsmul_eq_mul] at h1
  exact h1

theorem sgn_le : ∑ v, P.sgn v * m v ≤ ∑ v, m v := sum_le_sum fun v _ => by
  have := h.m_nonneg v
  unfold sgn; split_ifs <;> linarith

theorem le_sgn : ∑ v, m v ≤ ∑ v, P.sgn v * m v + 2 * ∑ t, m (P.a t) := by
  classical
  have h1 : ∀ v, m v ≤ P.sgn v * m v + 2 * ∑ t, m v * ind (P.a t) v := by
    intro v
    have h0 := h.m_nonneg v
    have h2 : ∀ t, 0 ≤ m v * ind (P.a t) v := fun t => mul_nonneg h0 (ind_nonneg _ _)
    unfold sgn
    split_ifs with hv
    · obtain ⟨t, ht⟩ := hv
      have h3 := single_le_sum (f := fun t => m v * ind (P.a t) v) (fun t _ => h2 t) (mem_univ t)
      have h4 : ind (P.a t) v = 1 := by rw [ht, ind_self]
      simp only [h4, mul_one] at h3
      linarith
    · have := sum_nonneg fun t (_ : t ∈ univ) => h2 t
      linarith
  refine (sum_le_sum fun v _ => h1 v).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_comm]
  simp only [sum_mul_ind, le_refl]

end Rows

theorem rate_i (κ η : ℝ) (t : ι) : P.rate κ η (P.i t) = κ := by
  classical
  have h2 : ∀ s, ind (P.i s) (P.i t) = if t = s then 1 else 0 := fun s => by
    simp only [ind, P.inj.eq_iff]
  simp only [rate, P.out_i, h2, ind_ne (P.ia t _), ind_ne (P.ib t _), mul_zero, add_zero, zero_add,
    mul_ite, mul_one, sum_ite_eq, mem_univ, ite_true]

theorem sum_rate (κ η : ℝ) :
    ∑ v, P.rate κ η v = ∑ v, P.out v + Fintype.card ι * ((3 + 2 * η) * κ) := by
  have h2 : ∀ (c : ℝ) (f : ι → Fin d), ∑ v, ∑ t, c * ind (f t) v = ∑ _t : ι, c := by
    intro c f
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    have := sum_mul_ind (fun _ => c) (f t)
    exact this
  simp only [rate, sum_add_distrib, h2, sum_const, card_univ, nsmul_eq_mul]
  ring

theorem le_coeff {K w H : ℝ} (hK : 0 ≤ K) (hw : 0 ≤ w) (hH : 0 ≤ H) (t : ι) :
    w ≤ P.coeff K w H (P.a t) (P.b t) ∧ H ≤ P.coeff K w H (P.i t) (P.i (P.σ t)) := by
  let f : Fin d → Fin d → ι → ℝ := fun u v t =>
    K * (ind (P.i t) u * ind (P.a t) v + ind (P.a t) u * ind (P.i t) v)
    + w * (ind (P.a t) u * ind (P.b t) v + ind (P.b t) u * ind (P.a t) v)
    + H * (ind (P.i t) u * ind (P.i (P.σ t)) v)
  have h0 : ∀ u v s, 0 ≤ f u v s := fun u v s => by
    have h := fun s => ind_nonneg (d := d) s
    have := mul_nonneg (h (P.i s) u) (h (P.a s) v)
    have := mul_nonneg (h (P.a s) u) (h (P.i s) v)
    have := mul_nonneg (h (P.a s) u) (h (P.b s) v)
    have := mul_nonneg (h (P.b s) u) (h (P.a s) v)
    have := mul_nonneg (h (P.i s) u) (h (P.i (P.σ s)) v)
    positivity
  have h1 := fun u v => single_le_sum (f := f u v) (fun s _ => h0 u v s) (mem_univ t)
  constructor
  · refine le_trans (le_of_eq ?_) (h1 _ _)
    simp only [f, ind_self, ind_ne (P.ia t t).symm, ind_ne (P.ab t t), ind_ne (P.ib t t).symm]
    ring
  · refine le_trans (le_of_eq ?_) (h1 _ _)
    simp only [f, ind_self, ind_ne (P.ia _ t), ind_ne (P.ib _ t)]
    ring

end Pattern

end OneSelfAnnihilationLoopTurnsSquareRootRate
