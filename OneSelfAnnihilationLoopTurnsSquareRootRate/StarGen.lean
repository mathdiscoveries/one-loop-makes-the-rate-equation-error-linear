/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OneSelfAnnihilationLoopTurnsSquareRootRate.Balance
public import Mathlib.Tactic.FieldSimp

/-!
# The generator on functions of one weighted difference

Let `z` be a species and `L` a set of species such that `z` is removed only together with members of `L`, and
members of `L` only together with `z` (`Net.IsStarAt`). For weights `θ`, the generator applied to a function
`G` of `D = n z - ∑ i ∈ L, θ i * n i` involves only the reactions of these species, whatever the rest of the
network is (`Net.IsStarAt.gen_lead`). The module `StarUpper` uses this formula with the weights of the written proof, and the module
`StarLower` with all weights equal to `1`.
-/

@[expose] public section

open Finset

namespace OneSelfAnnihilationLoopTurnsSquareRootRate

variable {d : ℕ}

/-- The species `z` and the species in `L` form a star with centre `z` that is separate from the rest of the
network: `z` is not in `L`, the centre is removed only together with species in `L`, and each species in `L`
is removed only together with `z`. Rates between `z` and `L` may be zero. -/
structure Net.IsStarAt (S : Net d) (z : Fin d) (L : Finset (Fin d)) : Prop where
  notMem : z ∉ L
  centre : ∀ j ∉ L, S.c z j = 0
  leaf : ∀ i ∈ L, ∀ j, j ≠ z → S.c i j = 0

/-- The weighted difference `D = n z - ∑ i ∈ L, θ i * n i`. -/
def lead (z : Fin d) (L : Finset (Fin d)) (θ : Fin d → ℝ) (n : State d) : ℝ :=
  (n z : ℝ) - ∑ i ∈ L, θ i * (n i : ℝ)

theorem lead_tame (z : Fin d) (L : Finset (Fin d)) (θ : Fin d → ℝ) : Tame (lead z L θ) :=
  (Tame.coord z).sub (Tame.sum _ fun i => (Tame.const _).mul (Tame.coord i))

/-- For `z ∉ L`, the change of `D` when one molecule of species `i` is added. -/
def leadJump (z : Fin d) (L : Finset (Fin d)) (θ : Fin d → ℝ) (i : Fin d) : ℝ :=
  if i = z then 1 else if i ∈ L then -θ i else 0

theorem lead_single (z : Fin d) (L : Finset (Fin d)) (θ : Fin d → ℝ) (hz : z ∉ L) (i : Fin d) :
    (if z = i then (1 : ℝ) else 0) - ∑ l ∈ L, θ l * (if l = i then 1 else 0) = leadJump z L θ i := by
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', leadJump, eq_comm (a := z)]
  by_cases h : i = z
  · subst h; simp [hz]
  · simp only [h, ite_false]; split_ifs <;> ring

theorem sum_leadJump (z : Fin d) (L : Finset (Fin d)) (θ : Fin d → ℝ) (hz : z ∉ L) (r : Fin d → ℝ)
    (q : ℝ → ℝ) (hq : q 0 = 0) :
    ∑ i, r i * q (leadJump z L θ i) = r z * q 1 + ∑ i ∈ L, r i * q (-θ i) := by
  have h1 : ∀ i, r i * q (leadJump z L θ i)
      = (if i = z then r z * q 1 else 0) + if i ∈ L then r i * q (-θ i) else 0 := by
    intro i
    unfold leadJump
    by_cases h : i = z
    · subst h; simp [hz]
    · by_cases h' : i ∈ L <;> simp [h, h', hq]
  simp only [h1, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sum_ite_mem, univ_inter]

theorem Net.IsStarAt.sum_removal {S : Net d} {z : Fin d} {L : Finset (Fin d)} (h : S.IsStarAt z L)
    (θ : Fin d → ℝ) (n : State d) (q : ℝ → ℝ) (hq : q 0 = 0) :
    ∑ ρ : Fin d ⊕ (Fin d × Fin d), S.rate (.inr (.inr ρ)) n *
        q (jump (.inr (.inr ρ)) z - ∑ l ∈ L, θ l * jump (.inr (.inr ρ)) l)
      = ∑ i ∈ L, S.c z i * n z * n i * q (-(1 - θ i)) := by
  set v := leadJump z L θ with hv
  have hvz : v z = 1 := by simp [hv, leadJump]
  have hvL : ∀ i ∈ L, v i = -θ i := fun i hi => by
    have : i ≠ z := fun e => h.notMem (e ▸ hi)
    simp [hv, leadJump, this, hi]
  have hv0 : ∀ i, i ≠ z → i ∉ L → v i = 0 := fun i h1 h2 => by simp [hv, leadJump, h1, h2]
  have hloop : ∀ i, v i ≠ 0 → S.c i i = 0 := by
    intro i hi
    by_cases h1 : i = z
    · subst h1; exact h.centre _ h.notMem
    · by_cases h2 : i ∈ L
      · exact h.leaf i h2 i h1
      · exact absurd (hv0 i h1 h2) hi
  have j1 : ∀ i, jump (.inr (.inr (.inl i)) : Rx d) z
      - ∑ l ∈ L, θ l * jump (.inr (.inr (.inl i)) : Rx d) l = -2 * v i := by
    intro i
    rw [hv, ← lead_single z L θ h.notMem i, mul_sub, mul_sum]
    simp only [jump]
    congr 1
    exact sum_congr rfl fun l _ => by ring
  have j2 : ∀ i j, jump (.inr (.inr (.inr (i, j))) : Rx d) z
      - ∑ l ∈ L, θ l * jump (.inr (.inr (.inr (i, j))) : Rx d) l = -(v i + v j) := by
    intro i j
    rw [hv, ← lead_single z L θ h.notMem i, ← lead_single z L θ h.notMem j]
    simp only [jump, mul_sub, mul_neg, sum_sub_distrib, sum_neg_distrib]
    ring
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have s1 : ∑ i, S.rate (.inr (.inr (.inl i))) n * q (jump (.inr (.inr (.inl i)) : Rx d) z
      - ∑ l ∈ L, θ l * jump (.inr (.inr (.inl i)) : Rx d) l) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    rw [j1]
    by_cases hi : v i = 0
    · rw [hi, mul_zero, hq, mul_zero]
    · simp only [Net.rate, hloop i hi]; ring
  let Q : Fin d → Fin d → ℝ := fun i j => S.c i j * n i * n j * q (-(v i + v j))
  have hQs : ∀ i j, Q i j = Q j i := fun i j => by
    simp only [Q]; rw [S.c_symm i j, add_comm (v i)]; ring
  have s2 : ∑ i, ∑ j, S.rate (.inr (.inr (.inr (i, j)))) n *
      q (jump (.inr (.inr (.inr (i, j))) : Rx d) z
        - ∑ l ∈ L, θ l * jump (.inr (.inr (.inr (i, j))) : Rx d) l)
      = ∑ i, ∑ j, if i < j then Q i j else 0 := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [j2]
    simp only [Net.rate, Q, ite_mul, zero_mul]
  let P : Fin d → ℝ := fun i => S.c z i * n z * n i * q (-(1 - θ i))
  have hQ : ∀ i j, Q i j = (if i = z then if j ∈ L then P j else 0 else 0)
      + if j = z then if i ∈ L then P i else 0 else 0 := by
    have aux : ∀ j, Q z j = if j ∈ L then P j else 0 := by
      intro j
      by_cases hj : j ∈ L
      · simp only [Q, P, hj, ite_true, hvz, hvL j hj]
        congr 2
      · simp only [Q, hj, ite_false, h.centre j hj]; ring
    intro i j
    by_cases hi : i = z
    · subst hi
      rw [aux]
      simp only [h.notMem, ite_true, ite_false]
      split_ifs <;> simp
    · by_cases hj : j = z
      · subst hj
        rw [hQs, aux]
        simp [hi]
      · simp only [hi, hj, ite_false, add_zero]
        by_cases h1 : i ∈ L
        · simp only [Q, h.leaf i h1 j hj]; ring
        · by_cases h2 : j ∈ L
          · simp only [Q, S.c_symm i j, h.leaf j h2 i hi]; ring
          · simp only [Q, hv0 i hi h1, hv0 j hj h2, add_zero, neg_zero, hq, mul_zero]
  have s3 := two_mul_sum_lt hQs
  have s4 : ∑ i, Q i i = 0 := by
    refine sum_eq_zero fun i _ => ?_
    rw [hQ]
    by_cases hi : i = z
    · subst hi; simp [h.notMem]
    · simp [hi]
  have s5 : ∑ i, ∑ j, Q i j = 2 * ∑ i ∈ L, P i := by
    have t1 : ∑ i, ∑ j, (if i = z then if j ∈ L then P j else 0 else 0) = ∑ i ∈ L, P i := by
      rw [sum_comm]; simp [sum_ite_mem]
    have t2 : ∑ i, ∑ j, (if j = z then if i ∈ L then P i else 0 else 0) = ∑ i ∈ L, P i := by
      simp [sum_ite_mem]
    simp only [hQ, sum_add_distrib, t1, t2]; ring
  rw [s1, s2]
  linarith

/-- **The generator on a function of `D`.** -/
theorem Net.IsStarAt.gen_lead {S : Net d} {z : Fin d} {L : Finset (Fin d)} (h : S.IsStarAt z L)
    (θ : Fin d → ℝ) (G : ℝ → ℝ) (n : State d) :
    S.gen (fun n => G (lead z L θ n)) n
      = S.k z * (G (lead z L θ n + 1) - G (lead z L θ n))
        + ∑ i ∈ L, S.k i * (G (lead z L θ n + -θ i) - G (lead z L θ n))
        + (n z * (G (lead z L θ n + -1) - G (lead z L θ n))
          + ∑ i ∈ L, n i * (G (lead z L θ n + θ i) - G (lead z L θ n)))
        + ∑ i ∈ L, S.c z i * n z * n i * (G (lead z L θ n + -(1 - θ i)) - G (lead z L θ n)) := by
  set D := lead z L θ n with hD
  have h1 := S.gen_real (fun y => G (y z - ∑ i ∈ L, θ i * y i)) n
  have h2 : ∀ ρ : Rx d, (toReal n + jump ρ) z - ∑ i ∈ L, θ i * (toReal n + jump ρ) i
      = D + (jump ρ z - ∑ i ∈ L, θ i * jump ρ i) := by
    intro ρ
    simp only [hD, lead, toReal, Pi.add_apply, mul_add, sum_add_distrib]; ring
  have h3 : toReal n z - ∑ i ∈ L, θ i * toReal n i = D := rfl
  have h4 : S.gen (fun n => G (lead z L θ n)) n
      = S.gen (fun n => G (toReal n z - ∑ i ∈ L, θ i * toReal n i)) n := rfl
  simp only [h2, h3] at h1
  rw [h4, h1, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rw [h.sum_removal θ n (fun δ => G (D + δ) - G D) (by simp)]
  have h5 : ∑ i, S.rate (.inl i) n * (G (D + (jump (.inl i : Rx d) z
      - ∑ l ∈ L, θ l * jump (.inl i : Rx d) l)) - G D)
      = S.k z * (G (D + 1) - G D) + ∑ i ∈ L, S.k i * (G (D + -θ i) - G D) := by
    rw [← sum_leadJump z L θ h.notMem S.k (fun δ => G (D + δ) - G D) (by simp)]
    refine sum_congr rfl fun i _ => ?_
    rw [← lead_single z L θ h.notMem i]; rfl
  have h6 : ∑ i, S.rate (.inr (.inl i)) n * (G (D + (jump (.inr (.inl i) : Rx d) z
      - ∑ l ∈ L, θ l * jump (.inr (.inl i) : Rx d) l)) - G D)
      = n z * (G (D + -1) - G D) + ∑ i ∈ L, n i * (G (D + θ i) - G D) := by
    have h7 := sum_leadJump z L θ h.notMem (fun i => (n i : ℝ)) (fun δ => G (D + -δ) - G D) (by simp)
    simp only [neg_neg] at h7
    rw [← h7]
    refine sum_congr rfl fun i _ => ?_
    rw [← lead_single z L θ h.notMem i]
    simp only [Net.rate, jump, mul_neg, sum_neg_distrib]
    congr 3
    ring
  rw [h5, h6]
  ring

end OneSelfAnnihilationLoopTurnsSquareRootRate
