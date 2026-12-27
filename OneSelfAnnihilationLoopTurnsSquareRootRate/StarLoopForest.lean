/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OneSelfAnnihilationLoopTurnsSquareRootRate.Forest
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Theorems S and F of the written proof

`star_loop_forest_undercount` is Theorem F and `one_star_undercount` is Theorem S. The last part applies
Theorem F to the graph `star m` with `m ≥ 1`: it is a star-loop forest with one star and no lone loop.
-/

@[expose] public section

open Finset

namespace OneSelfAnnihilationLoopTurnsSquareRootRate

/-- **Theorem F** of the written proof, on star-loop forests. Let `G` be a star-loop forest with `p ≥ 1` star
components (`G.starCount`), `l ≥ 0` lone loops (`G.loopCount`) and any number of isolated vertices without a
loop. The stars may have any numbers of leaves, at least one each.

1. For every `K > 0`, `Under_G(K)` is the least upper bound of the numbers `E[T] - T_ode` over all networks
   with total synthesis rate `K` and pair-removal rates supported exactly on `G`.
2. For every `K > 0`, `Under_G(K) ≤ √(p K / π) + 202 p + l`.
3. For every `K ≥ 30000 p`, `Under_G(K) ≥ √(p K / π) - 4 p - 2`.
4. For every `K > 0`, `Under_G(K)` differs from `√(p K / π)` by at most `202 p + l`.
5. `Under_G(K) / √K → √(p / π)` as `K → ∞`. -/
theorem star_loop_forest_undercount {d : ℕ} (G : LoopGraph d) (hG : G.IsStarLoopForest)
    (hp : 1 ≤ G.starCount) :
    (∀ K : ℝ, 0 < K → IsLUB (undercounts G K) (worstUndercount G K)) ∧
    (∀ K : ℝ, 0 < K →
      worstUndercount G K ≤ √((G.starCount : ℝ) * K / Real.pi) + 202 * (G.starCount : ℝ) + (G.loopCount : ℝ)) ∧
    (∀ K : ℝ, 30000 * (G.starCount : ℝ) ≤ K →
      √((G.starCount : ℝ) * K / Real.pi) - 4 * (G.starCount : ℝ) - 2 ≤ worstUndercount G K) ∧
    (∀ K : ℝ, 0 < K →
      |worstUndercount G K - √((G.starCount : ℝ) * K / Real.pi)|
        ≤ 202 * (G.starCount : ℝ) + (G.loopCount : ℝ)) ∧
    Filter.Tendsto (fun K : ℝ => worstUndercount G K / √K) Filter.atTop
      (nhds √((G.starCount : ℝ) / Real.pi)) := by
  obtain ⟨P⟩ := hG.exists_parts
  have hZ : 1 ≤ P.Z.card := P.card_Z ▸ hp
  have hq1 : (1 : ℝ) ≤ G.starCount := by exact_mod_cast hp
  have up : ∀ K, ∀ r ∈ undercounts G K,
      r ≤ √((G.starCount : ℝ) * K / Real.pi) + 202 * (G.starCount : ℝ) + (G.loopCount : ℝ) := by
    rintro K r ⟨S, p, x, hSK, hS, hp', hx, rfl⟩
    have := P.upper hS hp' hx
    rwa [P.card_Z, P.card_O, hSK] at this
  have low : ∀ K : ℝ, 0 < K → ∃ r ∈ undercounts G K,
      √((G.starCount : ℝ) * K / Real.pi) - 3 * (G.starCount : ℝ) - 1 ≤ r := by
    intro K hK
    have := P.exists_lower hZ hK
    rwa [P.card_Z] at this
  have lub : ∀ K : ℝ, 0 < K → IsLUB (undercounts G K) (worstUndercount G K) := fun K hK =>
    have ⟨r, hr, _⟩ := low K hK
    isLUB_csSup ⟨r, hr⟩ ⟨_, up K⟩
  have up' : ∀ K : ℝ, 0 < K → worstUndercount G K
      ≤ √((G.starCount : ℝ) * K / Real.pi) + 202 * (G.starCount : ℝ) + (G.loopCount : ℝ) := fun K hK =>
    (lub K hK).2 (up K)
  have low' : ∀ K : ℝ, 0 < K →
      √((G.starCount : ℝ) * K / Real.pi) - 3 * (G.starCount : ℝ) - 1 ≤ worstUndercount G K := fun K hK =>
    have ⟨_, hr, hle⟩ := low K hK
    hle.trans ((lub K hK).1 hr)
  have hl0 : (0 : ℝ) ≤ G.loopCount := Nat.cast_nonneg _
  have both : ∀ K : ℝ, 0 < K → |worstUndercount G K - √((G.starCount : ℝ) * K / Real.pi)|
      ≤ 202 * (G.starCount : ℝ) + (G.loopCount : ℝ) := fun K hK => by
    have h1 := up' K hK
    have h2 := low' K hK
    exact abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨lub, up', fun K hK => ?_, both, ?_⟩
  · have := low' K (by linarith)
    linarith
  · rw [tendsto_iff_dist_tendsto_zero]
    have h0 : Filter.Tendsto
        (fun K : ℝ => (202 * (G.starCount : ℝ) + (G.loopCount : ℝ)) / √K) Filter.atTop (nhds 0) :=
      Real.tendsto_sqrt_atTop.const_div_atTop _
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg) ?_ h0
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with K hK
    have hs : 0 < √K := Real.sqrt_pos.2 hK
    have h1 : √((G.starCount : ℝ) * K / Real.pi) = √((G.starCount : ℝ) / Real.pi) * √K := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1; ring
    have h2 := both K hK
    rw [h1] at h2
    have h3 : worstUndercount G K / √K - √((G.starCount : ℝ) / Real.pi)
        = (worstUndercount G K - √((G.starCount : ℝ) / Real.pi) * √K) / √K := by field_simp
    rw [Real.dist_eq, h3, abs_div, abs_of_pos hs]
    exact div_le_div_of_nonneg_right h2 hs.le

/-- **Theorem S** of the written proof, for one star with every total synthesis rate and all rates. Let the species form one star: a centre and
`d - 1 ≥ 1` leaves. For every network whose pair-removal rates are supported exactly on this star,
`E[T] - T_ode ≤ √(K / π) + 202`, where `K` is its total synthesis rate. The constant `202` is the same for
all numbers of leaves and all rates. -/
theorem one_star_undercount {d : ℕ} (G : LoopGraph d) (hG : G.IsStar Set.univ) (S : Net d)
    (hS : S.SupportedOn G) (p : State d → ℝ) (hp : IsStationary S p) (x : Fin d → ℝ)
    (hx : IsSteady S x) :
    meanTotal p - odeTotal x ≤ √(S.K / Real.pi) + 202 := by
  classical
  obtain ⟨z, -, -, hadj⟩ := hG
  have h : S.IsStarAt z (univ.erase z) :=
    { notMem := by simp
      centre := fun j hj => hS.eq_zero fun h => by
        have hjz : j = z := by simpa using hj
        rcases (hadj z trivial j trivial).1 h with h1 | h1
        · exact h1.2 hjz
        · exact h1.1 rfl
      leaf := fun i hi j hj => hS.eq_zero fun h => by
        rcases (hadj i trivial j trivial).1 h with h1 | h1
        · exact (ne_of_mem_erase hi) h1.1
        · exact hj h1.2 }
  have h1 := h.upper hp hx
  rw [add_sum_erase _ (fun i => Ex p fun n => (n i : ℝ)) (mem_univ z), add_sum_erase _ x (mem_univ z),
    add_sum_erase _ S.k (mem_univ z), ← hp.meanTotal_eq] at h1
  exact h1

/-! ## The graph `star m` -/

theorem star_isStar {m : ℕ} (hm : 1 ≤ m) : (star m).IsStar Set.univ := by
  refine ⟨0, trivial, ⟨⟨1, by omega⟩, trivial, fun h => ?_⟩, fun i _ j _ => ?_⟩
  · have := congrArg Fin.val h
    simp at this
  · simp only [star]; tauto

theorem star_component (m : ℕ) (i : Fin (m + 1)) : (star m).component i = Set.univ := by
  have h0 : Relation.ReflTransGen (star m).Adj i 0 := by
    by_cases h : i = 0
    · rw [h]
    · exact Relation.ReflTransGen.single (Or.inr ⟨rfl, h⟩)
  have h1 : ∀ j : Fin (m + 1), Relation.ReflTransGen (star m).Adj 0 j := fun j => by
    by_cases h : j = 0
    · rw [h]
    · exact Relation.ReflTransGen.single (Or.inl ⟨rfl, h⟩)
  exact Set.eq_univ_of_forall fun j => h0.trans (h1 j)

theorem star_isComponent (m : ℕ) (s : Set (Fin (m + 1))) : (star m).IsComponent s ↔ s = Set.univ :=
  ⟨fun ⟨i, hi⟩ => hi.trans (star_component m i), fun h => ⟨0, h.trans (star_component m 0).symm⟩⟩

theorem star_counts {m : ℕ} (hm : 1 ≤ m) :
    (star m).IsStarLoopForest ∧ (star m).starCount = 1 ∧ (star m).loopCount = 0 := by
  refine ⟨fun s hs => Or.inl ?_, ?_, ?_⟩
  · rw [(star_isComponent m s).1 hs]; exact star_isStar hm
  · have : {s | (star m).IsComponent s ∧ (star m).IsStar s} = {Set.univ} := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, star_isComponent]
      exact ⟨fun h => h.1, fun h => ⟨h, h ▸ star_isStar hm⟩⟩
    rw [LoopGraph.starCount, this, Set.ncard_singleton]
  · have : {s | (star m).IsComponent s ∧ (star m).IsLoneLoop s} = ∅ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      rintro - ⟨i, -, h⟩
      simp only [star] at h
      tauto
    rw [LoopGraph.loopCount, this, Set.ncard_empty]

/-- The square-root law for a star with at least one leaf, for every `K > 0`. -/
theorem abs_star_sub_le {m : ℕ} (hm : 1 ≤ m) {K : ℝ} (hK : 0 < K) :
    |worstUndercount (star m) K - √(K / Real.pi)| ≤ 202 := by
  obtain ⟨h1, h2, h3⟩ := star_counts hm
  have h := (star_loop_forest_undercount (star m) h1 h2.ge).2.2.2.1 K hK
  rw [h2, h3] at h
  simpa using h

theorem tendsto_star {m : ℕ} (hm : 1 ≤ m) :
    Filter.Tendsto (fun K : ℝ => worstUndercount (star m) K / K) Filter.atTop (nhds 0) := by
  obtain ⟨h1, h2, -⟩ := star_counts hm
  have h := (star_loop_forest_undercount (star m) h1 h2.ge).2.2.2.2
  have h4 := h.mul (Real.tendsto_sqrt_atTop.inv_tendsto_atTop)
  rw [mul_zero] at h4
  refine h4.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with K hK
  simp only [Pi.inv_apply]
  rw [← div_eq_mul_inv, div_div, Real.mul_self_sqrt hK.le]

end OneSelfAnnihilationLoopTurnsSquareRootRate
