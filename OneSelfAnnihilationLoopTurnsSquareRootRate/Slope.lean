/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OneSelfAnnihilationLoopTurnsSquareRootRate.LinearInner
public import OneSelfAnnihilationLoopTurnsSquareRootRate.LinearCentre
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Theorem 1 for graphs that contain a pattern

`GrowsAt a G` says that `Under_G(K) ≥ (a - ε) K` for every `ε > 0` and all large `K`. It is equivalent to a
lower limit of at least `a` (`GrowsAt.le_slope`, `growsAt_of_le_slope`). A graph that contains `F1`, `F2`,
`F3` or `F4` satisfies it with `a = 1 / 3`, and a graph that contains `F5` with `a = 1 / 6728`.
-/

@[expose] public section

open Finset Filter

namespace OneSelfAnnihilationLoopTurnsSquareRootRate

variable {d : ℕ}

/-- For every `ε > 0`, `Under_G(K) ≥ (a - ε) K` for all large `K`. -/
def GrowsAt (a : ℝ) (G : LoopGraph d) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ K : ℝ in atTop, (a - ε) * K ≤ worstUndercount G K

theorem GrowsAt.mono {a b : ℝ} {G : LoopGraph d} (h : GrowsAt b G) (hab : a ≤ b) : GrowsAt a G := by
  intro ε hε
  filter_upwards [h ε hε, eventually_ge_atTop 0] with K h1 h2
  exact (mul_le_mul_of_nonneg_right (by linarith) h2).trans h1

theorem GrowsAt.le_slope {a : ℝ} {G : LoopGraph d} (h : GrowsAt a G) : (a : EReal) ≤ undercountSlope G := by
  refine EReal.ge_of_forall_gt_iff_ge.1 fun z hz => ?_
  have hz' : z < a := EReal.coe_lt_coe_iff.1 hz
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [h (a - z) (by linarith), eventually_gt_atTop 0] with K h1 h2
  rw [EReal.coe_le_coe_iff, le_div_iff₀ h2]
  linarith

theorem GrowsAt.exists_pos {a : ℝ} {G : LoopGraph d} (h : GrowsAt a G) (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ K : ℝ in atTop, c ≤ worstUndercount G K / K := by
  refine ⟨a / 2, by linarith, ?_⟩
  filter_upwards [h (a / 2) (by linarith), eventually_gt_atTop 0] with K h1 h2
  rw [le_div_iff₀ h2]
  linarith

theorem growsAt_of_le_slope {a : ℝ} {G : LoopGraph d} (h : (a : EReal) ≤ undercountSlope G) :
    GrowsAt a G := by
  intro ε hε
  have h1 : ((a - ε : ℝ) : EReal) < undercountSlope G :=
    lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (by linarith)) h
  filter_upwards [eventually_lt_of_lt_liminf h1 (by isBoundedDefault), eventually_gt_atTop 0] with K h2 h3
  rw [EReal.coe_lt_coe_iff, lt_div_iff₀ h3] at h2
  exact h2.le

/-- The image of a pattern under an injective map of the vertices. -/
def Pattern.map {h : ℕ} {ι : Type} (P : Pattern h ι) {f : Fin h → Fin d} (hf : Function.Injective f) :
    Pattern d ι where
  i t := f (P.i t)
  a t := f (P.a t)
  b t := f (P.b t)
  σ := P.σ
  invol := P.invol
  inj := hf.comp P.inj
  ia s t := fun e => P.ia s t (hf e)
  ib s t := fun e => P.ib s t (hf e)
  ab s t := fun e => P.ab s t (hf e)
  dep s t := fun e => congrArg f (P.dep s t (hf e))

theorem Pattern.grows {h : ℕ} {ι : Type} [Fintype ι] [Nonempty ι] (P : Pattern h ι) {H : LoopGraph h}
    (h1 : ∀ t, H.Adj (P.i t) (P.a t)) (h2 : ∀ t, H.Adj (P.a t) (P.b t))
    (h3 : ∀ t, H.Adj (P.i t) (P.i (P.σ t))) {G : LoopGraph d} (hG : G.ContainsCopy H) :
    GrowsAt (1 / 3) G := by
  obtain ⟨f, hf, hadj⟩ := hG
  exact fun ε hε => (P.map hf).linear (fun t => hadj _ _ (h1 t)) (fun t => hadj _ _ (h2 t))
    (fun t => hadj _ _ (h3 t)) hε

instance {h : ℕ} (E : List (Fin h × Fin h)) (i j : Fin h) : Decidable ((LoopGraph.ofEdges E).Adj i j) :=
  inferInstanceAs (Decidable ((i, j) ∈ E ∨ (j, i) ∈ E))

/-- `F1` as a pattern, with the loop as inner edge. -/
def pat1 : Pattern 3 (Fin 1) where
  i := ![2]
  a := ![1]
  b := ![0]
  σ := ![0]
  invol := by decide
  inj := by decide
  ia := by decide
  ib := by decide
  ab := by decide
  dep := by decide

/-- `F2` as a pattern, with the middle edge as inner edge. -/
def pat2 : Pattern 6 (Fin 2) where
  i := ![2, 3]
  a := ![1, 4]
  b := ![0, 5]
  σ := ![1, 0]
  invol := by decide
  inj := by decide
  ia := by decide
  ib := by decide
  ab := by decide
  dep := by decide

/-- `F3` as a pattern. -/
def pat3 : Pattern 5 (Fin 2) where
  i := ![2, 3]
  a := ![1, 4]
  b := ![0, 0]
  σ := ![1, 0]
  invol := by decide
  inj := by decide
  ia := by decide
  ib := by decide
  ab := by decide
  dep := by decide

/-- `F4` as a pattern. -/
def pat4 : Pattern 4 (Fin 2) where
  i := ![0, 1]
  a := ![2, 2]
  b := ![3, 3]
  σ := ![1, 0]
  invol := by decide
  inj := by decide
  ia := by decide
  ib := by decide
  ab := by decide
  dep := by decide

theorem grows_F1 {G : LoopGraph d} (h : G.ContainsCopy patternF1) : GrowsAt (1 / 3) G :=
  pat1.grows (by unfold patternF1; decide) (by unfold patternF1; decide) (by unfold patternF1; decide) h

theorem grows_F2 {G : LoopGraph d} (h : G.ContainsCopy patternF2) : GrowsAt (1 / 3) G :=
  pat2.grows (by unfold patternF2; decide) (by unfold patternF2; decide) (by unfold patternF2; decide) h

theorem grows_F3 {G : LoopGraph d} (h : G.ContainsCopy patternF3) : GrowsAt (1 / 3) G :=
  pat3.grows (by unfold patternF3; decide) (by unfold patternF3; decide) (by unfold patternF3; decide) h

theorem grows_F4 {G : LoopGraph d} (h : G.ContainsCopy patternF4) : GrowsAt (1 / 3) G :=
  pat4.grows (by unfold patternF4; decide) (by unfold patternF4; decide) (by unfold patternF4; decide) h

theorem grows_F5 {G : LoopGraph d} (h : G.ContainsCopy patternF5) : GrowsAt (1 / 6728) G := by
  obtain ⟨f, hf, hadj⟩ := h
  have a1 : patternF5.Adj 1 0 := by unfold patternF5; decide
  have a2 : patternF5.Adj 1 2 := by unfold patternF5; decide
  have a3 : patternF5.Adj 1 1 := by unfold patternF5; decide
  obtain ⟨c₀, hc⟩ := (⟨f 1, f 0, f 2, hf.ne (by decide), hf.ne (by decide), hf.ne (by decide)⟩ :
    Centre d).linear (hadj _ _ a1) (hadj _ _ a2) (hadj _ _ a3)
  intro ε hε
  filter_upwards [hc, eventually_ge_atTop (c₀ / ε)] with K h1 h2
  rw [div_le_iff₀ hε] at h2
  linarith

end OneSelfAnnihilationLoopTurnsSquareRootRate
