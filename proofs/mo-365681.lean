import OMAStatements.S_mo_365681
import Mathlib

/-!
Question by fsp-b, https://mathoverflow.net/questions/365681.
The author of PR #74308 supplied the original formalization and disproof.
Martin Hairer observed the separated-support construction. The author of
PR #172400 shortened the first disproof.
This alternative uses a strictly positive solution on the connected slit plane.
On each side of the slit the solution depends only on x. The two profiles agree
to the left of the slit, but their values at the four corners do not factor.
-/

open OMA.S_mo_365681 Filter Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365681.main) := by
  let Ω : Set (ℝ × ℝ) := {p | 0 < p.2 ∨ p.2 < 0 ∨ p.1 < 0}
  have hΩ : IsOpen Ω :=
    (isOpen_lt continuous_const continuous_snd).union
      ((isOpen_lt continuous_snd continuous_const).union (isOpen_lt continuous_fst continuous_const))
  let φ (p : ℝ × ℝ) : ℝ := if 0 < p.2 then 1 + expNegInvGlue p.1 else 1
  have profile (p : ℝ × ℝ) (hp : p ∈ Ω) :
      ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧ φ =ᶠ[𝓝 p] fun q => g q.1 := by
    rcases hp with h | h | h
    · refine ⟨fun x => 1 + expNegInvGlue x, contDiff_const.add expNegInvGlue.contDiff, ?_⟩
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds h] with q hq
      exact if_pos hq
    · refine ⟨fun _ => 1, contDiff_const, ?_⟩
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds h] with q hq
      exact if_neg (not_lt.mpr (le_of_lt hq))
    · refine ⟨fun _ => 1, contDiff_const, ?_⟩
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds h] with q hq
      simp [φ, expNegInvGlue.zero_of_nonpos (le_of_lt hq)]
  have smooth : ContDiffOn ℝ 2 φ Ω := by
    intro p hp
    obtain ⟨g, hg, he⟩ := profile p hp
    exact ((hg.comp contDiff_fst).contDiffAt.congr_of_eventuallyEq he).contDiffWithinAt
  have vertical (p : ℝ × ℝ) (hp : p ∈ Ω) : dy φ p = 0 := by
    obtain ⟨g, hg, he⟩ := profile p hp
    have hd := ((hg.differentiable (by norm_num) p.1).hasFDerivAt).comp p
      (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
    rw [dy, he.fderiv_eq]
    change fderiv ℝ (g ∘ Prod.fst) p (0, 1) = 0
    simp [hd.fderiv]
  intro claim
  obtain ⟨l, r, fac⟩ := claim Ω hΩ φ smooth (by
    intro p hp
    have hz : dy φ =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [hΩ.mem_nhds hp] with q hq using vertical q hq
    simp [dx, hz.fderiv_eq, vertical p hp])
  have corner (x y : ℝ) (hy : y ≠ 0) :=
    fac (x, y) (show (x, y) ∈ Ω from (lt_or_gt_of_ne hy).elim
      (fun h => Or.inr (Or.inl h)) Or.inl)
  have a := corner (-1) 1 (by norm_num)
  have b := corner (-1) (-1) (by norm_num)
  have c := corner 1 1 (by norm_num)
  have d := corner 1 (-1) (by norm_num)
  norm_num [φ, expNegInvGlue.zero_of_nonpos (show (-1 : ℝ) ≤ 0 by norm_num)] at a b c d
  have hl : l (-1) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at a
    exact one_ne_zero a
  have h : r 1 = r (-1) := mul_left_cancel₀ hl (a.symm.trans b)
  rw [h, ← d] at c
  linarith [expNegInvGlue.pos_of_pos (show 0 < (1 : ℝ) by norm_num)]
