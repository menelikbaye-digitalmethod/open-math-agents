import OMAStatements.S_mo_159276
import Mathlib
open OMA.S_mo_159276
open scoped ContDiff
theorem OMA.solution : type_of% @OMA.S_mo_159276.main := by
  intro c hc _ _ hclosed hind he
  have hd : ContDiff ℝ ∞ (deriv c) := hc.deriv'
  have hs : ContDiff ℝ ∞ (tangent c) := (hc.comp contDiff_fst).add (contDiff_snd.smul (hd.comp contDiff_fst))
  refine ⟨_, tangent c, hclosed.isOpen_compl.preimage hs.continuous, ?_, he, hs.contDiffOn, ?_⟩
  · ext y
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨⟨p,rfl⟩,hp⟩
    · rintro ⟨⟨p,rfl⟩,hp⟩
      exact ⟨p,hp,rfl⟩
  · intro p hp
    have hu : p.2 ≠ 0 := by
      intro h
      apply hp
      exact ⟨p.1, by simp [tangent,h]⟩
    have h₁ := ((hc.differentiable (by simp) p.1).hasDerivAt.hasFDerivAt).comp p hasFDerivAt_fst
    have h₂ := ((hd.differentiable (by simp) p.1).hasDerivAt.hasFDerivAt).comp p hasFDerivAt_fst
    have H := h₁.add ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).smul h₂)
    rw [show fderiv ℝ (tangent c) p = _ from H.fderiv]
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    change x.1 • deriv c p.1 + (p.2 • (x.1 • deriv (deriv c) p.1) + x.2 • deriv c p.1) = 0 at hx
    have hh := hind p.1 (x.1+x.2) (p.2*x.1) (by rw [add_smul, mul_smul]; simpa only [add_assoc,add_comm,add_left_comm] using hx)
    have hz := (mul_eq_zero.mp hh.2).resolve_left hu
    exact Prod.ext hz (by simpa [hz] using hh.1)
