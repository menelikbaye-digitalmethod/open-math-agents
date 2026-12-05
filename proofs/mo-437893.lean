import OMAStatements.S_mo_437893
import Mathlib

open OMA.S_mo_437893

private lemma tconst (a : ℝ) : IsTorusFun (fun _ => a) := ⟨contDiff_const, by simp⟩

theorem OMA.solution : type_of% @OMA.S_mo_437893.main := by
  let oneF : ℝ × ℝ → ℝ := fun _ => 1
  let zeroF : ℝ × ℝ → ℝ := fun _ => 0
  let sinF : ℝ × ℝ → ℝ := fun p => Real.sin p.2
  refine ⟨oneF, (oneF,zeroF), ⟨tconst 1, fun _ => one_ne_zero⟩,
    ⟨tconst 1,tconst 0⟩, ⟨0,?_⟩, ?_⟩
  · intro p; simp [divWrt,dx,dy,oneF,zeroF]
  · intro ρ hρ
    refine ⟨(zeroF,sinF), ⟨tconst 0,Real.contDiff_sin.comp contDiff_snd,?_⟩,?_,?_⟩
    · intro x y; simp [sinF,Real.sin_add_two_pi]
    · intro p; simp [dx,dy,oneF,zeroF,sinF]
    · intro hd
      have h := hd (0,0)
      have hf : Differentiable ℝ (fun t : ℝ => ρ (0,t)) :=
        (hρ.1.1.differentiable (by decide)).comp (show Differentiable ℝ (fun t : ℝ => ((0:ℝ),t)) by fun_prop)
      have d := ((hf 0).hasDerivAt.mul (Real.hasDerivAt_sin 0)).deriv
      simp only [divWrt, dx, dy, zeroF, sinF, mul_zero, deriv_const, zero_add] at h
      change deriv ((fun t : ℝ => ρ (0,t)) * Real.sin) 0 / ρ (0,0) = 0 at h
      rw [d] at h
      simp [hρ.2 (0,0)] at h
