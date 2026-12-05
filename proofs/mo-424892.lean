import OMAStatements.S_mo_424892
import Mathlib

open OMA.S_mo_424892

theorem OMA.solution : type_of% @OMA.S_mo_424892.main := by
  intro b
  refine ⟨?_, ?_, ?_⟩
  · intro X Z w
    simp only [fiber, zero_pow (by decide : 2 ≠ 0), mul_eq_zero]
    constructor
    · rintro ⟨h|h, hw⟩
      · exact Or.inl ⟨h, by simpa [h] using hw⟩
      · exact Or.inr ⟨h, by simpa [h] using hw⟩
    · rintro (⟨rfl,h⟩|⟨rfl,h⟩) <;> simp [h]
  · intro s v hs
    field_simp
    ring_nf
  · intro t ht
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y hx
      unfold fiber
      have h : t*x*(t/x) = t^2 := by field_simp
      simp only [h, true_and]
      field_simp
      ring_nf
    · intro X Z w h
      have hX : X ≠ 0 := by
        intro e
        have he : t^2 = 0 := by simpa [e] using h.1.symm
        exact (pow_ne_zero 2 ht) he
      refine ⟨X/t, w/(X/t), div_ne_zero hX ht, ?_, ?_, ?_⟩
      · field_simp
      · field_simp
        linear_combination h.1
      · field_simp
    · intro x y hx
      rw [WeierstrassCurve.Affine.equation_iff]
      simp only [model, zero_mul, add_zero]
      field_simp
    · rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
      have h : (model t b).Δ = 16*t^4*(b^2-4*t^2) := by
        simp [model, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
        ring
      rw [h]
      simp [ht, sub_ne_zero]
