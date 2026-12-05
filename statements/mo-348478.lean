import Mathlib
/-! # Links between differing notions of pseudomeasure
https://mathoverflow.net/questions/348478

On the circle the compact-support test space is C(𝕋). The Fourier-side
model of the Fourier-algebra dual is the bounded sequences on ℤ (the dual
of ℓ¹(ℤ)). Restricting a Folland functional to the characters gives an
injective map into that model.
-/
namespace OMA.S_mo_348478
abbrev Folland := C(UnitAddCircle, ℂ) →L[ℂ] ℂ
noncomputable def transform (L : Folland) (n : ℤ) : ℂ := L (fourier n)
theorem main : (∀ (L : Folland) (n : ℤ), ‖transform L n‖ ≤ ‖L‖) ∧
  Function.Injective transform := by sorry
end OMA.S_mo_348478
