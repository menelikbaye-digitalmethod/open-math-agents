import Mathlib

/-!
# Plancherel measure and dimension

This formalizes the coefficient calculation behind the Peter--Weyl description of
Plancherel measure for a compact group. The dual is represented by a type `ι` of
irreducible labels; `dim` is the positive dimension of the corresponding
irreducible representation and `weight` is its atomic mass. The hypothesis
`inversion` is Fourier inversion at the identity, written for all finitely
supported functions on the dual. Thus the theorem identifies each atom without
assuming that the dual is finite.

In the usual normalized Haar convention, Peter--Weyl theory supplies this
identity with the right hand side the sum of `dim π * f π`. The theorem then
shows that the atomic mass is the dimension, not its reciprocal in general.

Source: https://mathoverflow.net/questions/318938
-/
namespace OMA.S_mo_318938

theorem main :
    ∀ {ι : Type*}
      (dim : ι → ℕ)
      (weight : ι → ℝ),
      (∀ i, 0 < dim i) →
      (∀ i, 0 ≤ weight i) →
      (∀ f : ι →₀ ℝ,
        f.sum (fun i a => weight i * a) =
          f.sum (fun i a => (dim i : ℝ) * a)) →
      (∀ i, weight i = (dim i : ℝ)) ∧
        ((∀ i, weight i = (dim i : ℝ)⁻¹) ↔ ∀ i, dim i = 1) := by
  sorry

end OMA.S_mo_318938
