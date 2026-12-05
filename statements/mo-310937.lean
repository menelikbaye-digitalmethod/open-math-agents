import Mathlib

namespace OMA.S_mo_310937

open scoped BigOperators

/-- The fibre of the dual Lie-algebra map for the diagonal circle at level 1,
intersected with the strictly positive orthant; the reduction is ℂP¹. -/
def positiveMomentSlice : Set (Fin 2 → ℝ) :=
  {x | x 0 + x 1 = 1 ∧ ∀ i, 0 < x i}

/-- The ideal of polynomials vanishing on the complexified diagonal Lie algebra. -/
noncomputable def linearIdeal : Ideal (MvPolynomial (Fin 2) ℂ) :=
  ⨅ z : ℂ, RingHom.ker (MvPolynomial.eval fun _ : Fin 2 => z)

/-- The monomial ideal using strict positivity on the indicated moment slice. -/
noncomputable def monomialIdeal : Ideal (MvPolynomial (Fin 2) ℂ) :=
  Ideal.span {f | ∃ e : Fin 2 →₀ ℕ,
    (∀ x ∈ positiveMomentSlice, 0 < ∑ i, (e i : ℝ) * x i) ∧
    f = MvPolynomial.monomial e 1}

/-- On cohomological algebras related to toric manifolds.
https://mathoverflow.net/questions/310937

The claimed cohomology presentation with the strictly positive orthant,
specialized to the diagonal-circle reduction of ℂ² at positive level.
The complex cohomology algebra of this reduction, ℂP¹, is the dual number
algebra (with its square-zero generator in degree two). -/
theorem main : Nonempty
    ((MvPolynomial (Fin 2) ℂ ⧸ (linearIdeal ⊔ monomialIdeal)) ≃ₐ[ℂ] DualNumber ℂ) := by
  sorry

end OMA.S_mo_310937
