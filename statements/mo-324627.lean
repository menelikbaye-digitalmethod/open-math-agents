import Mathlib

/-!
# A threefold with a smooth singular curve of genus at least two

Source: https://mathoverflow.net/questions/324627
Credit: @romechenko

The homogeneous vanishing ideal of the singular cone is prime. The
linear Hilbert polynomial gives the dimension and genus of its
projective curve. Hessian rank three away from the vertex gives
smoothness there and a nondegenerate quadratic form transverse to the
curve, the local analytic product of an A₁ surface singularity and a
smooth curve.

A quartic candidate is the sum of the squares of the three quadrics
`∑ xᵢ²`, `∑ i xᵢ²`, and `∑ i² xᵢ²`, for indices `i = 0,…,4`. Their
common projective zero locus is a smooth complete intersection of
genus five. The derivative columns on the support of x are nonzero
multiples of distinct Vandermonde columns. Any three such columns
are independent, and the Gram matrix of any one or two columns is
nonsingular. The quartic is therefore singular exactly at that
complete intersection and has Hessian rank three there. The smooth
complete intersection is connected. Distinct components of a reducible
quartic would meet in the singular locus in dimension at least two,
and a repeated factor would make a whole component singular.
-/

namespace OMA.S_mo_324627

abbrev Coordinates := Fin 5 → ℂ
abbrev Forms := MvPolynomial (Fin 5) ℂ

def singularCone (F : Forms) : Set Coordinates :=
  {x | MvPolynomial.eval x F = 0 ∧
    ∀ i : Fin 5, MvPolynomial.eval x (MvPolynomial.pderiv i F) = 0}

noncomputable def hessianAt (F : Forms) (x : Coordinates) : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun i j =>
    MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.pderiv j F))

noncomputable def evaluationOn (S : Set Coordinates) : Forms →ₐ[ℂ] (S → ℂ) :=
  MvPolynomial.aeval (fun i x => x.1 i)

noncomputable def hilbertFunction (S : Set Coordinates) (m : ℕ) : ℕ :=
  Module.finrank ℂ
    (((evaluationOn S).toLinearMap.comp
      (MvPolynomial.homogeneousSubmodule (Fin 5) ℂ m).subtype).range)

theorem main :
    ∃ (d : ℕ) (F : Forms),
      (d = 3 ∨ d = 4) ∧ F.IsHomogeneous d ∧ Irreducible F ∧
      let S := singularCone F
      (RingHom.ker (evaluationOn S).toRingHom).IsPrime ∧
      (∀ x ∈ S, x ≠ 0 → (hessianAt F x).rank = 3) ∧
      (∃ (deg genus cutoff : ℕ), 0 < deg ∧ 2 ≤ genus ∧
        ∀ m ≥ cutoff, hilbertFunction S m + genus = deg * m + 1) := by
  sorry

end OMA.S_mo_324627
