import Mathlib

/-!
# Characteriszation of certain kinds of polynomials

Source: https://mathoverflow.net/questions/78777
Credit: @marcusbuffett

The real bivariate polynomials whose simultaneous zeros with the swapped
polynomial form a finite set of pairs (x,y) with x equal to the conjugate of
y admit the following radical-ideal certificate. In each of the coordinates
(x+y)/2 and (x-y)/(2i), a monic product of real linear factors belongs to
the radical of the ideal of the two complexified polynomials.
-/

namespace OMA.S_mo_78777

open MvPolynomial

noncomputable def swappedIdeal (p : MvPolynomial (Fin 2) ℝ) :
    Ideal (MvPolynomial (Fin 2) ℂ) :=
  let q := map Complex.ofRealHom p
  Ideal.span {q, rename (Equiv.swap (0 : Fin 2) 1) q}

noncomputable def symmetricCoordinate : MvPolynomial (Fin 2) ℂ :=
  C (1 / 2) * (X 0 + X 1)

noncomputable def antisymmetricCoordinate : MvPolynomial (Fin 2) ℂ :=
  C (1 / (2 * Complex.I)) * (X 0 - X 1)

noncomputable def realFactorProduct (q : MvPolynomial (Fin 2) ℂ) (s : Finset ℝ) :
    MvPolynomial (Fin 2) ℂ :=
  ∏ r ∈ s, (q - C (r : ℂ))

theorem main :
  ∀ p : MvPolynomial (Fin 2) ℝ,
    ((zeroLocus ℂ (swappedIdeal p)).Finite ∧
      ∀ z ∈ zeroLocus ℂ (swappedIdeal p), z 0 = star (z 1)) ↔
    ∃ s t : Finset ℝ,
      realFactorProduct symmetricCoordinate s ∈ (swappedIdeal p).radical ∧
      realFactorProduct antisymmetricCoordinate t ∈ (swappedIdeal p).radical := by
  sorry

end OMA.S_mo_78777
