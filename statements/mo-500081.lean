import Mathlib

/-!
# Regularity of independently changed elementary symmetric polynomials
Source: https://mathoverflow.net/questions/500081

For each positive degree the rows of its matrix give its linear forms.
Over a field or the integers an invertible choice of each matrix gives the
bases in the question. The elimination criterion works even without the
invertibility assumption and for any nonzero commutative coefficient ring.
It tests one contraction of a principal polynomial ideal for each prefix.
-/
namespace OMA.S_mo_500081
open Polynomial
open scoped Polynomial

abbrev Poly (R : Type) [CommRing R] (n : ℕ) := MvPolynomial (Fin n) R

noncomputable def mixed {R : Type} [CommRing R] {n : ℕ}
    (A : Fin n → Matrix (Fin n) (Fin n) R) (i : Fin n) : Poly R n :=
  ∑ t ∈ Finset.univ.powersetCard (i.val+1),
    ∏ j ∈ t, ∑ k, MvPolynomial.C (A i j k) * MvPolynomial.X k

/-- In the quotient by the preceding equations, eliminate the new variable T
from the single equation f T - 1. The contracted ideal belongs to the quotient
ring; it must be zero, so this is an ideal equality test. -/
noncomputable def elimination {S : Type} [CommRing S] (I : Ideal S) (f : S) : Ideal (S ⧸ I) :=
  Ideal.comap Polynomial.C
    (Ideal.span {Polynomial.C (Ideal.Quotient.mk I f) * Polynomial.X - 1})

theorem main : ∀ (R : Type) [CommRing R] [Nontrivial R] (n : ℕ)
    (A : Fin n → Matrix (Fin n) (Fin n) R),
    let F := List.ofFn (mixed A)
    RingTheory.Sequence.IsRegular (Poly R n) F ↔
      ∀ (i : ℕ) (h : i < F.length), elimination (Ideal.ofList (F.take i)) F[i] = ⊥ := by
  sorry
end OMA.S_mo_500081
