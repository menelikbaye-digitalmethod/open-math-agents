import Mathlib

/-!
Source: https://mathoverflow.net/questions/275945
Credit: @joaonevess

The shape of the equation does not matter, but it is a finite linear
combination of monomials in yᵢ. [...] Suppose the affine k-scheme V_{α₀}
is integral. [...] Then I ask whether one can find an open neighborhood
U ⊂ 𝔸⁴ of α₀ such that for each α ∈ U, the fiber V_α is irreducible.

The posted answer concerns geometric factorization. The disproof here
answers the question with its stated hypothesis of integrality over k.
Over ℚ the fiber y² + 1 = 0 is integral, while every Zariski neighborhood
of its coefficient vector contains a fiber y² − t² = 0 for a nonzero
rational t, which has two distinct components.

The characteristic-zero field is k. The finite list of distinct monomials
is given by their exponent vectors s. The ambient coefficient space is
the prime spectrum of the polynomial ring in one coefficient per monomial.
The center is the k-point with coefficients c₀. A fiber is the spectrum
of the quotient by the specialized polynomial over the parameter point's
residue field. The condition that all listed coefficients remain nonzero
restricts the family to an open neighborhood of the center, with all
unlisted coefficients identically zero. IsDomain expresses integrality
of the starting affine scheme and IrreducibleSpace expresses
irreducibility of the underlying space of the fibers.

The last sentence of the question mentions possible systems of equations
as motivation. The explicit question asks about one equation of arbitrary
finite monomial support. This counterexample also occurs in that broader
setting since a single equation is already a system.
-/

namespace OMA.S_mo_275945

open Set

noncomputable def parameterPoint {k : Type} [Field k] {m : ℕ} (c : Fin m → k) :
    PrimeSpectrum (MvPolynomial (Fin m) k) :=
  ⟨RingHom.ker (MvPolynomial.eval c), RingHom.ker_isPrime _⟩

noncomputable def equation {k : Type} [CommRing k] {n m : ℕ}
    (s : Fin m → (Fin n →₀ ℕ)) (c : Fin m → k) : MvPolynomial (Fin n) k :=
  ∑ i, MvPolynomial.monomial (s i) (c i)

noncomputable def fiberCoeff {k : Type} [Field k] {m : ℕ}
    (p : PrimeSpectrum (MvPolynomial (Fin m) k)) (i : Fin m) : p.asIdeal.ResidueField :=
  algebraMap (MvPolynomial (Fin m) k) p.asIdeal.ResidueField (MvPolynomial.X i)

abbrev hypersurfaceRing {k : Type} [CommRing k] {n : ℕ} (f : MvPolynomial (Fin n) k) :=
  MvPolynomial (Fin n) k ⧸ Ideal.span {f}

theorem main :
    ∀ (k : Type) [Field k] [CharZero k] (n m : ℕ)
      (s : Fin m ↪ (Fin n →₀ ℕ)) (c₀ : Fin m → k),
      (∀ i, c₀ i ≠ 0) →
      IsDomain (hypersurfaceRing (equation s c₀)) →
      ∃ U : Set (PrimeSpectrum (MvPolynomial (Fin m) k)),
        IsOpen U ∧ parameterPoint c₀ ∈ U ∧
          ∀ p ∈ U, (∀ i, fiberCoeff p i ≠ 0) →
            IrreducibleSpace (PrimeSpectrum (hypersurfaceRing (equation s (fiberCoeff p)))) := by sorry

end OMA.S_mo_275945
