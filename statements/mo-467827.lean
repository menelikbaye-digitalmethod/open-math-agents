import Mathlib

/-!
# A local-global principle for polynomial differential equations

Source: https://mathoverflow.net/questions/467827

Both implications fail. The counterexample has no integral polynomial solution,
even though it has polynomial solutions and a p-closed vector field for all
sufficiently large primes.
-/

namespace OMA.S_mo_467827

open MvPolynomial

def solves {ι R : Type} [CommRing R] (V : ι → MvPolynomial ι R)
    (u : ι → Polynomial R) : Prop :=
  ∀ i, (u i).eval 0 = 0 ∧ (u i).derivative = aeval u (V i)

noncomputable def reduce (p : ℕ) {ι : Type} (V : ι → MvPolynomial ι ℤ) :
    ι → MvPolynomial ι (ZMod p) := fun i => map (Int.castRingHom (ZMod p)) (V i)

def pClosed {ι : Type} (p : ℕ) (V : ι → MvPolynomial ι (ZMod p)) : Prop :=
  ∀ f, ((mkDerivation (ZMod p) V)^[p]) f = 0

theorem main :
    ∃ (ι : Type) (_ : Fintype ι) (V : ι → MvPolynomial ι ℤ) (N : ℕ),
      (∀ p : ℕ, p.Prime → N < p →
        (∃ u : ι → Polynomial (ZMod p), solves (reduce p V) u) ∧ pClosed p (reduce p V)) ∧
      ¬ ∃ u : ι → Polynomial ℤ, solves V u := by
  sorry

end OMA.S_mo_467827
