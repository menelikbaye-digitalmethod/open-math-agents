import Mathlib

/-!
Source: Fred Rohrer, MathOverflow question 332659, May 28, 2019.
https://mathoverflow.net/questions/332659
Original question text: CC BY-SA 4.0.
Credit: @Andyi955

Question (Catenarity and epimorphisms of rings):
Suppose that R is a catenary commutative ring, and let f : R -> R' be an
epimorphism of commutative rings. Must R' be catenary?

A commutative ring R is catenary if for every pair of prime ideals p <= q in
PrimeSpectrum R, there exists a natural number n bounding the lengths of all
finite strictly increasing chains of prime ideals from p to q, such that every
saturated (maximal) finite chain of prime ideals from p to q has length n.
A ring homomorphism f : R ->+* R' is an epimorphism of commutative rings if
it is right-cancellative in the category of commutative rings.
-/

namespace OMA.S_mo_332659

/-- A finite strictly increasing chain of prime ideals is saturated if no prime
ideal can be inserted strictly between two consecutive terms. -/
def IsSaturated {R : Type*} [CommRing R] (c : LTSeries (PrimeSpectrum R)) : Prop :=
  ∀ i : Fin c.length, c i.castSucc ⋖ c i.succ

/-- A commutative ring R is catenary if for every pair of prime ideals p <= q,
there is a natural number n that bounds the length of every finite chain of
prime ideals from p to q and equals the length of every saturated finite chain
from p to q. -/
def IsCatenary (R : Type*) [CommRing R] : Prop :=
  ∀ p q : PrimeSpectrum R, p ≤ q →
    ∃ n : ℕ,
      (∀ c : LTSeries (PrimeSpectrum R), c.head = p → c.last = q → c.length ≤ n) ∧
      (∀ c : LTSeries (PrimeSpectrum R), c.head = p → c.last = q → IsSaturated c → c.length = n)

/-- A ring homomorphism f : R ->+* R' is an epimorphism in the category of
commutative rings if g1.comp f = g2.comp f implies g1 = g2 for all commutative
rings T and ring homomorphisms g1, g2 : R' ->+* T. -/
def IsCommRingEpi {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') : Prop :=
  ∀ (T : Type) [CommRing T] (g₁ g₂ : R' →+* T), g₁.comp f = g₂.comp f → g₁ = g₂

theorem main :
    ∀ (R R' : Type) [CommRing R] [CommRing R'] (f : R →+* R'),
      IsCatenary R → IsCommRingEpi f → IsCatenary R' := by
  sorry

end OMA.S_mo_332659
