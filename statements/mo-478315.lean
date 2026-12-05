import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Notation
import Mathlib.NumberTheory.Divisors

/-!
# Are Teichmuller elements needed for universal Witt vectors?

Source: https://mathoverflow.net/questions/478315

Universal Witt vectors are the big Witt vectors, indexed by the positive integers.
Their addition, multiplication, and negation are given by universal integer
polynomials in the original coordinates, uniformly over all commutative rings.
The big Witt polynomials give the ghost ring homomorphisms.

The Teichmüller representative of an element is the vector with that element
in its first coordinate and zero elsewhere. This gives a multiplicative section
of the first coordinate and uses no choice of prime. Its Verschiebung shifts
are the single-coordinate vectors, whose Witt sums give every finite truncation
of a big Witt vector.
-/

namespace OMA.S_mo_478315

/-- The underlying type of the big Witt ring. -/
def BigWitt (R : Type*) := ℕ+ → R

def BigWitt.ofCoords {R : Type*} (x : ℕ+ → R) : BigWitt R := x

def BigWitt.coord {R : Type*} (x : BigWitt R) (n : ℕ+) : R := x n

/-- Extend coordinate evaluation to natural numbers for use in divisor sums. -/
def BigWitt.coordNat {R : Type*} [Zero R] (x : BigWitt R) (n : ℕ) : R :=
  if hn : 0 < n then x.coord ⟨n, hn⟩ else 0

/-- The universal Witt polynomial in degree (n), evaluated on the coordinates. -/
def ghost {R : Type*} [CommRing R] (x : BigWitt R) (n : ℕ+) : R :=
  ∑ d ∈ (n : ℕ).divisors, (d : R) * x.coordNat d ^ ((n : ℕ) / d)

/-- A vector supported in one coordinate. In degree one this is the Teichmüller lift. -/
def single {R : Type*} [Zero R] (d : ℕ+) (r : R) : BigWitt R :=
  BigWitt.ofCoords fun n => if n = d then r else 0

def teichmuller {R : Type*} [Zero R] (r : R) : BigWitt R := single 1 r

/-- Verschiebung inserts the coordinates at multiples of its index. -/
def verschiebung {R : Type*} [Zero R] (d : ℕ+) (x : BigWitt R) : BigWitt R :=
  BigWitt.ofCoords fun n =>
    if (d : ℕ) ∣ (n : ℕ) then x.coordNat ((n : ℕ) / (d : ℕ)) else 0

/-- Evaluate a universal polynomial on a family of vectors' original coordinates. -/
noncomputable def evalCoords {ι R : Type*} [CommRing R]
    (x : ι → BigWitt R) (P : MvPolynomial (ι × ℕ+) ℤ) : R :=
  MvPolynomial.eval₂ (Int.castRingHom R) (fun i => (x i.1).coord i.2) P

theorem main :
    ∃ addPoly mulPoly : ℕ+ → MvPolynomial (Bool × ℕ+) ℤ,
    ∃ negPoly : ℕ+ → MvPolynomial (Unit × ℕ+) ℤ,
    ∀ (R : Type*) [CommRing R],
    ∃ ring : CommRing (BigWitt R),
      letI : CommRing (BigWitt R) := ring
      (∀ x y : BigWitt R, ∀ n : ℕ+,
        (x + y).coord n = evalCoords (fun b => if b then x else y) (addPoly n) ∧
        (x * y).coord n = evalCoords (fun b => if b then x else y) (mulPoly n)) ∧
      (∀ x : BigWitt R, ∀ n : ℕ+,
        (-x).coord n = evalCoords (fun _ => x) (negPoly n)) ∧
      (∀ n : ℕ+, ∃ g : BigWitt R →+* R, ∀ x, g x = ghost x n) ∧
      (∀ r : R, (teichmuller r).coord 1 = r) ∧
      teichmuller (0 : R) = 0 ∧ teichmuller (1 : R) = 1 ∧
      (∀ r s : R, teichmuller (r * s) = teichmuller r * teichmuller s) ∧
      (∀ (d : ℕ+) (r : R), verschiebung d (teichmuller r) = single d r) ∧
      (∀ (x : BigWitt R) (N : ℕ) (n : ℕ+), (n : ℕ) ≤ N →
        (∑ d ∈ Finset.Icc 1 N,
          if hd : 0 < d then verschiebung ⟨d, hd⟩ (teichmuller (x.coordNat d)) else 0
        ).coord n = x.coord n) := by
  sorry

end OMA.S_mo_478315
