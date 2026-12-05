import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.SetTheory.Cardinal.Finite

namespace OMA.S_mo_251560

abbrev Point := ℝ × ℝ

def closedMeet (a b c d : Point) : Prop :=
  ∃ t s : ℝ, 0≤t ∧ t≤1 ∧ 0≤s ∧ s≤1 ∧
    a.1+t*(b.1-a.1) = c.1+s*(d.1-c.1) ∧
    a.2+t*(b.2-a.2) = c.2+s*(d.2-c.2)

def orient (a b c : Point) : ℝ :=
  (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)

def intervalOverlap (a b c d : ℝ) : Prop :=
  max (min a b) (min c d) ≤ min (max a b) (max c d)

def boxOverlap (a b c d : Point) : Prop :=
  intervalOverlap a.1 b.1 c.1 d.1 ∧ intervalOverlap a.2 b.2 c.2 d.2

def testMeet (a b c d : Point) : Prop :=
  boxOverlap a b c d ∧ orient a b c*orient a b d ≤ 0 ∧ orient c d a*orient c d b ≤ 0

end OMA.S_mo_251560

/-!
# Crossing polynomials of red–blue perfect matchings

Source: https://mathoverflow.net/questions/251560
Credit: @davidNbreslauer

All 2n points are distinct. A pair of matched closed segments meeting counts
once, also at an endpoint on the other segment or along a common subsegment.
This pair-count convention agrees with the source's multivariate refinement;
several pairs that meet at a common point are counted separately.

A mark specifies two ordered red indices i < j and the two distinct blue indices
to which they are matched. A finite mask records which marks intersect. Its
feasibility test uses signs of quadratic oriented areas and coordinate orders,
including zero signs. All these constraints are semialgebraic with integral
coefficients, so enumerating masks and testing real feasibility by quantifier
elimination is finite. For each feasible mask, its profile counts compatible
subsets of marks, weighted by a factorial depending on the number of prescribed
red indices. The number of distinct profiles is exactly the requested count.
-/

namespace OMA.S_mo_251560
noncomputable section
open Polynomial

abbrev Pair (n : ℕ) := Fin n × Fin n
abbrev Mark (n : ℕ) := Pair n × Pair n
abbrev Mask (n : ℕ) := Finset (Mark n)

def distinct {n : ℕ} (A B : Fin n → Point) : Prop := Function.Injective (Sum.elim A B)

def valid {n : ℕ} (m : Mark n) : Prop := m.1.1 < m.1.2 ∧ m.2.1≠m.2.2

def fitsMark {n : ℕ} (p : Equiv.Perm (Fin n)) (m : Mark n) : Prop :=
  p m.1.1=m.2.1 ∧ p m.1.2=m.2.2

def realization {n : ℕ} (T : Mask n) : Prop :=
  ∃ A B : Fin n → Point, distinct A B ∧ ∀ m : Mark n,
    m∈T ↔ valid m ∧ testMeet (A m.1.1) (B m.2.1) (A m.1.2) (B m.2.2)

def geomMask {n : ℕ} (A B : Fin n → Point) : Mask n := by
  classical
  exact Finset.univ.filter fun m => valid m ∧ testMeet (A m.1.1) (B m.2.1) (A m.1.2) (B m.2.2)

def crosses {n : ℕ} (A B : Fin n → Point) (p : Equiv.Perm (Fin n)) : Finset (Pair n) := by
  classical
  exact Finset.univ.filter fun ij => ij.1 < ij.2 ∧ closedMeet (A ij.1) (B (p ij.1)) (A ij.2) (B (p ij.2))

def domain {n : ℕ} (U : Mask n) : Finset (Fin n) :=
  U.image (fun m => m.1.1) ∪ U.image (fun m => m.1.2)

def weight {n : ℕ} (U : Mask n) : ℕ := by
  classical
  exact if ∃ p : Equiv.Perm (Fin n), ∀ m ∈ U, fitsMark p m then (n-(domain U).card).factorial else 0

def profile {n : ℕ} (T : Mask n) : Polynomial ℤ :=
  ∑ U ∈ T.powerset, C (weight U : ℤ)*X^U.card

def profiles (n : ℕ) : Finset (Polynomial ℤ) := by
  classical
  exact ((Finset.univ : Finset (Mark n)).powerset.filter realization).image profile

def crossingPolynomial {n : ℕ} (A B : Fin n → Point) : Polynomial ℤ :=
  ∑ p : Equiv.Perm (Fin n), X^(crosses A B p).card

def attainable (n : ℕ) : Set (Polynomial ℤ) :=
  {f | ∃ A B : Fin n → Point, distinct A B ∧ crossingPolynomial A B=f}

end
end OMA.S_mo_251560

namespace OMA.S_mo_251560
noncomputable section
open Polynomial
open scoped Classical

theorem main : (∀ (n : ℕ) (A B : Fin n → Point) (R : Type) [CommRing R] (z : Pair n → R),
      ∑ p : Equiv.Perm (Fin n), ∏ ij ∈ crosses A B p, z ij =
        ∑ U ∈ (geomMask A B).powerset, (weight U : R) * ∏ m ∈ U, (z m.1-1)) ∧
    (∀ n : ℕ, attainable n = ↑((profiles n).image (fun g => g.comp (X-1))) ∧
      Nat.card (attainable n) = (profiles n).card) ∧
    attainable 2 = {(2 : Polynomial ℤ), 1+X, 2*X} := by
  sorry

end
end OMA.S_mo_251560
