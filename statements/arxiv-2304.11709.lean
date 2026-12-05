import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.NumberTheory.Wilson
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.FieldTheory.Finite.Basic

namespace OMA.S_arxiv_2304_11709

open Polynomial

/-- The coefficient of dx in the Cartier image of f dx on the affine line over F_p.
This extracts the monomials of degree p j + p - 1 and sends them to degree j. -/
noncomputable def cartier (p : ℕ) (f : (ZMod p)[X]) : (ZMod p)[X] :=
  (contract p (X * f)).divX

/-- Drinfeld, Lemma 5.4.2, for the affine line over F_p in its standard coordinate. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime] (f : (ZMod p)[X]),
    cartier p f ^ p = -(derivative^[p - 1] f) := by sorry

end OMA.S_arxiv_2304_11709
