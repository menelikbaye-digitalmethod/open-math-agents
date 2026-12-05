import Mathlib

/-! # (Partial) crepant resolutions
https://mathoverflow.net/questions/230187

Use the toric lattice of the determinant-one action of order n in the basis
(1,0), (-1/n,1/n). The quadrant has boundary generators (1,0),(1,n).
In these coordinates the canonical support function is the first coordinate.
A one-ray subdivision is strictly partial if some cone still has index > 1.
-/
namespace OMA.S_mo_230187

abbrev Ray := ℤ × ℤ

def det (p q : Ray) := p.1*q.2-p.2*q.1

def StrictPartial (n : ℕ) (p : Ray) : Prop :=
  IsRelPrime p.1 p.2 ∧ 0 < det (1,0) p ∧ 0 < det p (1,n) ∧
  (1 < det (1,0) p ∨ 1 < det p (1,n))

def Crepant (p : Ray) : Prop := p.1 = 1

theorem main : ∀ n : ℕ, 3 ≤ n →
  (∃ p, StrictPartial n p ∧ ¬ Crepant p) ∧
  ∃ p q, StrictPartial n p ∧ StrictPartial n q ∧ Crepant p ∧ Crepant q ∧ p ≠ q := by sorry

end OMA.S_mo_230187
