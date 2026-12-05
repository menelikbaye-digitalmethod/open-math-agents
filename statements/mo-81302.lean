import Mathlib

/-! # Intersection Theory on a toric variety
https://mathoverflow.net/questions/81302

Monomial-ideal model of the four affine charts of the product fan. On an
upper chart the top-ray orbit closure is the coordinate boundary: its ideal
has as monomials precisely the regular characters vanishing on the top ray
(the complement of the dual face). On a lower chart it has unit ideal.
-/
namespace OMA.S_mo_81302
abbrev M := ℤ × ℤ

def pair (m v : M) : ℤ := m.1*v.1 + m.2*v.2

/-- True selects the positive ray on the respective axis. -/
def horiz (right : Bool) : M := (if right then 1 else -1, 0)
def vert (upper : Bool) : M := (0, if upper then 1 else -1)

/-- Character monoid of the quadrant chart (integral dual cone). -/
def regular (right upper : Bool) (a : M) : Prop :=
  0 ≤ pair a (horiz right) ∧ 0 ≤ pair a (vert upper)

/-- Exponents in the monomial ideal of the orbit closure of the top ray. -/
def topIdeal (r t : Bool) (a : M) : Prop :=
  regular r t a ∧ (t = true → pair a (vert true) > 0)

/-- The ideal of D is generated on this chart by the character χ^(-m):
 its exponent set is -m plus the chart monoid. Thus χ^m generates O(D). -/
def LocalDatum (r t : Bool) (m : M) : Prop :=
  ∀ a : M, topIdeal r t a ↔ regular r t (a + m)

def datum (upper : Bool) : M := (0, if upper then -1 else 0)

/-- Projection modulo the horizontal wall is the second coordinate. -/
def Lift (u : M) : Prop := 0 ≤ u.1 ∧ u.2 = -1

theorem main :
    (∀ r t m, LocalDatum r t m ↔ m = datum t) ∧ Lift (1,-1) ∧
    (∀ m m' u, LocalDatum true true m → LocalDatum true false m' → Lift u →
      pair (m - m') u = 1) := by sorry
end OMA.S_mo_81302
