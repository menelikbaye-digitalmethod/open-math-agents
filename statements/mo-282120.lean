import Mathlib

/-!
# A finite nonabelian class-two group of bounded exponent

The triples over F₂ with the multiplication below are the 3×3 upper
unitriangular matrices. The identities verify associativity, identity,
inverses, central commutators, fourth powers equal to 1, and noncommutativity.
This gives an explicit bounded-exponent example, not a classification.

Source: https://mathoverflow.net/questions/282120
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_282120

abbrev T := ZMod 2 × ZMod 2 × ZMod 2

def unit : T := (0,0,0)
def mul (u v : T) : T := (u.1+v.1,u.2.1+v.2.1,u.2.2+v.2.2+u.1*v.2.1)
def inv (u : T) : T := (u.1,u.2.1,u.2.2+u.1*u.2.1)
def comm (u v : T) : T := mul (mul (mul u v) (inv u)) (inv v)

theorem main :
  (∀ x y z : T, mul (mul x y) z = mul x (mul y z)) ∧
  (∀ x : T, mul unit x=x ∧ mul x unit=x ∧ mul x (inv x)=unit ∧ mul (inv x) x=unit) ∧
  (∀ x y z : T, mul (comm x y) z=mul z (comm x y)) ∧
  (∀ x : T, mul (mul (mul x x) x) x=unit) ∧
  (∃ x y : T, mul x y ≠ mul y x) := by sorry

end OMA.S_mo_282120