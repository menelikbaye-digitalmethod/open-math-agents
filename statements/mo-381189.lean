import Mathlib

/-! # Conceptual meaning of the Dickson construction
Source: https://mathoverflow.net/questions/381189

View the two copies as the real and imaginary parts of a formal complexification.
`rot` is its complex structure, `coeffStar` acts on the coefficients alone, and
`conj` combines complex conjugation with star on the even coefficients. The
product is characterized by twisted covariance for the complex structure and
reversal under conjugation, without prescribing a four-case multiplication table.
-/
namespace OMA.S_mo_381189
variable {A : Type*} [NonAssocRing A] [StarRing A]
def E (a : A) : A × A := (a,0)
def rot (x : A × A) : A × A := (-x.2,x.1)
def coeffStar (x : A × A) : A × A := (star x.1,star x.2)
def conj (x : A × A) : A × A := (star x.1,-x.2)
def product (x y : A × A) : A × A := (x.1*y.1 - star y.2*x.2, y.2*x.1 + x.2*star y.1)
/-- An extension of the coefficient algebra. Rotation of the first input rotates the output and twists the second input by coefficient conjugation. -/
def Compatible (m : A × A → A × A → A × A) : Prop :=
  (∀ x y z, m (x+y) z = m x z + m y z) ∧
  (∀ x y z, m x (y+z) = m x y + m x z) ∧
  (∀ a b, m (E a) (E b) = E (a*b)) ∧
  (∀ x y, m (rot x) y = rot (m x (coeffStar y))) ∧
  (∀ x y, conj (m x y) = m (conj y) (conj x))

theorem main :
    (∀ m, Compatible (A := A) m ↔ m = product) ∧
    (∀ x : A × A, conj (conj x) = x) ∧
    ((∀ x y z : A × A, product (product x y) z = product x (product y z)) ↔
      (∀ a b c : A, (a*b)*c = a*(b*c)) ∧ (∀ a b : A, a*b=b*a)) := by sorry
end OMA.S_mo_381189
