import Mathlib

open scoped BigOperators

namespace OMA.S_mo_498134

abbrev Exponent (d n : ℕ) :=
  {a : Fin d → Fin (n + 1) // (∑ i : Fin d, (a i).val) = n}

def twice {d n : ℕ} (a : Exponent d n) : Exponent d (2 * n) :=
  ⟨fun i => ⟨2 * (a.val i).val, by have h := (a.val i).isLt; omega⟩, by
    change (∑ i : Fin d, 2 * (a.val i).val) = 2 * n
    rw [← Finset.mul_sum, a.property]⟩

def addsTo {d n : ℕ} (a b : Exponent d n) (c : Exponent d (2 * n)) : Prop :=
  ∀ i, (a.val i).val + (b.val i).val = (c.val i).val

noncomputable def squareCoeff {d n : ℕ} (f : Exponent d n → ℝ)
    (c : Exponent d (2 * n)) : ℝ := by
  classical
  exact ∑ a, ∑ b, if addsTo a b c then f a * f b else 0

noncomputable def evenCoeff {d n : ℕ} (t : Exponent d n → ℝ)
    (c : Exponent d (2 * n)) : ℝ := by
  classical
  exact ∑ a, if twice a = c then t a else 0

def IsSOS {d n : ℕ} (t : Exponent d n → ℝ) : Prop :=
  ∃ (k : ℕ) (f : Fin k → Exponent d n → ℝ),
    ∀ c, evenCoeff t c = ∑ i, squareCoeff (f i) c

/--
The dual of the sum-of-squares cone of symmetric order-n tensors on R^d
is characterized by positive semidefiniteness of a matrix indexed by
degree-n monomials. Its (a,b) entry is the tensor entry at (a+b)/2 when a+b
is coordinatewise even, and zero otherwise.

The coordinate q(a) is the common tensor entry at ordered tuples with
multiplicity vector a. The coordinate t(a) is the coefficient of X^(2a)
in the question's polynomial. It equals the common tensor entry times
the number of such tuples, so the tensor inner product is the dot product
of q and t. A homogeneous degree-2n sum of squares may be represented
using homogeneous degree-n summands.

https://mathoverflow.net/questions/498134
Formalized by @s66lem.
-/
theorem main :
    ∀ (d n : ℕ) (q : Exponent d n → ℝ),
      (∀ t : Exponent d n → ℝ, IsSOS t → 0 ≤ ∑ a, q a * t a) ↔
        ∀ f : Exponent d n → ℝ, 0 ≤ ∑ a, q a * squareCoeff f (twice a) := by sorry

end OMA.S_mo_498134
