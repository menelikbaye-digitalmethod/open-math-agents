import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Matrix.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.NormNum

/-!
# Is the normalised Kauffman bracket more powerful than the Kauffman bracket?

Source: https://mathoverflow.net/questions/140893

The existential question is represented by closures of signed braid words on positive numbers of
strands. Alexander's braid theorem gives such a representative for every knot. The closure is a
knot exactly when the strand permutation has a single orbit, including the one-strand case.
Different normalized brackets already imply distinct knots.

The polynomials are computed by the two-state Temperley–Lieb evaluation of the braid closure.
In the ordered mixed-color basis `false,true`, `true,false`, the cup-cap operator has matrix
`[[-A², 1], [1, -A⁻²]]` and vanishes on equal colors. It is obtained from the cup with
coefficients `A, -A⁻¹` and the cap with coefficients `-A, A⁻¹`. These tensors satisfy
the two straightening identities. A closed circle evaluates to `-A² - A⁻²`, and closing the
strands weights each color by `-A²` or `-A⁻²`, respectively. Thus the quantum trace evaluates
the bracket state sum with a circle factor for every component of the resolved diagram.
The positive and negative crossings are `A I + A⁻¹ E` and `A⁻¹ I + A E`.
The local matrix below incorporates the writhe monomial, leaving a factor of `-1`
per crossing to the global sign. Division by one circle factor gives the usual bracket
normalization in which a single circle has value one. The comparison takes place in the
fraction field of the integer Laurent polynomial ring, into which that ring embeds.
-/

namespace OMA.S_mo_140893

open scoped BigOperators
open LaurentPolynomial

noncomputable section

abbrev Laurent := LaurentPolynomial ℤ

structure Crossing (n : ℕ) where
  left : Fin n
  right : Fin n
  adjacent : right.val = left.val + 1
  positive : Bool

def Crossing.sign {n : ℕ} (c : Crossing n) : ℤ :=
  if c.positive then 1 else -1

def Crossing.swap {n : ℕ} (c : Crossing n) : Equiv.Perm (Fin n) :=
  Equiv.swap c.left c.right

def strandPerm {n : ℕ} (w : List (Crossing n)) : Equiv.Perm (Fin n) :=
  (w.map Crossing.swap).prod

def IsKnot {n : ℕ} (w : List (Crossing (n + 1))) : Prop :=
  ∀ i j, (strandPerm w).SameCycle i j

abbrev Colors (n : ℕ) := Fin n → Bool

def colorExponent (b : Bool) : ℤ := if b then -2 else 2

def crossingMatrix {n : ℕ} (c : Crossing n) : Matrix (Colors n) (Colors n) Laurent := by
  classical
  exact Matrix.of fun x y =>
    (if y = x ∘ c.swap then
      T (if x c.left = x c.right then -2 * c.sign else -4 * c.sign)
    else 0) +
    if y = x ∧ x c.left ≠ x c.right then
      T (-2 * c.sign) - T (-4 * c.sign + colorExponent (x c.left))
    else 0

def braidMatrix {n : ℕ} (w : List (Crossing n)) : Matrix (Colors n) (Colors n) Laurent :=
  (w.map crossingMatrix).prod

def colorWeight {n : ℕ} (x : Colors n) : Laurent :=
  T (∑ i, colorExponent (x i))

def normalizedNumerator {n : ℕ} (w : List (Crossing n)) : Laurent :=
  (-1) ^ (n + w.length) * ∑ x, colorWeight x * braidMatrix w x x

def twistUnit : Laurentˣ where
  val := -T 3
  inv := -T (-3)
  val_inv := by rw [neg_mul_neg, ← T_add]; norm_num
  inv_val := by rw [neg_mul_neg, ← T_add]; norm_num

def writhe {n : ℕ} (w : List (Crossing n)) : ℤ :=
  (w.map Crossing.sign).sum

def circleFactor : Laurent := -T 2 - T (-2)

def normalizedBracket {n : ℕ} (w : List (Crossing n)) : FractionRing Laurent :=
  algebraMap Laurent (FractionRing Laurent) (normalizedNumerator w) /
    algebraMap Laurent (FractionRing Laurent) circleFactor

def bracket {n : ℕ} (w : List (Crossing n)) : FractionRing Laurent :=
  algebraMap Laurent (FractionRing Laurent) (↑(twistUnit ^ writhe w) : Laurent) *
    normalizedBracket w

theorem main :
    ∃ (n m : ℕ) (u : List (Crossing (n + 1))) (v : List (Crossing (m + 1))),
      IsKnot u ∧ IsKnot v ∧
      (∃ k : ℤ, bracket u =
        algebraMap Laurent (FractionRing Laurent) (↑(twistUnit ^ k) : Laurent) * bracket v) ∧
      normalizedBracket u ≠ normalizedBracket v := by sorry

end
end OMA.S_mo_140893
