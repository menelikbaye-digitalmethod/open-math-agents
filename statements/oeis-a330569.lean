import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic

/-!
# OEIS A330569: bottom facet heights of the Conant gasket

Sources: https://oeis.org/A330569 and https://oeis.org/A328078.
The bar recurrences are equations (1), (3), (5), and (6) of M. Douglas McIlroy,
*Reasoning about the Conant Gasket*, https://digitalcommons.dartmouth.edu/cs_tr/385/.
-/

namespace OMA.S_oeis_a330569

/-- Vertical and horizontal unit bars starting at lattice point `(i, j)`.
The value 1 denotes a bar and 0 denotes a gap. Doubling a gasket copies its
bars onto the even lines. On an odd line the pen alternates at each
perpendicular bar, first for the vertical lines and then for the horizontal ones. -/
def gasket (i j : ℕ) : ZMod 2 × ZMod 2 :=
  if i + j = 0 then (1, 1)
  else
    let v := if i % 2 = 0 then (gasket (i / 2) (j / 2)).1
      else (if 2 ≤ j then (gasket i (j - 2)).1 else 0) + (gasket (i / 2) (j / 2)).2
    let h := if j % 2 = 0 then (gasket (i / 2) (j / 2)).2
      else (if 0 < i then (gasket (i - 1) j).2 else 0) + v
    (v, h)
termination_by i + j
decreasing_by all_goals omega

/-- The bottom facet in column `n` occupies the unit strip from `n - 1` to `n`.
It has bars along all four sides and no horizontal bars through its interior. -/
def IsBottomHeight (n height : ℕ) : Prop :=
  0 < height ∧
    (gasket (n - 1) 0).2 = 1 ∧ (gasket (n - 1) height).2 = 1 ∧
    (∀ j : ℕ, 0 < j → j < height → (gasket (n - 1) j).2 = 0) ∧
    (∀ j : ℕ, j < height → (gasket (n - 1) j).1 = 1 ∧ (gasket n j).1 = 1)

/-- The A330569 height as a function of the column index’s 2-adic valuation. -/
def heightForValuation : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 ^ k + 1

/-- In the Conant gasket, the bottom facet of column `n` has the height in A330569. -/
theorem main :
    ∀ n : ℕ, 0 < n → IsBottomHeight n (heightForValuation (n.factorization 2)) := by sorry

end OMA.S_oeis_a330569
