import Mathlib

/-!
# OEIS A358354: squarefreeness of a(n) for n > 60

Source: https://oeis.org/A358354

Credit: @max-otc

Claim: for n > 60, a(n) is squarefree (conjecture of Michael De Vlieger).
Conventions: offset 1; a(n) = n for n ≤ 3; afterwards a(n) is the least m not already among
the earlier terms with rad(m) = rad(rad(a(n-3)) + rad(a(n-1))). The 'not already in the
sequence' condition is not in the quoted definition but is forced by the data (a(4) = 4, a(5) = 8).
The sequence is built as a list, with `build n` holding the first n+3 terms.
-/

namespace OMA.S_oeis_a358354

/-- The squarefree kernel (radical) of n. -/
def rad (n : ℕ) : ℕ := n.primeFactors.prod id

/-- Append the next term to the list of terms so far. -/
noncomputable def step (l : List ℕ) : List ℕ :=
  l ++ [sInf {m : ℕ | m ∉ l ∧
    rad m = rad (rad (l.getD (l.length - 3) 0) + rad (l.getD (l.length - 1) 0))}]

/-- The list of the first k+3 terms. -/
noncomputable def build : ℕ → List ℕ
  | 0 => [1, 2, 3]
  | k + 1 => step (build k)

/-- A358354, offset 1. -/
noncomputable def a (n : ℕ) : ℕ := (build n).getD (n - 1) 0

theorem main : ∀ n : ℕ, 60 < n → Squarefree (a n) := by
  sorry

end OMA.S_oeis_a358354
