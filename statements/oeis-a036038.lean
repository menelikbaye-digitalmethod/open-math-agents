import Mathlib

/-!
# A036038: multinomial coefficients for the partitions of n in Abramowitz-Stegun order

Source: https://oeis.org/A036038
-- Credit: @max-otc

Claim: T(n,k), 1 <= k <= A000041(n), is the multinomial coefficient n! / (l_1! * l_2! * ... * l_m!)
where l = (l_1 >= ... >= l_m) is the k-th partition of n in Abramowitz-Stegun order
(fewest parts first; among partitions with the same number of parts, lexicographically
decreasing). Equivalently, T(n,k) is the coefficient of x_1^l_1 * ... * x_m^l_m in
(x_1 + ... + x_m)^n. Rows start 1; 1,1; 1,2,6; 1,3,6,... as in the source triangle.
-/

namespace OMA.S_oeis_a036038

/-- Partitions of `n` into parts `≤ m` (as non-increasing lists), lexicographically decreasing;
`f` is fuel (`f = n` suffices). -/
def partsAux : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, n, _ => if n = 0 then [[]] else []
  | f + 1, n, m =>
    if n = 0 then [[]] else
      (List.range' 1 (min n m)).reverse.flatMap fun j =>
        (partsAux f (n - j) j).map (j :: ·)

/-- Partitions of `n` in Abramowitz-Stegun order: by number of parts (stable sort),
then lexicographically decreasing. -/
def asParts (n : ℕ) : List (List ℕ) :=
  (partsAux n n n).mergeSort (fun a b => decide (a.length ≤ b.length))

/-- Row `n` of the triangle: multinomial coefficients `n! / ∏ l_i!`. -/
def asRow (n : ℕ) : List ℕ :=
  (asParts n).map fun l => n.factorial / (l.map Nat.factorial).prod

/-- `T n k`, with `k` starting at 1. -/
def T (n k : ℕ) : ℕ := (asRow n).getD (k - 1) 0

theorem main :
    ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 1 ≤ k → ∀ l : List ℕ, (asParts n)[k - 1]? = some l →
      T n k =
        MvPolynomial.coeff
          (Finsupp.equivFunOnFinite.symm (fun i : Fin l.length => l[i]))
          ((∑ i : Fin l.length, MvPolynomial.X i) ^ n : MvPolynomial (Fin l.length) ℕ) := by
  sorry

end OMA.S_oeis_a036038
