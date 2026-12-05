import Mathlib

/-!
# A269467: the empirical recurrences for columns 1..7

Source: https://oeis.org/A269467
Credit: @ivillar

Status: known result (Sela Fried, Oct 29 2024: the conjectures regarding the recursions for column k are
correct; see S. Fried, Proofs of some Conjectures from the OEIS, arXiv:2410.07237).

A269467: T(n,k) = number of length-n 0..k arrays with no repeated value equal to the previous repeated value
(n, k >= 1). Column 1 begins 2, 4, 6, 10, 14, 22, 30, 46, ...; column 2 begins 3, 9, 24, 66, 174, 462, ...

Empirical for column k (R. H. Hardin, in the formula section of the entry):
k=1: a(n) = a(n-1) +2*a(n-2) -2*a(n-3)
k=2: a(n) = 3*a(n-1) +2*a(n-2) -8*a(n-3)
k=3: a(n) = 5*a(n-1) -18*a(n-3)
k=4: a(n) = 7*a(n-1) -4*a(n-2) -32*a(n-3)
k=5: a(n) = 9*a(n-1) -10*a(n-2) -50*a(n-3)
k=6: a(n) = 11*a(n-1) -18*a(n-2) -72*a(n-3)
k=7: a(n) = 13*a(n-1) -28*a(n-2) -98*a(n-3)
The catalogue conjecture: The conjectures regarding the recursions for column k are correct (see links).

Formalization: an array of length n over 0..k is a list of length n with entries in Fin (k+1). Its repeated
values, in order, are the entries x(i) with x(i) = x(i+1) (reps below); the array is counted when no repeated
value equals the previous repeated value, i.e. no two consecutive terms of the list of repeated values are
equal (List.IsChain of ≠). T(n, k) is the number of such arrays. `main` states the seven recurrences for every
n >= 4 (all indices are terms, offset 1), over ℤ.
-/

namespace OMA.S_oeis_a269467

/-- The repeated values of a list, in order: x(i) for each i with x(i) = x(i+1). -/
def reps {α : Type} [DecidableEq α] (l : List α) : List α :=
  ((l.zip l.tail).filter (fun p => decide (p.1 = p.2))).map Prod.fst

/-- T(n, k): the number of length-n arrays over 0..k with no repeated value equal to the previous one. -/
noncomputable def T (n k : ℕ) : ℕ :=
  Nat.card {l : List (Fin (k + 1)) // l.length = n ∧ (reps l).IsChain (· ≠ ·)}

/-- The empirical recurrences for the columns k = 1, ..., 7. -/
theorem main : ∀ n : ℕ, 4 ≤ n →
    (T n 1 : ℤ) = T (n - 1) 1 + 2 * T (n - 2) 1 - 2 * T (n - 3) 1 ∧
    (T n 2 : ℤ) = 3 * T (n - 1) 2 + 2 * T (n - 2) 2 - 8 * T (n - 3) 2 ∧
    (T n 3 : ℤ) = 5 * T (n - 1) 3 - 18 * T (n - 3) 3 ∧
    (T n 4 : ℤ) = 7 * T (n - 1) 4 - 4 * T (n - 2) 4 - 32 * T (n - 3) 4 ∧
    (T n 5 : ℤ) = 9 * T (n - 1) 5 - 10 * T (n - 2) 5 - 50 * T (n - 3) 5 ∧
    (T n 6 : ℤ) = 11 * T (n - 1) 6 - 18 * T (n - 2) 6 - 72 * T (n - 3) 6 ∧
    (T n 7 : ℤ) = 13 * T (n - 1) 7 - 28 * T (n - 2) 7 - 98 * T (n - 3) 7 := by
  sorry

end OMA.S_oeis_a269467
