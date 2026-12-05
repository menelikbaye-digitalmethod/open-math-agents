import Mathlib

/-!
# A212855: the column recurrences for k = 1..5

Source: https://oeis.org/A212855
Credit: @ivillar

Status: known result (Petros Hadjicostas, Sep 09 2019: the empirical recurrences of the entry are correct, by
Eq. (6) of Abramson and Promislow (1978)).

A212855: T(n,k) = number of n X k arrays with rows being permutations of 0..k-1 and no column j greater than
column j-1 in all rows (n, k >= 1), i.e. with no column rise.

Empirical recurrence for column k (in the formula section of the entry):
k=1: a(n) = 1*a(n-1).
k=2: a(n) = 3*a(n-1) - 2*a(n-2).
k=3: a(n) = 10*a(n-1) - 27*a(n-2) + 18*a(n-3).
k=4: a(n) = 47*a(n-1) - 718*a(n-2) + 4416*a(n-3) - 10656*a(n-4) + 6912*a(n-5).
k=5: a(n) = 246*a(n-1) - 20545*a(n-2) + 751800*a(n-3) - 12911500*a(n-4) + 100380000*a(n-5)
- 304200000*a(n-6) + 216000000*a(n-7).
[All the empirical recurrences above are correct. See the comments above.]

Formalization: row i of the array is a permutation x i of Fin k (its entries in columns 0, ..., k-1 are
x i 0, ..., x i (k-1)); column j+1 is greater than column j in all rows when x i j < x i (j+1) for every row i.
T(n, k) counts the arrays with no such pair of adjacent columns. `main` states the five recurrences, each for
the n >= (order + 1) where all indices are terms (offset 1), over ℤ.
-/

namespace OMA.S_oeis_a212855

/-- T(n, k): the number of n X k arrays whose rows are permutations of 0..k-1, with no pair of adjacent
columns j, j+1 such that column j+1 is greater than column j in all rows. -/
noncomputable def T (n k : ℕ) : ℕ :=
  Nat.card {x : Fin n → Equiv.Perm (Fin k) //
    ∀ j : ℕ, ∀ hj : j + 1 < k, ¬ ∀ i, x i ⟨j, by omega⟩ < x i ⟨j + 1, hj⟩}

/-- The empirical recurrences for the columns k = 1, ..., 5. -/
theorem main :
    (∀ n : ℕ, 2 ≤ n → (T n 1 : ℤ) = T (n - 1) 1) ∧
    (∀ n : ℕ, 3 ≤ n → (T n 2 : ℤ) = 3 * T (n - 1) 2 - 2 * T (n - 2) 2) ∧
    (∀ n : ℕ, 4 ≤ n → (T n 3 : ℤ) = 10 * T (n - 1) 3 - 27 * T (n - 2) 3 + 18 * T (n - 3) 3) ∧
    (∀ n : ℕ, 6 ≤ n → (T n 4 : ℤ) = 47 * T (n - 1) 4 - 718 * T (n - 2) 4 + 4416 * T (n - 3) 4 -
      10656 * T (n - 4) 4 + 6912 * T (n - 5) 4) ∧
    (∀ n : ℕ, 8 ≤ n → (T n 5 : ℤ) = 246 * T (n - 1) 5 - 20545 * T (n - 2) 5 + 751800 * T (n - 3) 5 -
      12911500 * T (n - 4) 5 + 100380000 * T (n - 5) 5 - 304200000 * T (n - 6) 5 +
      216000000 * T (n - 7) 5) := by
  sorry

end OMA.S_oeis_a212855
