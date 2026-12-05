import Mathlib

/-!
# A376395: a(n) = P(n+1, n+1) for a Pascal-like recurrence P with a periodic shift f

Source: https://oeis.org/A376395
Author of the entry: Mikhail Kurkov, Sep 22 2024.

Definition (from the entry): a(n) = P(n+1, n+1) where P(n, m) = P(n, m-1) + P(n-1, m + f(m-n))
for n < m with P(n, m) = P(n-1, m) for 0 <= m <= n and P(0, m) = 1 for m >= 0 and where
f(n) = [(n mod 6) > 0].

Conjecture (from the entry): "Conjecture: cases f(n) = n mod 2 and f(n) = [(n mod 3) > 0]
both gives A006318."

Formalization notes.
* `P f n m` is the array P of the entry for an arbitrary shift function `f`, built row by row:
  `P f 0` is the constant row 1, and row n+1 is computed from row n by `nextRow`, which
  implements P(n+1, m) = P(n, m) for m <= n+1 and
  P(n+1, m) = P(n+1, m-1) + P(n, m + f(m-(n+1))) for m > n+1.
  (The PARI program of the entry fills the same array.) The entry's own sequence is
  `a (fun d => if 0 < d % 6 then 1 else 0)`.
* `a f n = P f (n+1) (n+1)`, offset 0 as in the entry.
* A006318 (large Schroeder numbers) is taken in the form of D. Callan's comment there:
  a(n) is the number of subdiagonal paths from (0,0) to (n,n) with steps East (1,0),
  North (0,1) and Northeast (1,1). `royalRow i j` is the number of such paths from (0,0) to
  (i,j) staying in the region j <= i, computed by the standard recurrence (last step E, N
  or NE), with value 0 above the diagonal; `schroeder n = royalRow n n`.
* The two cases f(n) = n mod 2 and f(n) = [(n mod 3) > 0] are the two conjuncts, each for
  every n >= 0.
-/

namespace OMA.S_oeis_a376395

/-- Row n+1 of P from row n (`prev`): P(n+1, m) = P(n, m) for m <= n+1, and
P(n+1, m+1) = P(n+1, m) + P(n, m+1+f(m-n)) for m+1 > n+1. -/
def nextRow (f : ℕ → ℕ) (n : ℕ) (prev : ℕ → ℕ) : ℕ → ℕ
  | 0 => prev 0
  | m + 1 =>
    if m + 1 ≤ n + 1 then prev (m + 1)
    else nextRow f n prev m + prev (m + 1 + f (m - n))

/-- The array P(n, m) of the entry for the shift function f. -/
def P (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => fun _ => 1
  | n + 1 => nextRow f n (P f n)

/-- a(n) = P(n+1, n+1). -/
def a (f : ℕ → ℕ) (n : ℕ) : ℕ := P f (n + 1) (n + 1)

/-- Row i+1 of the royal-path counts from row i (`prev`): the number of paths ending at
(i+1, j+1) is the sum over the last step E, N, NE; it is 0 above the diagonal. -/
def royalNext (i : ℕ) (prev : ℕ → ℕ) : ℕ → ℕ
  | 0 => prev 0
  | j + 1 => if j + 1 ≤ i + 1 then prev (j + 1) + royalNext i prev j + prev j else 0

/-- `royalRow i j`: number of paths from (0,0) to (i,j) with steps (1,0), (0,1), (1,1)
never going above the diagonal (0 when j > i). -/
def royalRow : ℕ → ℕ → ℕ
  | 0 => fun j => if j = 0 then 1 else 0
  | i + 1 => royalNext i (royalRow i)

/-- A006318: large Schroeder numbers, the number of subdiagonal royal paths to (n,n). -/
def schroeder (n : ℕ) : ℕ := royalRow n n

theorem main :
    (∀ n : ℕ, a (fun d => d % 2) n = schroeder n) ∧
    (∀ n : ℕ, a (fun d => if 0 < d % 3 then 1 else 0) n = schroeder n) := by
  sorry

end OMA.S_oeis_a376395
