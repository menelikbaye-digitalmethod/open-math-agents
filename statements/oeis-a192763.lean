import Mathlib

/-!
# A192763: the diagonal of Granvik's array is n*mu(n) and its first row is Mertens + 2

Source: https://oeis.org/A192763
Credit: @ivillar

Status: open conjecture (Mats Granvik, Jul 2011), as listed in the entry.

A192763 (offset 1): symmetric square array T(n,k), n, k >= 1, read by antidiagonals; data
1, 2, 2, 1, -2, 1, 1, 2, 2, 1, 0, -2, -3, -2, 0, ...

Definition (formula section and first Mathematica program, Mats Granvik and Olivier Gerard):
  T(1,1) = 1, T(1,2) = T(2,1) = 2,
  T(1,k) = (-T(1,k-1) - Sum_{i=2..k-1} T(i,k)) / (k+1) + T(1,k-1)   for k >= 3,
  T(n,1) = (-T(n-1,1) - Sum_{i=2..n-1} T(n,i)) / (n+1) + T(n-1,1)   for n >= 3,
  T(n,k) = -Sum_{i=1..k-1} T(n-i,k)                               for n >= k >= 2,
  T(n,k) = -Sum_{i=1..n-1} T(k-i,n)                               for 2 <= n < k.
The formula allows T(1,1) = 1 or 3; the program uses 1, which is the value taken here.

Conjecture (Mats Granvik, in the comments of the entry): the main diagonal is the Moebius function
times the natural numbers, T(n,n) = n*mu(n) = A055615(n), and for k > 1 the first row is the
Mertens function plus 2, T(1,k) = A002321(k) + 2.

Formalization: `T` is the definition above, with exact rational divisions, so T takes values in ℚ
(indices outside n, k >= 1 give 0). It is the same definition as in the statement of A002321 on
main, which states the first-row part. The recursion terminates: every entry depends only on
entries with a smaller max(n,k), or, at the same max(n,k), on entries of lower rank, where rank 2
is the diagonal, rank 1 is the first row and column, and rank 0 is the rest. `mertens` is
A002321, M(k) = Sum_{j=1..k} mu(j). `main` is the conjunction of both claims: T(n,n) = n*mu(n)
for every n >= 1, and T(1,k) = M(k) + 2 for every k >= 2.
-/

namespace OMA.S_oeis_a192763

/-- Mertens's function A002321: M(n) = Sum_{k=1..n} mu(k). -/
def mertens (n : ℕ) : ℤ := ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.moebius k

/-- The array A192763, following its formula and first Mathematica program. -/
def T (n k : ℕ) : ℚ :=
  if n = 0 ∨ k = 0 then 0
  else if n = 1 ∧ k = 1 then 1
  else if (n = 1 ∧ k = 2) ∨ (n = 2 ∧ k = 1) then 2
  else if n = 1 then
    (-T 1 (k - 1) - ∑ i ∈ (Finset.Ico 2 k).attach, T i k) / (k + 1) + T 1 (k - 1)
  else if k = 1 then
    (-T (n - 1) 1 - ∑ i ∈ (Finset.Ico 2 n).attach, T n i) / (n + 1) + T (n - 1) 1
  else if k ≤ n then
    -∑ i ∈ (Finset.Ico 1 k).attach, T (n - i) k
  else
    -∑ i ∈ (Finset.Ico 1 n).attach, T (k - i) n
termination_by 3 * max n k + (if n = k then 2 else if n = 1 ∨ k = 1 then 1 else 0)
decreasing_by
  all_goals
    first
    | (have hi := Finset.mem_Ico.mp (Subtype.property ‹_›); split_ifs <;> omega)
    | (split_ifs <;> omega)

/-- Granvik's conjectures: the diagonal is n*mu(n) (A055615) and, for k > 1, the first row is
M(k) + 2 (A002321 + 2). -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → T n n = (n : ℚ) * (ArithmeticFunction.moebius n : ℚ)) ∧
    (∀ k : ℕ, 2 ≤ k → T 1 k = (mertens k : ℚ) + 2) := by
  sorry

end OMA.S_oeis_a192763
