import Mathlib

/-!
# A127054: partial sums of rows skipping the triangular columns

Source: https://oeis.org/A127054
Second array: https://oeis.org/A396981
Row function: https://oeis.org/A002024

Conjecture (Mikhail Kurkov, Jun 12 2026), as stated in the entry:
"Conjecture: A(n,k) = A(n-1,k) + A396981(n,k) with A(0,k) = 1."

Formalization notes.
* A127054 (%N): "start with all 1's in row zero; from then on, row n+1 equals the partial sums
  of row n excluding terms in columns k = m*(m+1)/2 (m>=1)". So `A (n+1) k` is the sum of the
  first `k+1` entries of row `n` that lie in a column not of the form `m(m+1)/2` with `m ≥ 1`.
  `Nat.nth p i` is the `i`-th such column (`i = 0, 1, ...`), giving the columns 0, 2, 4, 5, 7, ...
  This matches the PARI program of the entry, which sums the first `k+1` non-excluded terms.
  Rows and columns start at 0.
* A396981 (%N): "A(n, k) = A(n, k-A002024(k)) + (n+A002024(k)-1) * A(n-1, k) with
  A(n, 0) = 0^n, A(0, k) = 1". This is `B` below.
* A002024 ("n appears n times") is `f k = floor((sqrt(8k-7)+1)/2)` for `k ≥ 1`, the formula
  used in the PARI program of A396981. Only `k ≥ 1` is used.
* The conjecture is stated for `n ≥ 1`, the rows where `A(n-1,k)` is defined.
-/

namespace OMA.S_oeis_a127054

/-- A002024 for `k ≥ 1`. -/
def f (k : ℕ) : ℕ := (Nat.sqrt (8 * k - 7) + 1) / 2

/-- A396981 as an array `B n k`. -/
def B : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 0
  | n + 1, k + 1 => B (n + 1) (k + 1 - f (k + 1)) + (n + 1 + f (k + 1) - 1) * B n (k + 1)
termination_by n k => (n, k)
decreasing_by
  · apply Prod.Lex.right
    have : 1 ≤ f (k + 1) := by
      unfold f
      have : 1 ≤ Nat.sqrt (8 * (k + 1) - 7) := Nat.le_sqrt.mpr (by omega)
      omega
    omega
  · exact Prod.Lex.left _ _ (by omega)

/-- The columns whose terms are kept: those not of the form `m(m+1)/2` with `m ≥ 1`. -/
def p (j : ℕ) : Prop := ∀ m, 1 ≤ m → j ≠ m * (m + 1) / 2

/-- A127054 as an array `A n k`. -/
noncomputable def A : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, k => ∑ i ∈ Finset.range (k + 1), A n (Nat.nth p i)

theorem main : ∀ n k : ℕ, 1 ≤ n → A n k = A (n - 1) k + B n k := by
  sorry

end OMA.S_oeis_a127054
