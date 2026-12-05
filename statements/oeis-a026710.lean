import Mathlib

/-!
# A026710: Mathar's recurrence for the row sums of the triangle A026703

Source: https://oeis.org/A026710 and https://oeis.org/A026703 (OEIS Foundation, CC BY-SA 4.0).
Credit: @mbilenko03

A026703 is the triangle `T(n,k)` (rows `n ≥ 0`, `0 ≤ k ≤ n` in the indexing used here) whose
entry `T(n,k)` is the number of paths from `(0,0)` to `(n-k,k)` in the directed graph with
vertices `(i,j)`, `i, j ≥ 0`, edges `(i,j) → (i+1,j)` and `(i,j) → (i,j+1)`, and also the
diagonal edge `(i,j) → (i+1,j+1)` when `|i-j| ≤ 1` (this is the path description given in the
A026703 entry). Rows: `1; 1, 1; 1, 3, 1; 1, 5, 5, 1; 1, 6, 13, 6, 1; ...`.
Here `P i j` is the number of such paths from `(0,0)` to `(i,j)`, so `T(n,k) = P (n-k) k`.

A026710 is `T(n,1) + ... + T(n,n)` in OEIS's 1-based row/column indexing, i.e. the full row
sum of row `n-1` in the 0-based indexing above:
`a(n) = Σ_{k=0}^{n-1} P (n-1-k) k`, offset `1`, data `1, 2, 5, 12, 27, 64, 141, 330, 721, ...`.

Conjecture (R. J. Mathar, Jun 11 2025): a is D-finite with recurrence
`2(-n+2) a(n) + 2(-n+6) a(n-1) + (21n-62) a(n-2) + (19n-118) a(n-3) + (-69n+296) a(n-4)
 + 2(-25n+161) a(n-5) + 3(25n-158) a(n-6) + (25n-162) a(n-7) + (-29n+212) a(n-8)
 + 2(-2n+13) a(n-9) + 4(n-8) a(n-10) = 0`,
stated here for `n ≥ 11` (so that every index is in the range `≥ 1` of the sequence).
-/

namespace OMA.S_oeis_a026710

/-- Number of paths from `(0,0)` to `(i,j)` using steps `(1,0)`, `(0,1)`, and `(1,1)` from
vertices `(i',j')` with `|i'-j'| ≤ 1`. -/
def P : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | i + 1, j + 1 => P i (j + 1) + P (i + 1) j + (if i ≤ j + 1 ∧ j ≤ i + 1 then P i j else 0)

/-- A026710 (offset 1): sum of row `n-1` of A026703. -/
def a (n : ℕ) : ℕ := ∑ k ∈ Finset.range n, P (n - 1 - k) k

/-- Mathar's conjectured holonomic recurrence. -/
theorem main : ∀ n : ℕ, 11 ≤ n →
    2 * (-(n : ℤ) + 2) * (a n : ℤ) + 2 * (-(n : ℤ) + 6) * (a (n - 1) : ℤ)
      + (21 * (n : ℤ) - 62) * (a (n - 2) : ℤ) + (19 * (n : ℤ) - 118) * (a (n - 3) : ℤ)
      + (-69 * (n : ℤ) + 296) * (a (n - 4) : ℤ) + 2 * (-25 * (n : ℤ) + 161) * (a (n - 5) : ℤ)
      + 3 * (25 * (n : ℤ) - 158) * (a (n - 6) : ℤ) + (25 * (n : ℤ) - 162) * (a (n - 7) : ℤ)
      + (-29 * (n : ℤ) + 212) * (a (n - 8) : ℤ) + 2 * (-2 * (n : ℤ) + 13) * (a (n - 9) : ℤ)
      + 4 * ((n : ℤ) - 8) * (a (n - 10) : ℤ) = 0 := by
  sorry

end OMA.S_oeis_a026710
