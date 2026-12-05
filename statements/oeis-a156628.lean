import Mathlib

/-!
# A156628: Kurkov's conjectured relation between the Hanna array A156628 and the array A396981

Source: https://oeis.org/A156628
Credit: @kristianstoyl

A156628 (Paul D. Hanna, Feb 17 2009): "Square array, read by antidiagonals, where row n+1 is generated from
row n by first removing terms in row n at positions 0 and {(m+1)*(m+2)/2-2, m>0} and then taking partial sums,
starting with all 1's in row 0."

Conjecture (Mikhail Kurkov, Jun 12 2026, in the FORMULA section of the entry):
`A(n,k) = A396981(n,k+2) - Sum_{j=0..n-1} (n-j)! * A(j,k)`.

Here A396981 (https://oeis.org/A396981) is the array
`B(n, k) = B(n, k-A002024(k)) + (n+A002024(k)-1) * B(n-1, k)` with `B(n, 0) = 0^n`, `B(0, k) = 1`,
where A002024 is `n` appearing `n` times: `1, 2, 2, 3, 3, 3, 4, ...`.

Conventions:
- Rows and columns are indexed from 0, as in the entry (offset 0; `A(n,k)` is row `n`, column `k`, and the
  entry's EXAMPLE section and its PARI and Python programs use the same indexing).
- `Kept p` says that position `p` of a row survives the removal step: `p` is not `0` and not of the form
  `(m+1)*(m+2)/2 - 2` with `m > 0` (the removed positions are `0, 1, 4, 8, 13, ...`). For `m > 0` the natural
  subtraction `(m+1)*(m+2)/2 - 2` is exact.
- `Nat.nth Kept i` is the `i`-th kept position, counted from `i = 0` (`2, 3, 5, 6, 7, 9, ...`); the row left
  after the removal is `i ↦ A n (Nat.nth Kept i)`, and row `n + 1` is its sequence of partial sums:
  `A (n + 1) k = ∑ i ∈ range (k + 1), A n (Nat.nth Kept i)`. Row 0 is all ones.
- `f k` is `A002024(k)` for `k ≥ 1`: the least `s` with `k ≤ s * (s + 1) / 2` (and `f 0 = 0`, never used by
  the recursion). `B` is A396981 by well-founded recursion: `B 0 k = 1`; `B (n + 1) 0 = 0`; and for `k ≥ 1`,
  `B (n + 1) k = B (n + 1) (k - f k) + (n + f k) * B n k`, since `(n + 1) + f k - 1 = n + f k`.
  These two definitions are the ones of the merged statement `oeis-a396981` (there the array is called `A`).
- The conjecture is stated for all `n, k ≥ 0`, as the entry gives no range, and over the integers, so that the
  subtraction is the true one. In `(n - j)!` the natural subtraction is exact since `j < n`. At `n = 0` the
  sum is empty and the claim reads `A(0,k) = A396981(0,k+2) = 1`.

Data check: `Nat.nth` does not evaluate, so the definition was checked with a list twin that literally deletes
the entries at positions `0, 1, 4, 8, 13, ...` from a 400-term row prefix and takes running sums: rows 0..9
reproduce all 55 DATA terms of A156628 (antidiagonals 0..9) and the rows printed in the EXAMPLE section, and
`B` reproduces the first 10 antidiagonals of A396981. The conjectured identity was also checked numerically
with these twins for `n ≤ 7`, `k ≤ 11`.
-/

namespace OMA.S_oeis_a156628

/-- Position `p` of a row is kept by the removal step: it is not `0` and not `(m+1)*(m+2)/2 - 2` for `m > 0`. -/
def Kept (p : ℕ) : Prop := p ≠ 0 ∧ ∀ m : ℕ, 0 < m → p ≠ (m + 1) * (m + 2) / 2 - 2

/-- The array A156628: row 0 is all ones; row `n + 1` is the sequence of partial sums of row `n` with the
terms at the non-kept positions removed. -/
noncomputable def A : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, k => ∑ i ∈ Finset.range (k + 1), A n (Nat.nth Kept i)

/-- `f k = A002024(k)` for `k ≥ 1`: the least `s` with `k ≤ s * (s + 1) / 2` (and `f 0 = 0`).
Such an `s` exists: `s = 2 * k` works. -/
def f (k : ℕ) : ℕ :=
  Nat.find (⟨2 * k, by
    have h : 2 * k * (2 * k + 1) = 2 * (k * (2 * k + 1)) := by ring
    rw [h, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
    nlinarith [Nat.zero_le (k * k)]⟩ : ∃ s : ℕ, k ≤ s * (s + 1) / 2)

/-- The array A396981: `B 0 k = 1`, `B (n + 1) 0 = 0`, and for `k ≥ 1`,
`B (n + 1) k = B (n + 1) (k - f k) + (n + f k) * B n k`. -/
def B : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 0
  | n + 1, k + 1 => B (n + 1) (k + 1 - f (k + 1)) + (n + f (k + 1)) * B n (k + 1)
termination_by n k => (n, k)
decreasing_by
  all_goals first
    | (apply Prod.Lex.right
       apply Nat.sub_lt (Nat.succ_pos _)
       unfold f
       exact (Nat.find_pos _).2 (by simp))
    | (apply Prod.Lex.left; omega)

theorem main :
    ∀ n k : ℕ, (A n k : ℤ) =
      (B n (k + 2) : ℤ) - ∑ j ∈ Finset.range n, ((n - j).factorial : ℤ) * (A j k : ℤ) := by
  sorry

end OMA.S_oeis_a156628
