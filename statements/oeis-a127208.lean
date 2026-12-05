import Mathlib

/-!
# OEIS A127208: union of all n-step Lucas sequences

Source: https://oeis.org/A127208
Credit: Sudharsan Rajendiran

For `n ≥ 2` the n-step Lucas sequence is given by `s(1-n) = ... = s(-1) = -1`, `s(0) = n` and
`s(k) = s(k-1) + ... + s(k-n)` for `k > 0`; it begins with the Mersenne numbers
`s(k) = 2^k - 1` for `1 ≤ k ≤ n`. A127208 is the union of the terms `s(k)`, `k ≥ 1`, of all these
sequences. Noe and Post (J. Integer Sequences 8 (2005), Article 05.4.4) conjectured that the only
positive terms common to two distinct n-step Lucas sequences are the Mersenne numbers that begin
the sequences, and 7 and 11 (in the 2- and 3-step sequences) and 5071 (in the 3- and 4-step
sequences).

We state: if `2 ≤ n < m` and `x` is a term `s(k)`, `k ≥ 1`, of both the n-step and the m-step
Lucas sequence, then `x = 2^i - 1` for some `1 ≤ i ≤ m` (a Mersenne number beginning one of the two
sequences; note the initial block of the n-step sequence is contained in that of the m-step one),
or `(n, m) = (2, 3)` and `x ∈ {7, 11}`, or `(n, m) = (3, 4)` and `x = 5071`. (The value 7 is common to
the 2-step and every m-step sequence with `m ≥ 3`, where it begins the m-step sequence; this is why
the Mersenne alternative is taken over the beginning of either sequence.) All terms with `k ≥ 1` are
positive.

Conventions: `window n k` is the list `[s(k-n+1), ..., s(k)]` of the last `n` values, starting from
`window n 0 = [-1, ..., -1, n]`; each step drops the oldest value and appends the sum. `lucas n k` is
`s(k)`, the last entry of `window n k`.
-/

namespace OMA.S_oeis_a127208

/-- The window `[s(k-n+1), ..., s(k)]` of the n-step Lucas sequence. -/
def window (n : ℕ) : ℕ → List ℤ
  | 0 => List.replicate (n - 1) (-1) ++ [(n : ℤ)]
  | k + 1 => (window n k).tail ++ [(window n k).sum]

/-- `s(k)` of the n-step Lucas sequence. -/
def lucas (n k : ℕ) : ℤ := (window n k).getLastD 0

theorem main : ∀ n m k j : ℕ, 2 ≤ n → n < m → 1 ≤ k → 1 ≤ j → lucas n k = lucas m j →
    (∃ i : ℕ, 1 ≤ i ∧ i ≤ m ∧ lucas n k = 2 ^ i - 1) ∨
    (n = 2 ∧ m = 3 ∧ (lucas n k = 7 ∨ lucas n k = 11)) ∨
    (n = 3 ∧ m = 4 ∧ lucas n k = 5071) := by
  sorry

end OMA.S_oeis_a127208
