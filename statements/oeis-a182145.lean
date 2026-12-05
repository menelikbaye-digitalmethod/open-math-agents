import Mathlib

/-!
# A182145: the XOR of two consecutive prime gaps

Source: https://oeis.org/A182145
Credit: @trnorga

`a n` is the bitwise exclusive-or of the two consecutive prime gaps ending at the `(n+1)`-st
prime, i.e. `(p (n+2) - p (n+1)) XOR (p (n+1) - p n)`, the entry's `a(n)` for `n >= 1`.

The entry conjectures that among the values below 60 the most frequent value of
`a 1, a 2, ..., a 2126795280` is 30 (frequencies computed for `n < 2126795281`, i.e. for primes
below 50176000000).
-/

namespace OMA.S_oeis_a182145

/-- The `n`-th prime, counting from `prime 0 = 2`. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime n

/-- The `n`-th prime gap `p (n+1) - p n`. -/
noncomputable def gap (n : ℕ) : ℕ := prime (n + 1) - prime n

/-- OEIS A182145: the XOR of the consecutive prime gaps `gap (n-1)` and `gap n`, which is the
entry's `a(n)` for `n >= 1`. -/
noncomputable def a (n : ℕ) : ℕ := gap n ^^^ gap (n - 1)

/-- How often the value `v` occurs among `a n` with `1 <= n < N`. -/
noncomputable def freq (N v : ℕ) : ℕ := ((Finset.range N).filter (fun n => 1 ≤ n ∧ a n = v)).card

/-- The conjecture of A182145: among the values below 60 taken by `a n` for `n < 2126795281`, the
value 30 is the most frequent one, occurring strictly more often than every other value below 60.
-/
theorem main :
    ∀ v : ℕ, v < 60 → v ≠ 30 → freq 2126795281 v < freq 2126795281 30 := by
  sorry

end OMA.S_oeis_a182145
