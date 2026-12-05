import Mathlib

/-!
# A163511

Source: https://oeis.org/A163511
Credit: @trnorga

The entry sets `a(0) = 1`. For `n >= 1` its PARI program reads the binary digits of `n` from the
least significant one, keeping a current prime `p` (starting at 2) and a running product `t`
(starting at 1): on a 0 digit it multiplies `t` by `p`, on a 1 digit it moves `p` to the next
prime, and at the end it returns `t * p` (the leading 1 of the binary expansion contributing the
last factor `p`). The definition below is that walk. It gives

  1, 2, 4, 3, 8, 9, 6, 5, 16, 27, 18, 25, 12, 15, 10, 7, 32, 81, 54, 125, ...

which are the listed terms of the entry (a permutation of the positive integers), and
`a(2^k) = 2^(k+1)`.

Conjecture (Antti Karttunen, Sep 2023; still labelled a conjecture in the entry, verified there
only for squares, cubes, seventh and eleventh powers): `a(n^k)` is never of the form `x^k`, for
any integers `n > 0`, `k > 1`, `x >= 1`.
-/

namespace OMA.S_oeis_a163511

/-- The least prime greater than `p` (by Bertrand's postulate it is below `2 * p + 1`). -/
def nextP (p : ℕ) : ℕ :=
  ((List.range (2 * p + 2)).find? (fun q => decide (p < q ∧ Nat.Prime q))).getD 0

/-- One step of the binary walk: on a 0 digit the running product is multiplied by the current
prime, on a 1 digit the current prime advances to the next prime. -/
def step (s : ℕ × ℕ) (bit : ℕ) : ℕ × ℕ :=
  if bit = 0 then (s.1, s.2 * s.1) else (nextP s.1, s.2)

/-- A163511: walk the binary digits of `n` from the least significant one, ignoring the leading
1, and multiply the final product by the current prime. -/
def a (n : ℕ) : ℕ :=
  if n = 0 then 1
  else
    let s := ((Nat.digits 2 n).dropLast).foldl step (2, 1)
    s.2 * s.1

theorem main : ∀ n k x : ℕ, 0 < n → 1 < k → 0 < x → a (n ^ k) ≠ x ^ k := by
  sorry

end OMA.S_oeis_a163511
