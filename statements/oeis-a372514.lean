import Mathlib

/-!
# OEIS A372514: positions of the squarefree numbers in A280864

Source: https://oeis.org/A372514
Credit: Sudharsan Rajendiran

A372514(n) is the index `k` such that `A280864(k) = A019565(n)`, or 0 if `A019565(n)` does not
appear in A280864. Here A019565 enumerates the squarefree numbers, and A280864 (offset 1) is the
lexicographically earliest infinite sequence of distinct positive terms such that, for any prime
`p`, any run of consecutive multiples of `p` has length exactly 2. The entry conjectures that there
are no zeros in this sequence, i.e. that every squarefree number appears in A280864 (equivalent,
per the entry, to A280864 being a permutation). We state that every squarefree number appears.

Conventions: A280864 is computed by the greedy rule of its Mathematica program: with `r` and `s`
the radicals of the last two terms, `w = gcd(r, s)` (forbidden primes) and `m = r / w` (required
primes), the next term is the least unused positive multiple of `m` coprime to `w`; starting from
`a(1) = 1, a(2) = 2`. `terms k = [a (k+2), ..., a 1]` (newest first) and `t n` reads off `a(n)`.
`rad n = ∏ p ∈ n.primeFactors, p`. A019565 ranges exactly over the squarefree positive integers.
-/

namespace OMA.S_oeis_a372514

/-- The radical of `n`. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- The next term of A280864 after the earlier terms `l` (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  let w := Nat.gcd (rad (l.getD 0 1)) (rad (l.getD 1 1))
  let m := rad (l.getD 0 1) / w
  sInf {k | 0 < k ∧ m ∣ k ∧ k ∉ l ∧ Nat.Coprime w k}

/-- `terms k = [a (k+2), ..., a 1]` for A280864, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A280864(n) for `n ≥ 1`. -/
noncomputable def t (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

theorem main : ∀ m : ℕ, 1 ≤ m → Squarefree m → ∃ k : ℕ, 1 ≤ k ∧ t k = m := by
  sorry

end OMA.S_oeis_a372514
