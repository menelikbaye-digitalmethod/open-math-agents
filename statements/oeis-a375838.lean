import Mathlib

/-!
# A375838: Kurkov's array for rooted chains in the permutation poset

Source: https://oeis.org/A375838 (OEIS Foundation, CC BY-SA 4.0).
Credit: @mbilenko03

A375838 counts rooted chains starting with the identity permutation `(1)(2)...(n)` in the
permutation poset of `[n]`; data `1, 1, 2, 9, 83, 1270, 28799, 906899, ...`. We use the entry's
recurrence `a(0) = 1`, `a(n) = 1 + Sum_{k=1..n-1} |Stirling1(n,k)| * a(k)` (Rajesh Kumar
Mohapatra, Jul 01 2025) as the definition, with Mathlib's unsigned `Nat.stirlingFirst`.

Conjecture (Mikhail Kurkov, Jun 21 2025): `a(n) = R(n,0)`, where
`R(n,k) = (k+1) * (Sum_{i=0..n-1} R(n-1,i) + Sum_{j=0..k-1} R(n-1,j))` for `0 ≤ k < n` and
`R(n,n) = 1`.

Conventions: `R(n,k)` is only used for `k ≤ n`; entries with `k > n` are set to `1` and never
enter the recurrence.
-/

namespace OMA.S_oeis_a375838

/-- A375838 by Mohapatra's recurrence. -/
def a : ℕ → ℕ
  | 0 => 1
  | n + 1 => 1 + ∑ k : Fin n, Nat.stirlingFirst (n + 1) (k + 1) * a (k + 1)

/-- Kurkov's triangle `R(n,k)`, `0 ≤ k ≤ n`. -/
def R : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, k =>
    if k < n + 1 then
      (k + 1) * (∑ i ∈ Finset.range (n + 1), R n i + ∑ j ∈ Finset.range k, R n j)
    else 1

/-- Kurkov's conjecture: `a(n) = R(n,0)`. -/
theorem main : ∀ n : ℕ, R n 0 = a n := by
  sorry

end OMA.S_oeis_a375838
