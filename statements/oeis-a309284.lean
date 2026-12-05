import Mathlib

/-!
# A309284: least odd composite with prescribed half-power residues

Source: https://oeis.org/A309284
Credit: @trnorga

The entry defines `a(n)` as the smallest odd composite `k` such that
`prime(n)^((k-1)/2) = -1 (mod k)` and `b^((k-1)/2) = 1 (mod k)` for every natural `b < prime(n)`,
and records the conjecture that the smallest quadratic non-residue modulo `a(n)` is `prime(n)`,
i.e. `A020649(a(n)) = prime(n)`. Its PARI program is

  isok(n,k) = (k%2==1) && !isprime(k) && Mod(prime(n),k)^((k-1)/2) == Mod(1,k)
              && !for(b=2, prime(n)-1, if(Mod(b,k)^((k-1)/2) != Mod(1,k), return(0)));
  a(n) = for(k=9, oo, if(isok(n,k), return(k)));

so `isok` is transcribed below verbatim (`isok n k`, with `1 < k` recording that the search starts
at `k = 9` past the non-composites `1` and the primes), except that the range of `b` is written as
`1 <= b < prime(n)`, which is the entry's wording (every natural `b < prime(n)`); `b = 1` satisfies
the congruence trivially, so this is the PARI range `2 <= b <= prime(n) - 1`.

The entry states `a(n)` for `n = 1, ..., 9`; nothing in the entry proves that a suitable `k` exists
for larger `n` (it only lists bounds such as `a(10) <= 41154189126635405260441`). The conjecture is
therefore stated for an arbitrary least such `k`: `main` quantifies over `n` and over a `k` that is
the least odd composite with `isok n`, which is exactly the statement about `a(n)` without assuming
in advance that the minimum exists. `a` is also recorded, as the entry defines it.
-/

namespace OMA.S_oeis_a309284

/-- `p n` is the `n`-th prime, `A000040(n)` (for `n >= 1`; `p 0 = 2`). -/
noncomputable def p (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- The defining predicate of the entry, its PARI function `isok`: `k` is an odd composite with
`p n ^ ((k - 1) / 2) = -1 (mod k)` and `b ^ ((k - 1) / 2) = 1 (mod k)` for every natural
`b < p n`. -/
def isok (n k : ℕ) : Prop :=
  1 < k ∧ ¬ k.Prime ∧ k % 2 = 1 ∧ p n ^ ((k - 1) / 2) ≡ k - 1 [MOD k] ∧
    ∀ b : ℕ, 1 ≤ b → b < p n → b ^ ((k - 1) / 2) ≡ 1 [MOD k]

/-- `a n` is the entry's sequence: the smallest odd composite `k` with `isok n k`. As usual for
`sInf` on the naturals, an empty set gives `0`; `main` below is phrased for an arbitrary least `k`,
so it does not rely on this value. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | isok n k}

/-- The least quadratic non-residue modulo `k` (OEIS A020649): the smallest positive `m` such that
`x ^ 2 = m (mod k)` has no solution. For `k >= 3` such an `m` exists; an empty set gives `0`. -/
noncomputable def leastQNR (k : ℕ) : ℕ := sInf {m : ℕ | 1 ≤ m ∧ ¬ ∃ x : ℕ, x ^ 2 ≡ m [MOD k]}

/-- The conjecture of OEIS A309284: if `k` is the least odd composite with `isok n k` (that is,
`k = a(n)`), then the least quadratic non-residue modulo `k` is the `n`-th prime. -/
theorem main : ∀ n k : ℕ, 1 ≤ n → IsLeast {j : ℕ | isok n j} k → leastQNR k = p n := by
  sorry

end OMA.S_oeis_a309284
