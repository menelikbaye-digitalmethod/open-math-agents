import Mathlib

/-!
# A348514: all terms after 4 are squarefree

Source: https://oeis.org/A348514
Credit: @trnorga

A348514 lists the numbers k with A003961(k) = 2*k+1, where A003961 shifts the prime
factorization of n one step towards larger primes: every prime p in the factorization of k
is replaced by the least prime greater than p, its exponent unchanged. That is exactly the
entry's own program (Mathematica: f[p_, e_] := NextPrime[p]^e; s[n] := Times @@ f @@@
FactorInteger[n]; Select[Range[10^5], s[#] == 2*# + 1 &]).

Antti Karttunen's comment of Oct 29 2021 conjectures (see also the conjecture in A348511)
that after 4 all other terms are squarefree. The entry labels this as a conjecture only
(it begins with the words: it seems that), and no proof is recorded there; 4 itself is a
term but is not squarefree, hence the strict inequality in the hypothesis.

The first terms are 4, 10, 57, 1054, 2626, 68727; the entry's table goes up to
7239182861878, and every listed term greater than 4 is squarefree.
-/

namespace OMA.S_oeis_a348514

/-- The least prime strictly greater than `p` (for `p` prime, the next prime after `p`). -/
def nextPrime (p : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes (p + 1))

/-- OEIS A003961: replace every prime factor `p` of `n` by the next prime, keeping the
exponent; `1` maps to `1`. -/
def primeShift (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, (nextPrime p) ^ (n.factorization p)

theorem main : ∀ k : ℕ, primeShift k = 2 * k + 1 → 4 < k → Squarefree k := by
  sorry

end OMA.S_oeis_a348514
