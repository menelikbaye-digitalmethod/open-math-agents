import Mathlib

/-!
# OEIS A339887 vs A323437: factorizations into primes or squarefree semiprimes

Source: https://oeis.org/A339887

Credit: @max-otc

Conjecture: for every n ≥ 1, A339887(n) (the number of factorizations of n into primes or squarefree
semiprimes) equals A323437(n), the number of semistandard Young tableaux whose entries are the prime
indices of n (as a multiset; the prime index of p is pi(p)).
Conventions: n ≥ 1, factorizations are unordered (multisets of factors). A tableau is a list of
nonempty rows, with row lengths weakly decreasing, rows weakly increasing, columns strictly increasing.
The empty tableau counts for n = 1. A323437(0) is not compared.
-/

namespace OMA.S_oeis_a339887

/-- A339887: number of multisets of factors, each a prime or a product of two distinct primes,
with product n. -/
noncomputable def a339887 (n : ℕ) : ℕ :=
  {m : Multiset ℕ | (∀ x ∈ m, Nat.Prime x ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ x = p * q)
    ∧ m.prod = n}.ncard

/-- Semistandard Young tableau given as a list of rows (English notation). -/
def IsSSYT (T : List (List ℕ)) : Prop :=
  (∀ r ∈ T, r ≠ []) ∧
  T.Pairwise (fun r s => s.length ≤ r.length) ∧
  (∀ r ∈ T, r.Pairwise (· ≤ ·)) ∧
  (∀ i j : ℕ, i + 1 < T.length → j < (T.getD (i + 1) []).length →
    (T.getD i []).getD j 0 < (T.getD (i + 1) []).getD j 0)

/-- A323437: number of semistandard Young tableaux whose multiset of entries is the multiset
of prime indices of n. -/
noncomputable def a323437 (n : ℕ) : ℕ :=
  {T : List (List ℕ) | IsSSYT T ∧
    (↑T.flatten : Multiset ℕ) = ↑(n.primeFactorsList.map Nat.primeCounting)}.ncard

theorem main : ∀ n : ℕ, 1 ≤ n → a339887 n = a323437 n := by
  sorry

end OMA.S_oeis_a339887
