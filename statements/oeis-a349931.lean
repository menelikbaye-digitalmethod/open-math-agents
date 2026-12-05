import Mathlib

/-!
# A349931: Numbers that have an equal number of factorizations of even and odd length in both unordered and ordered manners.

Source: https://oeis.org/A349931
Credit: @rantech-za

The entry states: Wilf's conjecture is equivalent to the statement that this sequence is the
set difference of A319240 and A006881.

* A349931 (this sequence): positive n whose unordered factorizations (multisets of factors,
  each at least 2, with product n) of even length are as many as those of odd length, and whose
  ordered factorizations (lists of factors, each at least 2, with product n) of even length are
  as many as those of odd length. The empty factorization of n = 1 has length 0 (even).
* A319240: positive n with as many even-length as odd-length unordered factorizations.
* A006881: squarefree semiprimes, the products p * q of two distinct primes.

The statement is the set equality A349931 = A319240 minus A006881. For squarefree n with k prime
factors the unordered alternating count is the complementary Bell number, so this is Wilf's
conjecture that the complementary Bell numbers vanish only at k = 2 (open; it is known that there
is at most one exception, see De Angelis and Marcello, Amer. Math. Monthly 123 (2016) 557-573,
arXiv:2305.08046).

`unord n P` and `ord n P` count the unordered and ordered factorizations of n whose length
satisfies P (these sets are finite for n positive).
-/

namespace OMA.S_oeis_a349931

theorem main :
    let unord : ℕ → (ℕ → Prop) → ℕ := fun n P =>
      {s : Multiset ℕ | (∀ x ∈ s, 2 ≤ x) ∧ s.prod = n ∧ P (Multiset.card s)}.ncard
    let ord : ℕ → (ℕ → Prop) → ℕ := fun n P =>
      {l : List ℕ | (∀ x ∈ l, 2 ≤ x) ∧ l.prod = n ∧ P l.length}.ncard
    {n : ℕ | 0 < n ∧ unord n Even = unord n Odd ∧ ord n Even = ord n Odd} =
      {n : ℕ | 0 < n ∧ unord n Even = unord n Odd} \
        {n : ℕ | ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p * q} := by
  sorry

end OMA.S_oeis_a349931
