import Mathlib

/-!
# A291834: First positions of records in A252665

Source: https://oeis.org/A291834

A252665(n) is the number of ways to write n as n = a*b*c*d*e with
1 <= a <= b <= c <= d <= e <= n (https://oeis.org/A252665). A291834 lists the first positions
of records in A252665: 1, 4, 8, 12, 16, 24, 36, 48, 72, 96, 120, 144, 216, ...

Conjecture (from the comment section of the entry, Michael De Vlieger, Sep 03 2017):
Conjectures based on a(n) < 10^7:
1. Numbers in a(n) are products of the first several consecutive primes p.
2. Outside of a(1), the least prime factor of a(n) has multiplicity > 1. This implies no
primes, primorials, or squarefree a(n) for n > 1.
3. The greatest prime factor of a(n) generally has multiplicity 1. Note, however, exceptions
in a(n) for n = {1, 2, 3, 5, 7, 9, 12, 13, 15, 17, 19, 26, 29, 33, 73, ...}.
4. The multiplicities of prime factors p of m generally decrease or stay the same as p
increases.

Formalization notes.
* `A252665 n` counts the 5-tuples (a, b, c, d, e) with 1 <= a <= b <= c <= d <= e <= n and
  a*b*c*d*e = n, literally as in the name of A252665.
* `IsRecordPos m` says that m >= 1 is a first position of a record of A252665, i.e.
  A252665(j) < A252665(m) for every 1 <= j < m (A252665 has offset 1). The terms of A291834
  are exactly these m, listed in increasing order (a(1) = 1, since the first value is a
  record), so a statement about every term a(n) is a statement about every such m, and
  a(1) corresponds to m = 1.
* Conjectures 1 and 2 are the precise claims of the list, and `main` is their conjunction:
  (1) the prime factors of m are the first several primes, i.e. if a prime p divides m then
  every prime q < p divides m (m = 1 is the empty product); (2) for m other than a(1) = 1,
  the least prime factor `Nat.minFac m` has multiplicity > 1, i.e. its square divides m.
  The sentence after conjecture 2 is a stated consequence, not an extra claim. Conjectures 3
  and 4 are explicitly hedged (generally, with exceptions listed by the author), so they are
  not precise claims and are not part of the statement.
-/

namespace OMA.S_oeis_a291834

/-- A252665(n): the number of (a, b, c, d, e) with 1 <= a <= b <= c <= d <= e <= n and
a*b*c*d*e = n. -/
def A252665 (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n ×ˢ Finset.Icc 1 n ×ˢ Finset.Icc 1 n ×ˢ
      Finset.Icc 1 n).filter fun t : ℕ × ℕ × ℕ × ℕ × ℕ =>
    t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ t.2.2.2.1 ∧ t.2.2.2.1 ≤ t.2.2.2.2 ∧
      t.1 * t.2.1 * t.2.2.1 * t.2.2.2.1 * t.2.2.2.2 = n).card

/-- m is a first position of a record of A252665, i.e. a term of A291834. -/
def IsRecordPos (m : ℕ) : Prop :=
  1 ≤ m ∧ ∀ j : ℕ, 1 ≤ j → j < m → A252665 j < A252665 m

theorem main : ∀ m : ℕ, IsRecordPos m →
    (∀ p q : ℕ, p.Prime → q.Prime → q < p → p ∣ m → q ∣ m) ∧
    (m ≠ 1 → m.minFac ^ 2 ∣ m) := by
  sorry

end OMA.S_oeis_a291834
