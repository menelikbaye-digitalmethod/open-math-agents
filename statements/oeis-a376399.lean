import Mathlib

/-!
# A376399: a(0) = 1, and for n > 0, a(n) is the least k such that A276075(k) = a(n-1) + A276075(a(n-1)), where A276075 is the factorial base log-function.

Source: https://oeis.org/A376399
Credit: @sobrien032

Antti Karttunen's entry, revision #37 (November 4, 2024), starts at index 0.
A276075 starts at input 1. It sums the exponents in the prime factorization,
weighted by the factorials of the one-based ranks of the primes. In particular
A276075(1) = 0. Its Lean extension at 0 is immaterial because every term and
every candidate for a minimum is positive. A276076 starts at input 0. It places
the digit of weight (j+1)! in the exponent of the prime of one-based rank j+1.
That digit is the quotient by (j+1)! reduced modulo j+2. For input n, all such
digits with j ≥ n vanish, so a product over j < n suffices.

The stated partial sum at index n is the sum over 0 ≤ j < n, with empty sum at
index 0. The variants start at 1 and are lexicographically later than the
canonical sequence, as witnessed by their first differing term. A product
attempt at i copies the canonical sequence through i inclusive, uses the
prescribed product at i+1, and takes the least positive representative at
every subsequent step. The total definition of the least representative
has an unreachable fallback because the log takes every natural value.

"Conjecture: there are infinitely many variants b of this sequence, such that
A276075(b(n)) = partial sums of b (shifted once right). One way to construct
them: set i for some value >= 4, construct b first as here, but at point i, set
b(i+1) = b(i) * A276076(b(i)), and after that, proceed as before, always finding
a minimal k satisfying the condition. Unless b(i+1) = a(i+1), then b differs
from this sequence but satisfies the same general condition, except that it
is not the lexicographically earliest one. See also A376400."

The infinitude ranges over distinct variant sequences. The product
construction is recorded pointwise: at each i ≥ 4, a changed term gives a
variant. A376400 is a cross-reference to an example. This is the entry's
only explicitly labeled conjecture.
-/

namespace OMA.S_oeis_a376399

/-- A276075, the factorial-base logarithm on positive integers. -/
def factorialLog (n : ℕ) : ℕ :=
  n.factorization.sum fun p e => e * p.primeCounting.factorial

/-- A276076, the factorial-base exponential on nonnegative integers. -/
noncomputable def factorialExp (n : ℕ) : ℕ :=
  ∏ j ∈ Finset.range n, (Nat.nth Nat.Prime j) ^ ((n / (j + 1).factorial) % (j + 2))

open Classical in
/-- The least positive integer with the given factorial-base logarithm. -/
noncomputable def leastRepresentative (s : ℕ) : ℕ :=
  if h : ∃ k, 0 < k ∧ factorialLog k = s then Nat.find h else 1

/-- The canonical greedy sequence A376399. -/
noncomputable def a : ℕ → ℕ
  | 0 => 1
  | n + 1 => leastRepresentative (a n + factorialLog (a n))

/-- The sequence obtained by the proposed single exceptional step at i. -/
noncomputable def productVariant (i : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 =>
      if n < i then a (n + 1)
      else if n = i then a n * factorialExp (a n)
      else
        leastRepresentative (productVariant i n + factorialLog (productVariant i n))

/-- A positive sequence starting at 1 that obeys the shifted sum law
and whose first difference from the greedy sequence is an increase. -/
def IsVariant (b : ℕ → ℕ) : Prop :=
  b 0 = 1 ∧
  (∀ n, 0 < b n ∧ factorialLog (b n) = ∑ j ∈ Finset.range n, b j) ∧
  ∃ k, (∀ j < k, b j = a j) ∧ a k < b k

theorem main :
    {b : ℕ → ℕ | IsVariant b}.Infinite ∧
    ∀ i ≥ 4, productVariant i (i + 1) ≠ a (i + 1) → IsVariant (productVariant i) := by
  sorry

end OMA.S_oeis_a376399
