import Mathlib

/-!
# A371699: smallest composite dividing the concatenation of its descending prime factors in base n

Source: https://oeis.org/A371699
Author of the entry: Chai Wah Wu, Apr 12 2024.

Name: "The smallest composite number which divides the concatenation of its descending
ordered prime factors, with repetition, when written in base n."

Conjecture (from the entry): "Conjecture: a(n) <= A371641(n) for n >= 2."

A371641 (Scott R. Shannon, Mar 30 2024): "The smallest composite number which divides the
concatenation of its ascending ordered prime factors, with repetition, when written in
base n."

Formalization notes.
* Offset 2 for both sequences; the conjecture is stated for every n >= 2.
* `concat b l` is the number whose base-b representation is the concatenation of the
  base-b representations of the entries of `l`, the first entry being the most significant:
  each entry `p` is appended by multiplying by `b ^ (number of base-b digits of p)` and
  adding `p`.
* `Nat.primeFactorsList m` lists the prime factors of m with repetition in ascending
  order; its reverse is the descending order.
* "Composite" is `1 < m ∧ ¬ m.Prime`. Both sequences are the infimum of the set of
  composite m with the divisibility property.
-/

namespace OMA.S_oeis_a371699

/-- Concatenation, in base b, of the base-b representations of the entries of l. -/
def concat (b : ℕ) (l : List ℕ) : ℕ :=
  l.foldl (fun acc p => acc * b ^ (Nat.digits b p).length + p) 0

/-- A371699(n): descending order of the prime factors. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {m : ℕ | 1 < m ∧ ¬ m.Prime ∧ m ∣ concat n m.primeFactorsList.reverse}

/-- A371641(n): ascending order of the prime factors. -/
noncomputable def A371641 (n : ℕ) : ℕ :=
  sInf {m : ℕ | 1 < m ∧ ¬ m.Prime ∧ m ∣ concat n m.primeFactorsList}

theorem main : ∀ n : ℕ, 2 ≤ n → a n ≤ A371641 n := by
  sorry

end OMA.S_oeis_a371699
