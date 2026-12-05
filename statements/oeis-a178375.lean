import Mathlib

/-!
# OEIS A178375: records are consecutive primes

Source: https://oeis.org/A178375

Credit: @max-otc

a(n) is the greatest prime dividing gcd(L(n)-1, P(n)) (L = Lucas numbers, P = Perrin numbers), or 1 if there is none. Offset is 2.
Conjecture: the records of a (strict new maxima, for n ≥ 2) are consecutive primes. This is stated as: the set of record values equals the set of all primes (the first record is a(2) = 2).
-/

namespace OMA.S_oeis_a178375

/-- Lucas numbers: L(0)=2, L(1)=1, L(n+2)=L(n)+L(n+1). -/
def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | (n + 2) => lucas n + lucas (n + 1)

/-- Perrin numbers: P(0)=3, P(1)=0, P(2)=2, P(n+3)=P(n)+P(n+1). -/
def perrin : ℕ → ℕ
  | 0 => 3
  | 1 => 0
  | 2 => 2
  | (n + 3) => perrin n + perrin (n + 1)

/-- A178375: greatest prime dividing gcd(L(n)-1, P(n)), or 1 if none. -/
def a (n : ℕ) : ℕ :=
  ((Nat.gcd (lucas n - 1) (perrin n)).primeFactors.sup id) ⊔ 1

/-- n ≥ 2 is a record index: a n exceeds all earlier terms (from index 2). -/
def IsRecord (n : ℕ) : Prop :=
  2 ≤ n ∧ ∀ m, 2 ≤ m → m < n → a m < a n

theorem main : {v : ℕ | ∃ n, IsRecord n ∧ a n = v} = {p : ℕ | p.Prime} := by
  sorry

end OMA.S_oeis_a178375
