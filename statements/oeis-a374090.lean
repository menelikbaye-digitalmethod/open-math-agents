import Mathlib

-- OEIS A374090, Seiichi Manyama. Formula conjectured by David A. Corneth.
namespace OMA.S_oeis_a374090

/-- Count ordered pairs of positive integers with the prescribed norm.
Both coordinates of any such pair are at most k. -/
def representations (k : ℕ) : ℕ :=
  (((Finset.Icc 1 k) ×ˢ (Finset.Icc 1 k)).filter fun p =>
    p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = k).card

/-- Prime congruent to 1 modulo 3 with zero-based index i. -/
noncomputable def splitPrime (i : ℕ) : ℕ :=
  Nat.nth (fun p => Nat.Prime p ∧ p % 3 = 1) i

/-- Assign the exponents b-1 to consecutive split primes. -/
noncomputable def primeProduct (i : ℕ) : List ℕ → ℕ
  | [] => 1
  | b :: bs => splitPrime i ^ (b - 1) * primeProduct (i + 1) bs

/-- Minimize over all ordered multiplicative factorizations, including [] for 1. -/
noncomputable def f (m : ℕ) : ℕ :=
  sInf {v : ℕ | ∃ bs : List ℕ, bs.prod = m ∧ (∀ b ∈ bs, 2 ≤ b) ∧
    primeProduct 0 bs = v}

theorem main :
    ∀ n : ℕ, IsLeast {k : ℕ | representations k = n}
      (if n = 0 then 0 else if Odd n then 3 * f n else min (f n) (f (n + 1))) := by
  sorry

end OMA.S_oeis_a374090
