import Mathlib

/-!
# OEIS A349938. Pairs of strict local maxima in divisor counts

Source: https://oeis.org/A349938
Credit: @retiredrats

Use the divisor formulas of https://oeis.org/A309906 and https://oeis.org/A079612
to define the first sequence independently of the limit inferior.
-/

namespace OMA.S_oeis_a349938

/-- The fixed modulus A079612, written using the prime factorization from the OEIS entry. -/
def fixedModulus (n : ℕ) : ℕ :=
  if Odd n then 2
  else
    2 ^ (n.factorization 2 + 2) *
      ((Finset.Icc 3 (n + 1)).filter (fun p => p.Prime ∧ p - 1 ∣ n)).prod
        (fun p => p ^ (n.factorization p + 1))

/-- A309906 is the divisor count of the fixed modulus times two to the divisor count of n. -/
def predictedCount (n : ℕ) : ℕ :=
  (fixedModulus n).divisors.card * 2 ^ n.divisors.card

/-- Take the limit inferior of the divisor count of `p ^ k - 1` over the increasing primes. -/
noncomputable def primeLiminf (k : ℕ) : ℕ∞ :=
  Filter.liminf (fun i : ℕ => (((Nat.nth Nat.Prime i) ^ k - 1).divisors.card : ℕ∞)) Filter.atTop

/-- The five values starting at k-1 rise, fall, rise and fall, giving peaks at k and k+2. -/
def twoPeaks {α : Type*} [LT α] (f : ℕ → α) (k : ℕ) : Prop :=
  f (k - 1) < f k ∧ f (k + 1) < f k ∧
    f (k + 1) < f (k + 2) ∧ f (k + 3) < f (k + 2)

theorem main : ∀ k : ℕ, 1 < k → Odd k →
    (twoPeaks predictedCount k ↔ twoPeaks primeLiminf k) := by
  sorry

end OMA.S_oeis_a349938
