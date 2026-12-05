import OMAReductions.R_OeisA185150_conjecture_R1

-- Reduction OeisA185150.conjecture.R1.H2.R1 of step OeisA185150.conjecture.R1.H2
-- Credit: @Alewawa

/-! Separate a lower bound for the prime count from a lower bound for the
quadratic character sum between consecutive squares. -/

open scoped BigOperators

namespace OMA.R_OeisA185150_conjecture_R1_H2_R1

private def intervalPrimes (n : ℕ) : Finset ℕ :=
  (Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime

/-- Lower bound for the number of primes between consecutive squares. -/
def H1 : Prop :=
  ∀ n : ℕ, 10 ^ 9 < n → n / n.log2 < (intervalPrimes n).card

/-- One-sided bound on the sum of quadratic characters over those primes. -/
def H2 : Prop :=
  ∀ n : ℕ, 10 ^ 9 < n →
    -((n / n.log2 : ℕ) : ℤ) ≤ ∑ p ∈ intervalPrimes n, jacobiSym (n : ℤ) p

theorem main : H1 → H2 → OMA.R_OeisA185150_conjecture_R1.H2 := by
  intro hcount hsum n hn
  by_contra hpos
  have hnegative (p : ℕ) (hp : p ∈ intervalPrimes n) :
      jacobiSym (n : ℤ) p = -1 := by
    obtain ⟨hpInterval, hpPrime⟩ := Finset.mem_filter.mp hp
    have hpLower := (Finset.mem_Ioo.mp hpInterval).1
    have hnLarge : 2 < n := by omega
    have hnp : n < p := by nlinarith
    have hpNe : p ≠ 2 := by omega
    have hcoprime : (n : ℤ).gcd (p : ℤ) = 1 := by
      rw [Int.gcd_natCast_natCast]
      exact (Nat.coprime_of_lt_prime (by omega) hnp hpPrime).symm
    rcases jacobiSym.eq_one_or_neg_one hcoprime with hOne | hNeg
    · exfalso
      apply hpos
      unfold OeisA185150.a
      rw [Finset.sum_boole]
      exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr
        ⟨hpInterval, hpPrime, hpNe, hOne⟩⟩
    · exact hNeg
  have hsumEq : (∑ p ∈ intervalPrimes n, jacobiSym (n : ℤ) p) =
      -((intervalPrimes n).card : ℤ) := by
    calc
      _ = ∑ _p ∈ intervalPrimes n, (-1 : ℤ) :=
        Finset.sum_congr rfl hnegative
      _ = _ := by simp
  have hCharacterBound := hsum n hn
  rw [hsumEq] at hCharacterBound
  have hPrimeCount := hcount n hn
  omega

end OMA.R_OeisA185150_conjecture_R1_H2_R1
