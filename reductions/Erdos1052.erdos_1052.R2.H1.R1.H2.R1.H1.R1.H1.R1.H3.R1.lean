import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H1_R1

/-!
For base two, a bound on the half-order bounds every prime divisor of the shift.
For an odd prime base, the half-order one case is a linear congruence, while larger
half-orders require a prime divisor with a specified multiplicative order.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1

/-- For the fixed base two, it suffices to bound the half-order. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ r ∈ R, r ^ n.factorization r
    let T := S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c)
    4 ≤ S.card → R.Nonempty → 4 ≤ n.factorization 2 →
    ∀ p ∈ T, ∀ q ∈ R, 2 * q ∣ p + 1 →
    ∀ k : ℕ, 0 < k → k ∣ n.factorization 2 → Odd (n.factorization 2 / k) →
      orderOf (2 : ZMod q) = 2 * k → k ≤ K

/-- Half-order one gives a second prime in the same linear progression, with odd exponent. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ r ∈ R, r ^ n.factorization r
    let T := S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c)
    4 ≤ S.card → R.Nonempty → 4 ≤ n.factorization 2 →
    ∀ p ∈ T, ∀ q ∈ R, 2 * q ∣ p + 1 →
    ∀ b ∈ R, q < b → Odd (n.factorization b) → 2 * q ∣ b + 1 → q ≤ B

/-- For an odd base of larger half-order, the full even shift is divisible by twice the prime. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ r ∈ R, r ^ n.factorization r
    let T := S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c)
    4 ≤ S.card → R.Nonempty → 4 ≤ n.factorization 2 →
    ∀ p ∈ T, ∀ q ∈ R, 2 * q ∣ p + 1 →
    ∀ b ∈ R, ∀ k : ℕ, 1 < k → k ∣ n.factorization b → Odd (n.factorization b / k) →
      orderOf (b : ZMod q) = 2 * k → 2 * k ∣ q - 1 → 2 * q ∣ b ^ k + 1 → q ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  rintro ⟨K, boundTwo⟩ ⟨L, boundLinear⟩ ⟨M, boundPower⟩
  refine ⟨max (2 ^ K + 1) (max L M), ?_⟩
  intro n hn S R c T hs hr h2 p hp q hq shift
  rintro ⟨b, hb, hbType, k, hk, hkDvd, hkOdd, hkOrder, hkResidue, hkShift⟩
  rcases hbType with rfl | hbR
  · have hle := boundTwo n hn hs hr h2 p hp q hq shift k hk hkDvd hkOdd (by simpa using hkOrder)
    have hpow : (2 : ℕ) ^ k ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) hle
    exact (Nat.le_of_dvd (Nat.succ_pos _) hkShift).trans
      ((Nat.add_le_add_right hpow 1).trans (le_max_left _ _))
  · have qPrime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    have qNeTwo := (Finset.mem_filter.mp hq).2.1
    have bOdd := (Nat.prime_of_mem_primeFactors hb).odd_of_ne_two (Finset.mem_filter.mp hbR).2.1
    have evenShift : 2 ∣ b ^ k + 1 := ((bOdd.pow (n := k)).add_odd odd_one).two_dvd
    have fullShift := ((Nat.coprime_primes Nat.prime_two qPrime).mpr qNeTwo.symm)
      |>.mul_dvd_of_dvd_of_dvd evenShift hkShift
    by_cases hkOne : k = 1
    · subst k
      have linearShift : 2 * q ∣ b + 1 := by simpa only [pow_one] using fullShift
      have hsize := Nat.le_of_dvd (Nat.succ_pos b) linearShift
      have hlt : q < b := by have := qPrime.two_le; omega
      have hle := boundLinear n hn hs hr h2 p hp q hq shift b hbR hlt
        (by simpa only [Nat.div_one] using hkOdd) linearShift
      exact hle.trans ((le_max_left L M).trans (le_max_right _ _))
    · have hle := boundPower n hn hs hr h2 p hp q hq shift b hbR k (by omega)
        hkDvd hkOdd hkOrder hkResidue fullShift
      exact hle.trans ((le_max_right L M).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
