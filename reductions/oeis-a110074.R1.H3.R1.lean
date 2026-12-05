import OMAReductions.R_oeis_a110074_R1

-- Reduction oeis-a110074.R1.H3.R1 of step oeis-a110074.R1.H3
-- Credit: @perturbedmuffin

namespace OMA.R_oeis_a110074_R1_H3_R1

open OMA.S_oeis_a110074 ArithmeticFunction

-- Even candidates remaining after the exclusions for multiples of six,
-- twice an odd number, and prime powers.
def H1 : Prop := ∀ n : ℕ, 1 < n → 4 ≤ n.primeFactorsList.length →
  4 ∣ n → ¬ 3 ∣ n → ¬ IsPrimePow n → 3 * n.totient.totient < n.totient → ¬ P n

-- For an odd candidate with multiple distinct primes, the divisor sum
-- must have exactly one factor of two.
def H2 : Prop := ∀ n : ℕ, 1 < n → 4 ≤ n.primeFactorsList.length →
  Odd n → n.primeFactors.Nontrivial → sigma 1 n % 4 = 2 →
  3 * n.totient.totient < n.totient → ¬ P n

lemma not_six_dvd {n : ℕ} (hn : 0 < n) (hP : P n) : ¬ 6 ∣ n := by
  rintro ⟨t, rfl⟩
  have ht : 0 < t := by omega
  let D : Finset ℕ := {t, 2 * t, 3 * t, 6 * t}
  have hSub : D ⊆ (6 * t).divisors := by
    intro d hd
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hd
    refine Nat.mem_divisors.mpr ⟨?_, by omega⟩
    rcases hd with rfl | rfl | rfl | rfl
    · exact ⟨6, by omega⟩
    · exact ⟨3, by omega⟩
    · exact ⟨2, by omega⟩
    · exact dvd_refl _
  have hsum : D.sum id = 12 * t := by
    simp [D, show t ≠ 2 * t by omega, show t ≠ 3 * t by omega,
      show t ≠ 6 * t by omega, show 2 * t ≠ 3 * t by omega,
      show 2 * t ≠ 6 * t by omega, show 3 * t ≠ 6 * t by omega]
    omega
  have hbound := Finset.sum_le_sum_of_subset_of_nonneg (f := id) hSub
    (fun _ _ _ => Nat.zero_le _)
  rw [hsum] at hbound
  change 12 * t ≤ ∑ d ∈ (6 * t).divisors, d at hbound
  rw [← sigma_one_apply] at hbound
  have hpos : 0 < (6 * t).totient.totient := Nat.totient_pos.mpr (Nat.totient_pos.mpr hn)
  unfold P at hP
  omega

lemma not_large_prime_power {p k : ℕ} (hp : p.Prime) (hk : 3 ≤ k) : ¬ P (p ^ k) := by
  have hK : k = (k - 3) + 3 := by omega
  let j := k - 3
  have hr : k = j + 3 := hK
  rw [hr]
  intro hP
  have hPowerDiv : p ^ 2 ∣ (p ^ (j + 3)).totient := by
    rw [show j + 3 = j + 2 + 1 by omega, Nat.totient_prime_pow_succ hp]
    use p ^ j * (p - 1)
    rw [pow_add]
    ring
  have hPhiDiv : p ∣ (p ^ (j + 3)).totient.totient := by
    have h := Nat.totient_dvd_of_dvd hPowerDiv
    rw [Nat.totient_prime_pow_succ hp 1, pow_one] at h
    exact (dvd_mul_right p (p - 1)).trans h
  have : Fact p.Prime := ⟨hp⟩
  have hSigma : (sigma 1 (p ^ (j + 3)) : ZMod p) = 1 := by
    rw [sigma_one_apply_prime_pow hp, Nat.cast_sum, Finset.sum_range_succ']
    simp [pow_succ]
  have hPhi : ((p ^ (j + 3)).totient.totient : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hPhiDiv
  have hN : ((p ^ (j + 3) : ℕ) : ZMod p) = 0 := by simp [pow_add]
  unfold P at hP
  have hEq : sigma 1 (p ^ (j + 3)) + 3 * (p ^ (j + 3)).totient.totient = 2 * p ^ (j + 3) := by
    omega
  have hMod := congrArg (fun n : ℕ => (n : ZMod p)) hEq
  push_cast at hMod
  rw [← Nat.cast_pow] at hMod
  simp [hSigma, hPhi, hN] at hMod

lemma odd_sigma_residue {n : ℕ} (hn : 1 < n) (hOdd : Odd n)
    (hTwo : n.primeFactors.Nontrivial) (hP : P n) : sigma 1 n % 4 = 2 := by
  obtain ⟨p, hpMem, q, hqMem, hpq⟩ := hTwo
  obtain ⟨hp, hpn, _⟩ := Nat.mem_primeFactors.mp hpMem
  obtain ⟨hq, hqn, _⟩ := Nat.mem_primeFactors.mp hqMem
  have hco := (Nat.coprime_primes hp hq).mpr hpq
  have hpqDiv := hco.mul_dvd_of_dvd_of_dvd hpn hqn
  have ht := Nat.totient_dvd_of_dvd hpqDiv
  rw [Nat.totient_mul hco, Nat.totient_prime hp, Nat.totient_prime hq] at ht
  have hpo := hp.odd_of_ne_two (fun he => hOdd.not_two_dvd_nat (he ▸ hpn))
  have hqo := hq.odd_of_ne_two (fun he => hOdd.not_two_dvd_nat (he ▸ hqn))
  obtain ⟨u, hu⟩ := hpo
  obtain ⟨v, hv⟩ := hqo
  have hpa : p - 1 = 2 * u := by omega
  have hqa : q - 1 = 2 * v := by omega
  have hFour : 4 ∣ (p - 1) * (q - 1) := ⟨u * v, by rw [hpa, hqa]; ring⟩
  have hEight : 8 ≤ (p - 1) * (q - 1) := by
    have hpMin := hp.two_le
    have hqMin := hq.two_le
    by_cases hpBig : 5 ≤ p
    · exact Nat.mul_le_mul (by omega : 4 ≤ p - 1) (by omega : 2 ≤ q - 1)
    · exact Nat.mul_le_mul (by omega : 2 ≤ p - 1) (by omega : 4 ≤ q - 1)
  have hTotBig := hEight.trans (Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) ht)
  obtain ⟨w, hw⟩ := Firoozbakht.four_div_tot (hFour.trans ht) (by omega)
  obtain ⟨z, hz⟩ := hOdd
  unfold P at hP
  omega

lemma totient_bound {n : ℕ} (hn : 1 < n) (hNotPrime : ¬ n.Prime) (hP : P n) :
    3 * n.totient.totient < n.totient := by
  have hd : n.minFac ∈ n.properDivisors := Nat.mem_properDivisors.mpr
    ⟨Nat.minFac_dvd n, (Nat.not_prime_iff_minFac_lt (by omega)).mp hNotPrime⟩
  have hp : 1 < n.minFac := (Nat.minFac_prime (by omega : n ≠ 1)).one_lt
  have hlt : (∑ d ∈ n.properDivisors, d.totient) < ∑ d ∈ n.properDivisors, d :=
    Finset.sum_lt_sum (fun i _ => Nat.totient_le i) ⟨n.minFac, hd, Nat.totient_lt _ hp⟩
  have hsum := Nat.sum_totient n
  rw [← Nat.insert_self_properDivisors (by omega : n ≠ 0),
    Finset.sum_insert Nat.self_notMem_properDivisors] at hsum
  have hσ : sigma 1 n = (∑ d ∈ n.properDivisors, d) + n := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold P at hP
  omega

theorem main : H1 → H2 → OMA.R_oeis_a110074_R1.H3 := by
  intro hEven hOdd n hn hLength hP
  have hNotPower : ¬ IsPrimePow n := by
    intro h
    obtain ⟨p, k, hp, _, rfl⟩ := (isPrimePow_nat_iff n).mp h
    rw [hp.primeFactorsList_pow, List.length_replicate] at hLength
    exact not_large_prime_power hp (by omega) hP
  have hNotPrime : ¬ n.Prime := fun hp => hNotPower
    ((isPrimePow_nat_iff n).mpr ⟨n, 1, hp, by decide, pow_one n⟩)
  have hTot := totient_bound hn hNotPrime hP
  by_cases hTwo : 2 ∣ n
  · have hFour : 4 ∣ n := by
      obtain ⟨m, hm⟩ := hTwo
      have hNotOdd : ¬ Odd m := fun ho => Firoozbakht.not_twice_odd ho (hm ▸ hP)
      obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp hNotOdd
      exact ⟨t, by omega⟩
    have hNoThree : ¬ 3 ∣ n := fun hThree => not_six_dvd (by omega) hP
      ((show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd hTwo hThree)
    exact hEven n hn hLength hFour hNoThree hNotPower hTot hP
  · have ho : Odd n := by
      have hmod : n % 2 ≠ 0 := fun hz => hTwo (Nat.dvd_iff_mod_eq_zero.mpr hz)
      exact ⟨n / 2, by omega⟩
    have hs := (Nat.not_isPrimePow_iff_nontrivial_of_two_le (by omega)).mp hNotPower
    exact hOdd n hn hLength ho hs (odd_sigma_residue hn ho hs hP) hTot hP

end OMA.R_oeis_a110074_R1_H3_R1
