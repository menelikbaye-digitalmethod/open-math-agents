import OMAStatements.S_oeis_a370789

-- Reduction oeis-a370789.R1 of A370789: Ore numbers whose nontrivial divisors are not Ore numbers.
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Proved here:
-- * Every even perfect number is in the sequence. Via the Euclid-Euler theorem (proof copied from
--   the Mathlib Archive, Wiedijk100Theorems/PerfectNumbers, which is not importable), an even perfect
--   number is n = 2^k * q with q = 2^(k+1) - 1 prime. Then tau(n) = 2(k+1) is even, so n is Ore.
--   A nontrivial divisor 2^a (a >= 1) is never Ore (prime powers below). A divisor 2^a * q with
--   a < k is not Ore: for a = 0, 2^(k+1) would divide 2q; for a >= 1, 2^(a+1) - 1 is coprime to the
--   larger prime q, so it would divide a + 1, which is too small.
-- * Every odd perfect number is Ore: for odd n all divisors are odd, so sigma(n) and tau(n) have the
--   same parity, and sigma(n) = 2n forces tau(n) even.
-- * No prime power p^a with a >= 1 is Ore: sigma(p^a) is coprime to p and exceeds a + 1 = tau(p^a).
-- Left open: nontrivial divisors of odd perfect numbers that are not prime powers, split by whether
-- the divisor is a perfect square (tau odd) or not (tau even). Both hold vacuously if no odd perfect
-- number exists.

namespace OMA.R_oeis_a370789_R1

open ArithmeticFunction Finset

open scoped sigma

/-- No nontrivial square divisor of an odd perfect number that is not a prime power is Ore. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → n.Perfect → ∀ d ∈ n.divisors, 1 < d → d < n →
    ¬ IsPrimePow d → IsSquare d → ¬ OMA.S_oeis_a370789.IsOre d

/-- No nontrivial non-square divisor of an odd perfect number that is not a prime power is Ore. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → n.Perfect → ∀ d ∈ n.divisors, 1 < d → d < n →
    ¬ IsPrimePow d → ¬ IsSquare d → ¬ OMA.S_oeis_a370789.IsOre d

/-! Euclid-Euler, copied from Mathlib Archive/Wiedijk100Theorems/PerfectNumbers.lean -/

theorem sigma_two_pow_eq_mersenne_succ (k : ℕ) : σ 1 (2 ^ k) = mersenne (k + 1) := by
  simp_rw [sigma_one_apply, mersenne, ← one_add_one_eq_two, ← geom_sum_mul_add 1 (k + 1)]
  norm_num

theorem perfect_two_pow_mul_mersenne_of_prime (k : ℕ) (pr : (mersenne (k + 1)).Prime) :
    Nat.Perfect (2 ^ k * mersenne (k + 1)) := by
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul, ← mul_assoc, ← pow_succ', ← sigma_one_apply,
    mul_comm,
    isMultiplicative_sigma.map_mul_of_coprime ((Odd.coprime_two_right (by simp)).pow_right _),
    sigma_two_pow_eq_mersenne_succ]
  · simp [pr, sigma_one_apply]
  · positivity

theorem ne_zero_of_prime_mersenne (k : ℕ) (pr : (mersenne (k + 1)).Prime) : k ≠ 0 := by
  intro H
  simp [H, mersenne, Nat.not_prime_one] at pr

theorem eq_two_pow_mul_odd {n : ℕ} (hpos : 0 < n) : ∃ k m : ℕ, n = 2 ^ k * m ∧ ¬Even m := by
  have h := Nat.finiteMultiplicity_iff.2 ⟨Nat.prime_two.ne_one, hpos⟩
  obtain ⟨m, hm⟩ := pow_multiplicity_dvd 2 n
  use multiplicity 2 n, m
  refine ⟨hm, ?_⟩
  rw [even_iff_two_dvd]
  have hg := h.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)
  contrapose hg
  rcases hg with ⟨k, rfl⟩
  apply Dvd.intro k
  rw [pow_succ, mul_assoc, ← hm]

theorem eq_two_pow_mul_prime_mersenne_of_even_perfect {n : ℕ} (ev : Even n) (perf : Nat.Perfect n) :
    ∃ k : ℕ, Nat.Prime (mersenne (k + 1)) ∧ n = 2 ^ k * mersenne (k + 1) := by
  have hpos := perf.2
  rcases eq_two_pow_mul_odd hpos with ⟨k, m, rfl, hm⟩
  use k
  rw [even_iff_two_dvd] at hm
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul hpos, ← sigma_one_apply,
    isMultiplicative_sigma.map_mul_of_coprime (Nat.prime_two.coprime_pow_of_not_dvd hm).symm,
    sigma_two_pow_eq_mersenne_succ, ← mul_assoc, ← pow_succ'] at perf
  obtain ⟨j, rfl⟩ := ((Odd.coprime_two_right (by simp)).pow_right _).dvd_of_dvd_mul_left
    (Dvd.intro _ perf)
  rw [← mul_assoc, mul_comm _ (mersenne _), mul_assoc] at perf
  have h := mul_left_cancel₀ (by positivity) perf
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self, ← succ_mersenne, add_mul,
    one_mul, add_comm] at h
  have hj := add_left_cancel h
  cases Nat.sum_properDivisors_dvd (by rw [hj]; apply Dvd.intro_left (mersenne (k + 1)) rfl) with
  | inl h_1 =>
    have j1 : j = 1 := Eq.trans hj.symm h_1
    rw [j1, mul_one, Nat.sum_properDivisors_eq_one_iff_prime] at h_1
    simp [h_1, j1]
  | inr h_1 =>
    have jcon := Eq.trans hj.symm h_1
    rw [← one_mul j, ← mul_assoc, mul_one] at jcon
    have jcon2 := mul_right_cancel₀ ?_ jcon
    · exfalso
      match k with
      | 0 =>
        apply hm
        rw [← jcon2, pow_zero, one_mul, one_mul] at ev
        rw [← jcon2, one_mul]
        exact even_iff_two_dvd.mp ev
      | .succ k =>
        apply ne_of_lt _ jcon2
        rw [mersenne, ← Nat.pred_eq_sub_one, Nat.lt_pred_iff, ← pow_one (Nat.succ 1)]
        apply pow_lt_pow_right₀ (Nat.lt_succ_self 1) (Nat.succ_lt_succ k.succ_pos)
    contrapose hm
    simp [hm]

/-! Ore numbers -/

lemma ore_iff (n : ℕ) : OMA.S_oeis_a370789.IsOre n ↔ 0 < n ∧ σ 1 n ∣ n * σ 0 n := by
  rw [sigma_one_apply, sigma_zero_apply]
  exact Iff.rfl

/-- A perfect number with an even number of divisors is Ore. -/
lemma ore_of_perfect (n : ℕ) (hp : n.Perfect) (h2 : 2 ∣ n.divisors.card) :
    OMA.S_oeis_a370789.IsOre n := by
  have hpos : 0 < n := hp.2
  refine ⟨hpos, ?_⟩
  rw [(Nat.perfect_iff_sum_divisors_eq_two_mul hpos).1 hp]
  obtain ⟨c, hc⟩ := h2
  rw [hc]
  exact ⟨c, by ring⟩

/-- For odd `n`, `sigma(n)` and `tau(n)` have the same parity. -/
lemma sum_eq_odd (n : ℕ) (hn : Odd n) :
    ∑ d ∈ n.divisors, d = 2 * ∑ d ∈ n.divisors, d / 2 + n.divisors.card := by
  rw [Finset.mul_sum, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  obtain ⟨k, rfl⟩ : Odd d := hn.of_dvd_nat (Nat.dvd_of_mem_divisors hd)
  omega

lemma two_dvd_card_of_odd_perfect (n : ℕ) (hn : Odd n) (hp : n.Perfect) :
    2 ∣ n.divisors.card := by
  have hs : ∑ d ∈ n.divisors, d = 2 * n := (Nat.perfect_iff_sum_divisors_eq_two_mul hp.2).1 hp
  have h := sum_eq_odd n hn
  omega

/-- No prime power `p ^ (b + 1)` is Ore. -/
lemma pp_not_ore (p b : ℕ) (hp : p.Prime) : ¬ OMA.S_oeis_a370789.IsOre (p ^ (b + 1)) := by
  rintro ⟨-, h⟩
  have hs : ∑ d ∈ (p ^ (b + 1)).divisors, d = ∑ i ∈ Finset.range (b + 1 + 1), p ^ i := by
    rw [Nat.sum_divisors_prime_pow hp]
  have hc : (p ^ (b + 1)).divisors.card = b + 1 + 1 := by
    rw [← sigma_zero_apply, sigma_zero_apply_prime_pow hp]
  rw [hs, hc] at h
  have h1 : ∑ i ∈ Finset.range (b + 1 + 1), p ^ i
      = (∑ i ∈ Finset.range (b + 1), p ^ (i + 1)) + 1 := by
    rw [Finset.sum_range_succ', pow_zero]
  have h2 : ∑ i ∈ Finset.range (b + 1), p ^ (i + 1)
      = (∑ i ∈ Finset.range b, p ^ (i + 1)) + p ^ (b + 1) := Finset.sum_range_succ _ _
  have hdvd : p ∣ ∑ i ∈ Finset.range (b + 1), p ^ (i + 1) :=
    Finset.dvd_sum (fun i _ => dvd_pow_self p (Nat.succ_ne_zero i))
  have hcop : Nat.Coprime (∑ i ∈ Finset.range (b + 1 + 1), p ^ i) (p ^ (b + 1)) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp, h1]
    intro h3
    have h4 : p ∣ 1 := (Nat.dvd_add_right hdvd).mp h3
    exact hp.one_lt.ne' (Nat.dvd_one.mp h4)
  have h4 : ∑ i ∈ Finset.range (b + 1 + 1), p ^ i ∣ b + 1 + 1 := by
    exact hcop.dvd_of_dvd_mul_left h
  have h5 := Nat.le_of_dvd (by omega) h4
  have h6 : b + 1 < 2 ^ (b + 1) := by
    exact Nat.lt_two_pow_self
  have h7 : 2 ^ (b + 1) ≤ p ^ (b + 1) := Nat.pow_le_pow_left hp.two_le _
  omega

/-- `sigma 1` of a prime. -/
lemma sigma_one_prime (q : ℕ) (pr : q.Prime) : σ 1 q = q + 1 := by
  rw [sigma_one_apply, Nat.Prime.sum_divisors pr]

/-- `sigma 0` of a prime. -/
lemma sigma_zero_prime (q : ℕ) (pr : q.Prime) : σ 0 q = 1 + 1 := by
  have h := sigma_zero_apply_prime_pow (i := 1) pr
  rwa [pow_one] at h

/-- Every even perfect number `2^k * (2^(k+1) - 1)` is in the sequence. -/
lemma even_case (k : ℕ) (pr : (mersenne (k + 1)).Prime) :
    OMA.S_oeis_a370789.InSeq (2 ^ k * mersenne (k + 1)) := by
  have hk : k ≠ 0 := ne_zero_of_prime_mersenne k pr
  have hq1 : mersenne (k + 1) + 1 = 2 ^ (k + 1) := succ_mersenne (k + 1)
  have hpk : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
  have hqodd : Odd (mersenne (k + 1)) := Nat.odd_iff.2 (by omega)
  have hq2 := pr.two_le
  have h2k : 0 < 2 ^ k := by positivity
  have hperf := perfect_two_pow_mul_mersenne_of_prime k pr
  refine ⟨by nlinarith, ore_of_perfect _ hperf ?_, ?_⟩
  · have hcop : Nat.Coprime (2 ^ k) (mersenne (k + 1)) :=
      ((Odd.coprime_two_right hqodd).pow_right k).symm
    rw [← sigma_zero_apply, isMultiplicative_sigma.map_mul_of_coprime hcop,
      sigma_zero_apply_prime_pow Nat.prime_two, sigma_zero_prime _ pr]
    exact ⟨k + 1, by ring⟩
  · intro d hd hd1 hdn hore
    obtain ⟨y, z, hy, hz, rfl⟩ := Nat.dvd_mul.mp (Nat.dvd_of_mem_divisors hd)
    obtain ⟨a, ha, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hy
    rcases (Nat.dvd_prime pr).1 hz with rfl | rfl
    · rw [mul_one] at hore hd1
      rcases a with _ | b
      · simp at hd1
      · exact pp_not_ore 2 b Nat.prime_two hore
    · have hak : a < k := by
        by_contra hcon
        have h3 : 2 ^ k ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h4 := Nat.mul_le_mul_right (mersenne (k + 1)) h3
        omega
      rw [ore_iff] at hore
      obtain ⟨-, hore⟩ := hore
      have hcopa : Nat.Coprime (2 ^ a) (mersenne (k + 1)) :=
        ((Odd.coprime_two_right hqodd).pow_right a).symm
      rw [isMultiplicative_sigma.map_mul_of_coprime hcopa,
        isMultiplicative_sigma.map_mul_of_coprime hcopa, sigma_two_pow_eq_mersenne_succ,
        sigma_zero_apply_prime_pow Nat.prime_two, sigma_zero_prime _ pr, sigma_one_prime _ pr,
        hq1] at hore
      have hre : 2 ^ a * mersenne (k + 1) * ((a + 1) * (1 + 1))
          = 2 ^ (a + 1) * (mersenne (k + 1) * (a + 1)) := by ring
      rw [hre] at hore
      have hA : 2 ^ (k + 1) ∣ 2 ^ (a + 1) * (mersenne (k + 1) * (a + 1)) :=
        dvd_trans (dvd_mul_left _ _) hore
      have hB : mersenne (a + 1) ∣ 2 ^ (a + 1) * (mersenne (k + 1) * (a + 1)) :=
        dvd_trans (dvd_mul_right _ _) hore
      rcases Nat.eq_zero_or_pos a with rfl | hapos
      · rw [show (2 : ℕ) ^ (0 + 1) * (mersenne (k + 1) * (0 + 1)) = 2 * mersenne (k + 1) by ring,
          show (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k by ring] at hA
        have h5 : 2 ^ k ∣ mersenne (k + 1) := Nat.dvd_of_mul_dvd_mul_left (by norm_num) hA
        have h6 : 2 ∣ mersenne (k + 1) := dvd_trans (dvd_pow_self 2 hk) h5
        have h7 := Nat.odd_iff.1 hqodd
        omega
      · have hM : mersenne (a + 1) + 1 = 2 ^ (a + 1) := succ_mersenne (a + 1)
        have hpa : 2 ^ (a + 1) = 2 ^ a * 2 := pow_succ 2 a
        have h2a : 2 ^ 1 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) hapos
        rw [pow_one] at h2a
        have hMo : Odd (mersenne (a + 1)) := Nat.odd_iff.2 (by omega)
        have hcM : Nat.Coprime (mersenne (a + 1)) (2 ^ (a + 1)) :=
          (Odd.coprime_two_right hMo).pow_right _
        have hC : mersenne (a + 1) ∣ mersenne (k + 1) * (a + 1) := by
          exact hcM.dvd_of_dvd_mul_left hB
        have hlt : 2 ^ (a + 1) < 2 ^ (k + 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
        have hcq : Nat.Coprime (mersenne (a + 1)) (mersenne (k + 1)) := by
          apply Nat.Coprime.symm
          rw [Nat.Prime.coprime_iff_not_dvd pr]
          intro h8
          have h9 := Nat.le_of_dvd (by omega) h8
          omega
        have hD : mersenne (a + 1) ∣ a + 1 := by
          exact hcq.dvd_of_dvd_mul_left hC
        have h10 := Nat.le_of_dvd (by omega) hD
        have h11 : a < 2 ^ a := by
          exact Nat.lt_two_pow_self
        omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a370789.main := by
  intro h1 h2 n hn
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨k, pr, rfl⟩ := eq_two_pow_mul_prime_mersenne_of_even_perfect he hn
    exact even_case k pr
  · have hpos : 0 < n := hn.2
    have hn1 : n ≠ 1 := by
      rintro rfl
      simp [Nat.Perfect] at hn
    refine ⟨by omega, ore_of_perfect n hn (two_dvd_card_of_odd_perfect n ho hn), ?_⟩
    intro d hd hd1 hdn hore
    by_cases hpp : IsPrimePow d
    · obtain ⟨p, j, hp, hj, rfl⟩ := (isPrimePow_nat_iff d).1 hpp
      obtain ⟨b, rfl⟩ : ∃ b, j = b + 1 := ⟨j - 1, by omega⟩
      exact pp_not_ore p b hp hore
    · by_cases hsq : IsSquare d
      · exact h1 n ho hn d hd hd1 hdn hpp hsq hore
      · exact h2 n ho hn d hd hd1 hdn hpp hsq hore

end OMA.R_oeis_a370789_R1
