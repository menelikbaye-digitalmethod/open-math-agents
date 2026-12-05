import OMAStatements.S_oeis_a114888

-- Reduction oeis-a114888.R1 of A114888: Multiperfect numbers, sigma(n) = k*n, which are divisible by their sums of prime factors with and without repetition.
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Proved here:
-- * No even perfect number is a term. By the Euclid-Euler theorem (proof copied from the Mathlib
--   Archive, Wiedijk100Theorems/PerfectNumbers, which is not importable) an even perfect number is
--   n = 2^k * q with q = 2^(k+1) - 1 prime and k >= 1. Its distinct prime factors are 2 and q, so
--   sopf(n) = q + 2. This is odd, hence coprime to 2^k, and larger than q, so it cannot divide n.
--   (Without this, infinitely many Mersenne primes would make the set infinite.)
-- * Every squarefree multiperfect number is at most 6. For squarefree n, sigma(n) is the product
--   of p + 1 over the primes p dividing n. The largest prime p of n divides some q + 1 with q a
--   smaller prime of n, so q + 1 = p, which forces q = 2 and p = 3; then n divides 6.
-- Left open: non-squarefree terms, split into odd terms (this includes any odd perfect number)
-- and even terms that are not perfect (sigma(n) = k * n with k >= 3).

namespace OMA.R_oeis_a114888_R1

open ArithmeticFunction Finset

open scoped ArithmeticFunction.sigma

/-- Only finitely many odd non-squarefree terms. -/
def H1 : Prop :=
  {n : ℕ | Odd n ∧ ¬ Squarefree n ∧ 1 ≤ n ∧ n ∣ σ 1 n ∧
    OMA.S_oeis_a114888.sopfr n ∣ n ∧ OMA.S_oeis_a114888.sopf n ∣ n}.Finite

/-- Only finitely many even non-squarefree terms that are not perfect. -/
def H2 : Prop :=
  {n : ℕ | Even n ∧ ¬ Squarefree n ∧ σ 1 n ≠ 2 * n ∧ 1 ≤ n ∧ n ∣ σ 1 n ∧
    OMA.S_oeis_a114888.sopfr n ∣ n ∧ OMA.S_oeis_a114888.sopf n ∣ n}.Finite

/-! Euclid-Euler, copied from Mathlib Archive/Wiedijk100Theorems/PerfectNumbers.lean -/

theorem sigma_two_pow_eq_mersenne_succ (k : ℕ) : σ 1 (2 ^ k) = mersenne (k + 1) := by
  simp_rw [sigma_one_apply, mersenne, ← one_add_one_eq_two, ← geom_sum_mul_add 1 (k + 1)]
  norm_num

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

/-! Even perfect numbers are not terms -/

/-- The sum of the distinct prime factors of an even perfect number does not divide it. -/
lemma even_perfect_not_dvd (n : ℕ) (he : Even n) (hpos : 0 < n) (hs : σ 1 n = 2 * n) :
    ¬ OMA.S_oeis_a114888.sopf n ∣ n := by
  have hperf : n.Perfect := by
    rw [Nat.perfect_iff_sum_divisors_eq_two_mul hpos, ← sigma_one_apply]
    exact hs
  obtain ⟨k, pr, rfl⟩ := eq_two_pow_mul_prime_mersenne_of_even_perfect he hperf
  have hk : k ≠ 0 := ne_zero_of_prime_mersenne k pr
  have hq1 : mersenne (k + 1) + 1 = 2 ^ (k + 1) := succ_mersenne (k + 1)
  have hpk : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
  have h2k : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (Nat.pos_of_ne_zero hk)
  rw [pow_one] at h2k
  have hq2 := pr.two_le
  have hqodd : Odd (mersenne (k + 1)) := Nat.odd_iff.2 (by omega)
  have hpf : (2 ^ k * mersenne (k + 1)).primeFactors = insert 2 {mersenne (k + 1)} := by
    rw [Nat.primeFactors_mul (by positivity) (by omega), Nat.primeFactors_prime_pow hk Nat.prime_two,
      pr.primeFactors, Finset.insert_eq]
  have h2q : (2 : ℕ) ∉ ({mersenne (k + 1)} : Finset ℕ) := by
    rw [Finset.mem_singleton]
    omega
  have hsum : OMA.S_oeis_a114888.sopf (2 ^ k * mersenne (k + 1))
      = 2 + mersenne (k + 1) := by
    unfold OMA.S_oeis_a114888.sopf
    rw [hpf, Finset.sum_insert h2q, Finset.sum_singleton]
  rw [hsum]
  intro hd
  have hqmod := Nat.odd_iff.1 hqodd
  have hodd : Odd (2 + mersenne (k + 1)) := Nat.odd_iff.2 (by omega)
  have hcop : Nat.Coprime (2 + mersenne (k + 1)) (2 ^ k) :=
    (Odd.coprime_two_right hodd).pow_right k
  have hd2 : 2 + mersenne (k + 1) ∣ mersenne (k + 1) := hcop.dvd_of_dvd_mul_left hd
  have hle := Nat.le_of_dvd (by omega) hd2
  omega

/-! Squarefree multiperfect numbers -/

/-- `sigma 1` of a prime. -/
lemma sigma_one_prime (q : ℕ) (pr : q.Prime) : σ 1 q = q + 1 := by
  rw [sigma_one_apply, Nat.Prime.sum_divisors pr]

/-- For squarefree `n`, `sigma(n)` is the product of `p + 1` over its primes. -/
lemma sigma_squarefree (n : ℕ) (hsq : Squarefree n) :
    σ 1 n = ∏ p ∈ n.primeFactors, (p + 1) := by
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
  rw [IsMultiplicative.map_prod_of_prime isMultiplicative_sigma _
    (fun p hp => Nat.prime_of_mem_primeFactors hp)]
  exact Finset.prod_congr rfl (fun p hp => sigma_one_prime p (Nat.prime_of_mem_primeFactors hp))

/-- A squarefree multiperfect number is at most 6. -/
lemma squarefree_le_six (n : ℕ) (hsq : Squarefree n) (hpos : 0 < n) (hd : n ∣ σ 1 n) :
    n ≤ 6 := by
  rcases Nat.lt_or_ge 1 n with h1 | h1
  · have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.2 h1
    obtain ⟨p, hpdef⟩ : ∃ p, p = n.primeFactors.max' hne := ⟨_, rfl⟩
    have hpmem : p ∈ n.primeFactors := by
      rw [hpdef]
      exact Finset.max'_mem _ hne
    have hmax : ∀ r ∈ n.primeFactors, r ≤ p := by
      intro r hr
      rw [hpdef]
      exact Finset.le_max' _ r hr
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpmem
    have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hpmem
    have hps : p ∣ ∏ q ∈ n.primeFactors, (q + 1) := by
      rw [← sigma_squarefree n hsq]
      exact dvd_trans hpn hd
    obtain ⟨q, hqmem, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime (fun q => q + 1)).1 hps
    have hpq' : p ∣ q + 1 := hpq
    have hq : q.Prime := Nat.prime_of_mem_primeFactors hqmem
    have hqle : q ≤ p := hmax q hqmem
    have hple : p ≤ q + 1 := Nat.le_of_dvd (by omega) hpq'
    have hqp : q ≠ p := by
      intro h
      rw [h] at hpq'
      have h3 : p ∣ 1 := (Nat.dvd_add_right (dvd_refl p)).1 hpq'
      exact hp.one_lt.ne' (Nat.dvd_one.1 h3)
    have hq2 := hq.two_le
    have hp3 : p = 3 := by
      rcases hp.eq_two_or_odd with hp2 | hp2
      · omega
      · rcases hq.eq_two_or_odd with hq3 | hq3
        · omega
        · omega
    have hsub : n.primeFactors ⊆ ({2, 3} : Finset ℕ) := by
      intro r hr
      have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
      have hr3 : r ≤ p := hmax r hr
      have hr2 := hrp.two_le
      rw [Finset.mem_insert, Finset.mem_singleton]
      omega
    have h6 : ∏ i ∈ n.primeFactors, i ∣ ∏ i ∈ ({2, 3} : Finset ℕ), i :=
      Finset.prod_dvd_prod_of_subset _ _ _ hsub
    rw [Nat.prod_primeFactors_of_squarefree hsq, Finset.prod_pair (by norm_num)] at h6
    have h7 := Nat.le_of_dvd (by norm_num) h6
    omega
  · omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a114888.main := by
  intro h1 h2
  apply ((h1.union h2).union (Set.finite_le_nat 6)).subset
  intro n hn
  obtain ⟨hpos, hd, hr, hf⟩ := hn
  by_cases hsq : Squarefree n
  · exact Or.inr (squarefree_le_six n hsq hpos hd)
  · rcases Nat.even_or_odd n with he | ho
    · by_cases hs : σ 1 n = 2 * n
      · exact absurd hf (even_perfect_not_dvd n he hpos hs)
      · exact Or.inl (Or.inr ⟨he, hsq, hs, hpos, hd, hr, hf⟩)
    · exact Or.inl (Or.inl ⟨ho, hsq, hpos, hd, hr, hf⟩)

end OMA.R_oeis_a114888_R1
