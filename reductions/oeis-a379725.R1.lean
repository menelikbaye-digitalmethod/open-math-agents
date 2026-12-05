import OMAStatements.S_oeis_a379725

-- Reduction oeis-a379725.R1 of A379725: a(n) = A023900(n*A000396(n)).
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Write f(m) = A023900(m) = prod over primes p | m of (1 - p). Proved here:
-- * For a, b >= 1: f(a b) * prod over p in S of (1 - p) = f(a) f(b), where S is the set of common
--   prime factors of a and b (inclusion-exclusion on the prime factor sets).
-- * Even perfect numbers: by the Euclid-Euler theorem (proof copied from the Mathlib Archive,
--   Wiedijk100Theorems/PerfectNumbers, which is not importable), P = 2^k M with M = 2^(k+1) - 1
--   prime. If M does not divide the index n, then S = {2} for even n and S is empty for odd n, so
--   the product over S is exactly (-1)^(n+1) and the claimed identity holds.
-- * M does not divide n whenever no odd perfect number is at most P: then every perfect number up
--   to P is 2^j (2^(j+1) - 1) with j <= k, so 1 <= n <= k + 1 < M.
-- * Odd perfect numbers P: the identity holds whenever the index n is odd and coprime to P
--   (then S is empty and (-1)^(n+1) = 1).
-- Left open (both are equivalent to the target on their cases, and both hold vacuously if there
-- is no odd perfect number):
-- H1: an odd perfect number has an odd index, coprime to it.
-- H2: if some odd perfect number is at most the even perfect number 2^k (2^(k+1) - 1), then
--     2^(k+1) - 1 does not divide the index of that even perfect number.

namespace OMA.R_oeis_a379725_R1

open ArithmeticFunction Finset

open scoped sigma

/-- If `P` is an odd perfect number, the number of perfect numbers up to `P` is odd and
coprime to `P`. -/
def H1 : Prop :=
  ∀ P : ℕ, Odd P → ∑ d ∈ P.divisors, d = 2 * P →
    Odd (Set.ncard {m : ℕ | (1 ≤ m ∧ ∑ d ∈ m.divisors, d = 2 * m) ∧ m ≤ P}) ∧
      Nat.Coprime (Set.ncard {m : ℕ | (1 ≤ m ∧ ∑ d ∈ m.divisors, d = 2 * m) ∧ m ≤ P}) P

/-- If `2 ^ (k + 1) - 1` is prime and some odd perfect number is at most
`2 ^ k * (2 ^ (k + 1) - 1)`, then `2 ^ (k + 1) - 1` does not divide the number of perfect numbers
up to `2 ^ k * (2 ^ (k + 1) - 1)`. -/
def H2 : Prop :=
  ∀ k : ℕ, (2 ^ (k + 1) - 1).Prime →
    (∃ m : ℕ, Odd m ∧ ∑ d ∈ m.divisors, d = 2 * m ∧ m ≤ 2 ^ k * (2 ^ (k + 1) - 1)) →
    ¬ (2 ^ (k + 1) - 1) ∣
      Set.ncard {m : ℕ | (1 ≤ m ∧ ∑ d ∈ m.divisors, d = 2 * m) ∧ m ≤ 2 ^ k * (2 ^ (k + 1) - 1)}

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

/-! The product over prime factors -/

/-- Inclusion-exclusion for `A023900` over the union of the prime factor sets. -/
lemma key (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    OMA.S_oeis_a379725.a023900 (a * b) * ∏ p ∈ a.primeFactors ∩ b.primeFactors, (1 - (p : ℤ)) =
      OMA.S_oeis_a379725.a023900 a * OMA.S_oeis_a379725.a023900 b := by
  unfold OMA.S_oeis_a379725.a023900
  rw [Nat.primeFactors_mul ha hb]
  exact Finset.prod_union_inter

lemma finish (X A B c I : ℤ) (h : X * I = A * B) (hI : I = c) (hc : c * c = 1) :
    X = c * A * B := by
  rw [← hI] at hc ⊢
  linear_combination I * h - X * hc

/-- If no odd perfect number is at most `2 ^ k * mersenne (k + 1)`, there are at most `k + 1`
perfect numbers up to it. -/
lemma card_le (k : ℕ) (hpos : 0 < mersenne (k + 1))
    (hno : ∀ m : ℕ, Odd m → ∑ d ∈ m.divisors, d = 2 * m → m ≤ 2 ^ k * mersenne (k + 1) → False) :
    Set.ncard {m : ℕ | (1 ≤ m ∧ ∑ d ∈ m.divisors, d = 2 * m) ∧ m ≤ 2 ^ k * mersenne (k + 1)}
      ≤ k + 1 := by
  have hsub : {m : ℕ | (1 ≤ m ∧ ∑ d ∈ m.divisors, d = 2 * m) ∧ m ≤ 2 ^ k * mersenne (k + 1)} ⊆
      (((Finset.range (k + 1)).image (fun j => 2 ^ j * mersenne (j + 1)) : Finset ℕ) : Set ℕ) := by
    rintro m ⟨⟨hm1, hms⟩, hmP⟩
    rcases Nat.even_or_odd m with he | ho
    · have hperf : m.Perfect := (Nat.perfect_iff_sum_divisors_eq_two_mul (by omega)).2 hms
      obtain ⟨j, -, rfl⟩ := eq_two_pow_mul_prime_mersenne_of_even_perfect he hperf
      rw [Finset.coe_image, Finset.coe_range]
      refine ⟨j, ?_, rfl⟩
      rw [Set.mem_Iio]
      by_contra hj
      have h1 : 2 ^ (k + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : mersenne (k + 1) ≤ mersenne (j + 1) := mersenne_le_mersenne.2 (by omega)
      have h4 := Nat.mul_le_mul h1 h2
      rw [pow_succ] at h4
      have h5 : 0 < 2 ^ k * mersenne (k + 1) := Nat.mul_pos (by positivity) hpos
      nlinarith
    · exact (hno m ho hms hmP).elim
  calc _ ≤ ((((Finset.range (k + 1)).image (fun j => 2 ^ j * mersenne (j + 1)) : Finset ℕ)
          : Set ℕ)).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = ((Finset.range (k + 1)).image (fun j => 2 ^ j * mersenne (j + 1))).card :=
        Set.ncard_coe_finset _
    _ ≤ (Finset.range (k + 1)).card := Finset.card_image_le
    _ = k + 1 := Finset.card_range _

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a379725.main := by
  intro h1 h2 n P hn hP hcard
  obtain ⟨hP1, hPs⟩ := hP
  have hP0 : P ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hc : ((-1 : ℤ) ^ (n + 1)) * (-1) ^ (n + 1) = 1 := by
    rw [← mul_pow]
    norm_num
  have hkey := key n P hn0 hP0
  rcases Nat.even_or_odd P with hPe | hPo
  · have hperf : P.Perfect := (Nat.perfect_iff_sum_divisors_eq_two_mul (by omega)).2 hPs
    obtain ⟨k, pr, rfl⟩ := eq_two_pow_mul_prime_mersenne_of_even_perfect hPe hperf
    have hk : k ≠ 0 := ne_zero_of_prime_mersenne k pr
    have hMn : ¬ mersenne (k + 1) ∣ n := by
      by_cases hex : ∃ m : ℕ, Odd m ∧ ∑ d ∈ m.divisors, d = 2 * m ∧
          m ≤ 2 ^ k * (2 ^ (k + 1) - 1)
      · have h2' := h2 k pr hex
        have hc' : Set.ncard {m : ℕ | (1 ≤ m ∧ ∑ d ∈ m.divisors, d = 2 * m) ∧
            m ≤ 2 ^ k * (2 ^ (k + 1) - 1)} = n := hcard
        rw [hc'] at h2'
        exact h2'
      · have hc' : Set.ncard {m : ℕ | (1 ≤ m ∧ ∑ d ∈ m.divisors, d = 2 * m) ∧
            m ≤ 2 ^ k * mersenne (k + 1)} = n := hcard
        have hle := card_le k pr.pos (fun m ho hs hm => hex ⟨m, ho, hs, hm⟩)
        rw [hc'] at hle
        intro hdvd
        have h3 := Nat.le_of_dvd (by omega) hdvd
        have hM : mersenne (k + 1) + 1 = 2 ^ (k + 1) := succ_mersenne (k + 1)
        have hpk : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
        have hlt : k < 2 ^ k := Nat.lt_two_pow_self
        omega
    have hPf : (2 ^ k * mersenne (k + 1)).primeFactors = {2} ∪ {mersenne (k + 1)} := by
      rw [Nat.primeFactors_mul (by positivity) pr.ne_zero,
        Nat.primeFactors_prime_pow hk Nat.prime_two, pr.primeFactors]
    rw [hPf] at hkey
    refine finish _ _ _ _ _ hkey ?_ hc
    rcases Nat.even_or_odd n with hne | hno
    · have hs : n.primeFactors ∩ ({2} ∪ {mersenne (k + 1)}) = {2} := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton, Nat.mem_primeFactors]
        constructor
        · rintro ⟨⟨-, hxn, -⟩, rfl | rfl⟩
          · rfl
          · exact absurd hxn hMn
        · rintro rfl
          exact ⟨⟨Nat.prime_two, even_iff_two_dvd.mp hne, hn0⟩, Or.inl rfl⟩
      rw [hs, Finset.prod_singleton, (Even.add_one hne).neg_one_pow]
      norm_num
    · have hd : Disjoint n.primeFactors ({2} ∪ {mersenne (k + 1)}) := by
        rw [Finset.disjoint_left]
        intro x hx hx'
        rw [Nat.mem_primeFactors] at hx
        rw [Finset.mem_union, Finset.mem_singleton, Finset.mem_singleton] at hx'
        rcases hx' with rfl | rfl
        · exact (Nat.not_even_iff_odd.mpr hno) (even_iff_two_dvd.mpr hx.2.1)
        · exact hMn hx.2.1
      rw [Finset.disjoint_iff_inter_eq_empty.mp hd, Finset.prod_empty,
        (Odd.add_one hno).neg_one_pow]
  · obtain ⟨hodd, hcop⟩ := h1 P hPo hPs
    have hc' : Set.ncard {m : ℕ | (1 ≤ m ∧ ∑ d ∈ m.divisors, d = 2 * m) ∧ m ≤ P} = n := hcard
    rw [hc'] at hodd hcop
    refine finish _ _ _ _ _ hkey ?_ hc
    rw [Finset.disjoint_iff_inter_eq_empty.mp (Nat.Coprime.disjoint_primeFactors hcop),
      Finset.prod_empty, (Odd.add_one hodd).neg_one_pow]

end OMA.R_oeis_a379725_R1
