import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R2

open Finset

/-- An even power of an odd number is one modulo four. -/
theorem even_power_two_valuation {p e : ℕ} (hp : Odd p) (he : Even e) :
    padicValNat 2 (1 + p ^ e) = 1 := by
  obtain ⟨k, rfl⟩ := he
  rw [← two_mul, pow_mul']
  have hmod : (1 + (p ^ k) ^ 2) % 4 = 2 := by
    have hodd : (p ^ k) % 2 = 1 := Nat.odd_iff.mp hp.pow
    have hlt := Nat.mod_lt (p ^ k) (by decide : 0 < 4)
    have hcases : (p ^ k) % 4 = 1 ∨ (p ^ k) % 4 = 3 := by omega
    rw [Nat.add_mod, Nat.pow_mod]
    rcases hcases with h | h <;> norm_num [h]
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hn : 1 + (p ^ k) ^ 2 ≠ 0 := by omega
  have h1 : 2 ^ 1 ∣ 1 + (p ^ k) ^ 2 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  have h2 : ¬2 ^ 2 ∣ 1 + (p ^ k) ^ 2 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  have hlo := (padicValNat_dvd_iff_le hn).mp h1
  have hhi := mt (padicValNat_dvd_iff_le hn).mpr h2
  omega

/-- An odd exponent leaves the two-adic valuation of the sum with one unchanged. -/
theorem odd_power_two_valuation {p e : ℕ} (hp : Odd p) (he : Odd e) :
    padicValNat 2 (1 + p ^ e) = padicValNat 2 (p + 1) := by
  have h : emultiplicity (2 : ℤ) ((p : ℤ) ^ e - (-1 : ℤ) ^ e) =
      emultiplicity (2 : ℤ) ((p : ℤ) - (-1 : ℤ)) := by
    apply emultiplicity_pow_sub_pow_of_prime
    · exact Nat.prime_iff_prime_int.mp Nat.prime_two
    · rw [sub_neg_eq_add]
      have hdiv : 2 ∣ p + 1 := even_iff_two_dvd.mp hp.add_one
      exact_mod_cast hdiv
    · exact_mod_cast hp.not_two_dvd_nat
    · exact_mod_cast he.not_two_dvd_nat
  rw [he.neg_one_pow, sub_neg_eq_add, sub_neg_eq_add] at h
  have h' : emultiplicity (2 : ℕ) (p ^ e + 1) = emultiplicity (2 : ℕ) (p + 1) := by
    rw [← Int.natCast_emultiplicity, ← Int.natCast_emultiplicity]
    push_cast
    exact h
  rw [add_comm, ← Nat.cast_inj (R := ℕ∞), padicValNat_eq_emultiplicity (by omega),
    padicValNat_eq_emultiplicity (by omega)]
  exact h'

/-- The valuation of the unitary divisor product splits according to exponent parity. -/
theorem two_adic_balance {n : ℕ} (hn : n ≠ 0)
    (h2 : 0 < padicValNat 2 n)
    (hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    padicValNat 2 n + 1 =
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ Even (n.factorization p))).card +
      ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ Odd (n.factorization p)),
        padicValNat 2 (p + 1) := by
  have hfactor := Nat.factorization_prod_apply (p := 2)
    (S := n.primeFactors) (g := fun p => 1 + p ^ n.factorization p) (by simp)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simp only [Nat.factorization_def _ Nat.prime_two] at hfactor
  rw [hprod, padicValNat.mul (by decide : 2 ≠ 0) hn, padicValNat_self, add_comm 1] at hfactor
  rw [hfactor, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases hp2 : p = 2
  · subst p
    have hpos : 0 < n.factorization 2 := by simpa [Nat.factorization_def _ Nat.prime_two] using h2
    have heven : Even (2 ^ n.factorization 2) :=
      even_iff_two_dvd.mpr (dvd_pow_self 2 hpos.ne')
    have hodd : Odd (1 + 2 ^ n.factorization 2) := by
      simpa only [add_comm] using heven.add_one
    simp [padicValNat.eq_zero_of_not_dvd hodd.not_two_dvd_nat]
  · have hodd := (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp2
    rcases Nat.even_or_odd (n.factorization p) with he | ho
    · simp [hp2, he, Nat.not_odd_iff_even.mpr he, even_power_two_valuation hodd he]
    · simp [hp2, ho, Nat.not_even_iff_odd.mpr ho, odd_power_two_valuation hodd ho]

theorem odd_exponent_one_mod_three {n p : ℕ} (h3 : ¬3 ∣ n)
    (heven : ∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0)
    (hp : p ∈ n.primeFactors) (ho : Odd (n.factorization p)) :
    p % 3 = 1 := by
  have hnot : p % 3 ≠ 2 := by
    intro h
    have he := heven p hp h
    have ho' := Nat.odd_iff.mp ho
    omega
  have hnot0 : p % 3 ≠ 0 := by
    intro h
    exact h3 ((Nat.dvd_iff_mod_eq_zero.mpr h).trans (Nat.dvd_of_mem_primeFactors hp))
  omega

/-- Uniformly bound the number of odd prime factors with even exponent. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    17 ∣ padicValNat 2 n → 354689 ^ 2 ∣ n →
    padicValNat 17 (padicValNat 2 n) + 1 ≤ (S.filter (fun q => q % 3 = 2)).card →
    (∀ j : ℕ, j + 1 ≤ padicValNat 17 (padicValNat 2 n) →
      ∃ q ∈ S, q % 3 = 2 ∧ 17 ^ (j + 1) ∣ q - 1 ∧ ¬ q ∣ 16 ^ (17 ^ j) + 1) →
    ¬354689 ∣ padicValNat 2 n →
    n.factorization 17 % 11084 = 5542 →
    5 ∈ S → 29 ∈ S →
    (∃ q ∈ n.primeFactors, 17 ∣ 1+q^n.factorization q ∧ 17^38 ∣ n.factorization q) → (n.primeFactors.filter (fun p => p ≠ 2 ∧ Even (n.factorization p))).card ≤ K

/-- Uniformly bound the weighted contribution of odd exponents from primes equal to one modulo three. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    17 ∣ padicValNat 2 n → 354689 ^ 2 ∣ n →
    padicValNat 17 (padicValNat 2 n) + 1 ≤ (S.filter (fun q => q % 3 = 2)).card →
    (∀ j : ℕ, j + 1 ≤ padicValNat 17 (padicValNat 2 n) →
      ∃ q ∈ S, q % 3 = 2 ∧ 17 ^ (j + 1) ∣ q - 1 ∧ ¬ q ∣ 16 ^ (17 ^ j) + 1) →
    ¬354689 ∣ padicValNat 2 n →
    n.factorization 17 % 11084 = 5542 →
    5 ∈ S → 29 ∈ S →
    (∃ q ∈ n.primeFactors, 17 ∣ 1+q^n.factorization q ∧ 17^38 ∣ n.factorization q) → (∑ p ∈ n.primeFactors.filter
      (fun p => p ≠ 2 ∧ Odd (n.factorization p) ∧ p % 3 = 1),
        padicValNat 2 (p + 1)) ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1.H3 := by
  rintro ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨B + C, ?_⟩
  intro n hn S hS hcard hprod h3 heven hmin hsimple hmod hseed hparity hsource
    h8 h17 h17a hsquare hrank hlayers hnot hexp h5 h29 hsupplier
  have hcount := hB n hn S hS hcard hprod h3 heven hmin hsimple hmod hseed hparity hsource
    h8 h17 h17a hsquare hrank hlayers hnot hexp h5 h29 hsupplier
  have hweight := hC n hn S hS hcard hprod h3 heven hmin hsimple hmod hseed hparity hsource
    h8 h17 h17a hsquare hrank hlayers hnot hexp h5 h29 hsupplier
  have hfilter : n.primeFactors.filter (fun p => p ≠ 2 ∧ Odd (n.factorization p)) =
      n.primeFactors.filter (fun p => p ≠ 2 ∧ Odd (n.factorization p) ∧ p % 3 = 1) := by
    apply Finset.filter_congr
    intro p hp
    exact ⟨fun ⟨hp2, ho⟩ => ⟨hp2, ho, odd_exponent_one_mod_three h3 hmod hp ho⟩,
      fun ⟨hp2, ho, _⟩ => ⟨hp2, ho⟩⟩
  have hbalance := two_adic_balance hn.2.ne' (by omega)
    (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
  rw [hfilter] at hbalance
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R2
