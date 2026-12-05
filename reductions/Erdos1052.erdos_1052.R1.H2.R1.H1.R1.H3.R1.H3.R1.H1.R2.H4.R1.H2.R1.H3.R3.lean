import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H4_R1_H2_R1

/-! The forced component at 6700417 admits only three families of exponents. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R2.H4.R1.H2.R1.H3.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R2.H4.R1.H2.R1.H3
-- Credit: @EmanueleCornaggia

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H4_R1_H2_R1_H3_R3

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (dvd_of_dvd_two_mul dvd_two_mul_of_src)

private theorem sparse_min {S : Finset ℕ} (hcard : 2 ≤ S.card)
    (hbig : ∀ z ∈ S, S.card + 3 ≤ z)
    (hweight : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 56 / 55)
    {p : ℕ} (hp : p ∈ S) : 279 ≤ p := by
  let f := fun z : ℕ => ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))
  have hcast (z : ℕ) (hz : z ∈ S) : (S.card : ℚ) + 3 ≤ (z : ℚ) := by
    exact_mod_cast hbig z hz
  have hden (z : ℕ) (hz : z ∈ S) : 0 < (z : ℚ) - 2 - (S.card : ℚ) := by
    linarith [hcast z hz]
  have hone (z : ℕ) (hz : z ∈ S) : 1 ≤ f z := by
    apply (le_div_iff₀ (hden z hz)).mpr
    have hnonneg : (0 : ℚ) ≤ (S.card : ℚ) := by positivity
    linarith
  have hprod : f p ≤ ∏ z ∈ S, f z := by
    refine (Finset.prod_singleton f p).symm.le.trans ?_
    exact Finset.prod_le_prod_of_subset_of_one_le (Finset.singleton_subset_iff.mpr hp)
      (fun z hz => zero_le_one.trans (hone z (Finset.singleton_subset_iff.mpr hp hz)))
      (fun z hz _ => hone z hz)
  have hterm : f p ≤ 56 / 55 := hprod.trans hweight
  have hlin := (div_le_iff₀ (hden p hp)).mp hterm
  have hc : (2 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hcard
  have bound : (279 : ℚ) ≤ (p : ℚ) := by linarith
  exact_mod_cast bound

/-- The unique simple prime congruent to 2 modulo 3 is the only such odd prime below 279. -/
theorem small_factor_eq {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hcard : 2 ≤ S.card) (hbig : ∀ z ∈ S, S.card + 3 ≤ z)
    (hweight : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 56 / 55)
    (unique : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 1 → p = q)
    {p : ℕ} (prime : p.Prime) (odd : p ≠ 2) (mod3 : p % 3 = 2)
    (small : p < 279) (divisor : p ∣ n) : p = q := by
  have mem := Nat.mem_primeFactors.mpr ⟨prime, divisor, hn.2.ne'⟩
  have pos := prime.factorization_pos_of_dvd hn.2.ne' divisor
  have ltTwo : ¬ 2 ≤ n.factorization p := by
    intro h
    have hmem := (hS p).mpr ⟨prime, odd, (prime.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩
    exact (not_le_of_gt small) (sparse_min hcard hbig hweight hmem)
  exact unique p mem mod3 (by clear * - pos ltTwo; omega)

private theorem lift_factor {n b d p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hb : b ∈ n.primeFactors) (cop : p.Coprime 2)
    (hbase : p ∣ 1 + b ^ d) (index : n.factorization b % (2 * d) = d) : p ∣ n :=
  dvd_of_dvd_two_mul cop
    (dvd_two_mul_of_src hn hb (hbase.trans (one_add_pow_dvd_of_odd_mul index)))

/-- For the factor 6700417 of the fifth Fermat number, four dyadic layers force small primes. -/
theorem fermat_factor_layers {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (small_eq : ∀ p : ℕ, p.Prime → p ≠ 2 → p % 3 = 2 → p < 279 → p ∣ n → p = q)
    (hq113 : q < 113) (hq9 : q % 9 ≠ 8) (hb : 6700417 ∣ n) :
    (q ≠ 5 → n.factorization 6700417 % 4 ≠ 2) ∧
    n.factorization 6700417 % 8 ≠ 4 ∧
    n.factorization 6700417 % 16 ≠ 8 ∧
    n.factorization 6700417 % 256 ≠ 128 := by
  have hmem : 6700417 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by norm_num, hb, hn.2.ne'⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro neq index
    have div := lift_factor hn hmem (by decide : Nat.Coprime 5 2) (by decide : 5 ∣ 1 + 6700417 ^ 2) index
    exact neq ((small_eq 5 (by norm_num) (by decide) (by decide) (by decide) div).symm)
  · intro index
    have div := lift_factor hn hmem (by decide : Nat.Coprime 89 2) (by decide : 89 ∣ 1 + 6700417 ^ 4) index
    rw [← small_eq 89 (by norm_num) (by decide) (by decide) (by decide) div] at hq9
    exact hq9 (by decide)
  · intro index
    have div := lift_factor hn hmem (by decide : Nat.Coprime 17 2) (by decide : 17 ∣ 1 + 6700417 ^ 8) index
    rw [← small_eq 17 (by norm_num) (by decide) (by decide) (by decide) div] at hq9
    exact hq9 (by decide)
  · intro index
    have div := lift_factor hn hmem (by decide : Nat.Coprime 257 2)
      (by decide +kernel : 257 ∣ 1 + 6700417 ^ 128) index
    rw [← small_eq 257 (by norm_num) (by decide) (by decide) (by decide) div] at hq113
    exact (by decide : ¬ 257 < 113) hq113

theorem small_source_bound {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hcard : 2 ≤ S.card) (hbig : ∀ z ∈ S, S.card + 3 ≤ z)
    (hweight : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 56 / 55)
    (unique : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 1 → p = q)
    (source : ∃ w ∈ n.primeFactors, w ≠ 2 ∧ w ∉ S ∧ 3 ∣ w + 1 ∧ w < 113) : q < 113 := by
  obtain ⟨w, hw, w2, _, w3, ws⟩ := source
  have eq := small_factor_eq hn hS hcard hbig hweight unique (Nat.prime_of_mem_primeFactors hw)
    w2 (by omega) (by omega) (Nat.dvd_of_mem_primeFactors hw)
  exact eq ▸ ws

/-- An odd exponent forces 3350209. Without 5, its exponent is even and it is repeated. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    (∀ z ∈ S, S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 56 / 55 →
    (∃ w ∈ n.primeFactors, w ≠ 2 ∧ w ∉ S ∧ 3 ∣ w + 1 ∧ w < 113) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (q ∣ 2 ^ padicValNat 2 n + 1 → ¬ q ∣ padicValNat 2 n) ∧
      (641 = q ∨ 641 ∈ S) ∧ (n.primeFactors.card % 2 = 1 → 641 ∈ S)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 72 = 35 ∨ r % 72 = 53) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    padicValNat 2 n % 64 = 32 → 6700417 ∣ n →
    n.factorization 6700417 % 2 = 1 → 3350209 ∣ n →
    (¬ 5 ∣ n → 3350209 ∈ S ∧ n.factorization 3350209 % 2 = 0) →
    padicValNat 2 n ≤ A

/-- At dyadic height one the quadratic component forces 5 and another explicit divisor. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    (∀ z ∈ S, S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 56 / 55 →
    (∃ w ∈ n.primeFactors, w ≠ 2 ∧ w ∉ S ∧ 3 ∣ w + 1 ∧ w < 113) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (q ∣ 2 ^ padicValNat 2 n + 1 → ¬ q ∣ padicValNat 2 n) ∧
      (641 = q ∨ 641 ∈ S) ∧ (n.primeFactors.card % 2 = 1 → 641 ∈ S)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 72 = 35 ∨ r % 72 = 53) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    padicValNat 2 n % 64 = 32 → 6700417 ∣ n →
    n.factorization 6700417 % 4 = 2 → 5 ∣ n → 4489558797389 ∣ n →
    padicValNat 2 n ≤ A

/-- The remaining even exponents are multiples of sixteen and avoid dyadic height seven. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    (∀ z ∈ S, S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 56 / 55 →
    (∃ w ∈ n.primeFactors, w ≠ 2 ∧ w ∉ S ∧ 3 ∣ w + 1 ∧ w < 113) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (q ∣ 2 ^ padicValNat 2 n + 1 → ¬ q ∣ padicValNat 2 n) ∧
      (641 = q ∨ 641 ∈ S) ∧ (n.primeFactors.card % 2 = 1 → 641 ∈ S)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 72 = 35 ∨ r % 72 = 53) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    padicValNat 2 n % 64 = 32 → 6700417 ∣ n →
    16 ∣ n.factorization 6700417 → n.factorization 6700417 % 256 ≠ 128 →
    padicValNat 2 n ≤ A

section

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H4_R1_H2_R1.H3 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max A (max B C), ?_⟩
  intro n hn S hS hc hbig hw witness factor3 even2 data supplier euler mod72 a64 div670
  obtain ⟨q, _, _, hq9, _, unique, _⟩ := id data
  have q113 := small_source_bound hn hS hc hbig hw unique witness
  have small := fun p pr odd m lt div => small_factor_eq hn hS hc hbig hw unique
    (p := p) pr odd m lt div
  obtain ⟨_, excl8, excl16, excl256⟩ := fermat_factor_layers hn small q113 hq9 div670
  have m670 : 6700417 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by norm_num, div670, hn.2.ne'⟩
  by_cases odd : n.factorization 6700417 % 2 = 1
  · have div335 := lift_factor hn m670 (by decide : Nat.Coprime 3350209 2)
      (by decide : 3350209 ∣ 1 + 6700417 ^ 1) odd
    have rest (no5 : ¬ 5 ∣ n) : 3350209 ∈ S ∧ n.factorization 3350209 % 2 = 0 := by
      have prime : Nat.Prime 3350209 := by norm_num
      have m335 : 3350209 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨prime, div335, hn.2.ne'⟩
      have notOdd : n.factorization 3350209 % 2 ≠ 1 := fun h =>
        no5 (lift_factor hn m335 (by decide : Nat.Coprime 5 2)
          (by decide : 5 ∣ 1 + 3350209 ^ 1) h)
      have ep := prime.factorization_pos_of_dvd hn.2.ne' div335
      refine ⟨(hS 3350209).mpr ⟨prime, by decide, (prime.pow_dvd_iff_le_factorization hn.2.ne').mpr
        (by clear * - notOdd ep; omega)⟩, by clear * - notOdd; omega⟩
    exact (hA n hn S hS hc hbig hw witness factor3 even2 data supplier euler mod72 a64 div670
      odd div335 rest).trans (le_max_left _ _)
  · by_cases heightOne : n.factorization 6700417 % 4 = 2
    · have div5 := lift_factor hn m670 (by decide : Nat.Coprime 5 2)
        (by decide : 5 ∣ 1 + 6700417 ^ 2) heightOne
      have extra := lift_factor hn m670 (by decide : Nat.Coprime 4489558797389 2)
        (by decide +kernel : 4489558797389 ∣ 1 + 6700417 ^ 2) heightOne
      exact (hB n hn S hS hc hbig hw witness factor3 even2 data supplier euler mod72 a64 div670
        heightOne div5 extra).trans ((le_max_left B C).trans (le_max_right A _))
    · have high : 16 ∣ n.factorization 6700417 := by
        apply Nat.dvd_of_mod_eq_zero
        clear * - odd heightOne excl8 excl16
        omega
      exact (hC n hn S hS hc hbig hw witness factor3 even2 data supplier euler mod72 a64 div670
        high excl256).trans ((le_max_right B C).trans (le_max_right A _))

end

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H4_R1_H2_R1_H3_R3
