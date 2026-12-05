import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1

/-! Prime divisors forced by the 2-adic valuation of the exponent of 2749. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H1.R1.H2.R1.H2
-- Credit: @proxical

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src fact_pos)

private theorem forced_divisor {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2749 : 2749 ∈ n.primeFactors) (hr : r.Coprime 2)
    (hd : r ∣ 1 + 2749 ^ n.factorization 2749) : r ∣ n :=
  dvd_of_dvd_two_mul hr (dvd_two_mul_of_src hn h2749 hd)

private theorem divisor_at_large_exponent {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2749 : 2749 ∈ n.primeFactors) (h8 : 8 ∣ n.factorization 2749) :
    ∃ k m r : ℕ, 3 ≤ k ∧ Odd m ∧ n.factorization 2749 = 2 ^ k * m ∧
      r.Prime ∧ r ∣ n ∧ r ∣ 1 + 2749 ^ (2 ^ k) ∧ 2 ^ (k + 1) ∣ r - 1 := by
  obtain ⟨k, m, hm, he⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt (fact_pos h2749))
  have hk : 3 ≤ k := by
    by_contra h
    have hlt : k < 3 := by omega
    interval_cases k <;> norm_num at he <;> have hm' := Nat.odd_iff.mp hm <;> omega
  let d := 2 ^ k
  have hd : 0 < d := pow_pos (by decide) _
  have hmod : (1 + 2749 ^ d : ℕ) % 4 = 2 := by
    rw [Nat.add_mod, Nat.pow_mod]
    norm_num
  have hbig : 2 < (1 + 2749 ^ d : ℕ) := by
    have hle : (2749 : ℕ) ≤ 2749 ^ d := by
      simpa using (pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2749) (show 1 ≤ d by omega))
    omega
  let b := (1 + 2749 ^ d) / 2
  have hb : 2 * b = 1 + 2749 ^ d := by dsimp [b]; omega
  have hb2 : ¬ 2 ∣ b := by omega
  have hb1 : b ≠ 1 := by omega
  obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hb1
  have hr2 : r ≠ 2 := fun h => hb2 (h ▸ hrd)
  have hbase : r ∣ 1 + 2749 ^ d := hb ▸ dvd_mul_of_dvd_right hrd 2
  have hadd : 1 + 2749 ^ d ∣ 1 + 2749 ^ n.factorization 2749 := by
    simpa [he, ← pow_mul] using (hm.nat_add_dvd_pow_add_pow (x := 1) (y := 2749 ^ d))
  let _ : Fact r.Prime := ⟨hr⟩
  have hcast := (ZMod.natCast_eq_zero_iff _ _).mpr (show r ∣ 1 + 2749 ^ d from hbase)
  push_cast at hcast
  have hminus : (2749 : ZMod r) ^ d = -1 := by linear_combination hcast
  have htwo : (2 : ZMod r) ≠ 0 := by
    intro h
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 r).mp (by exact_mod_cast h)))
  have hne : (2749 : ZMod r) ^ d ≠ 1 := by
    rw [hminus]
    intro h
    apply htwo
    linear_combination -h
  have hone : (2749 : ZMod r) ^ (2 ^ (k + 1)) = 1 := by
    rw [pow_succ (2 : ℕ) k, pow_mul]
    change ((2749 : ZMod r) ^ d) ^ 2 = 1
    rw [hminus]
    simp
  have hord : orderOf (2749 : ZMod r) = 2 ^ (k + 1) :=
    orderOf_eq_prime_pow (p := 2) hne hone
  have hnonzero : (2749 : ZMod r) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by positivity : 2 ^ (k + 1) ≠ (0 : ℕ))] at hone
    exact zero_ne_one hone
  exact ⟨k, m, r, hk, hm, he, hr, forced_divisor hn h2749 (cop2 hr hr2)
    (hbase.trans hadd), hbase, hord ▸ ZMod.orderOf_dvd_card_sub_one hnonzero⟩

/-- Odd exponent: the 2749 component supplies both 11 and three factors of 5. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let v := n.factorization
    let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 130 ≤ a →
    (∀ p ∈ n.primeFactors, p ≠ 2 → v p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → v q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ a + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ v q) →
    a % 20 = 10 → 5 ∈ S → 41 ∈ S →
    a % 820 ≠ 410 →
    41 ∣ 1 + 5 ^ v 5 → v 5 % 20 = 10 →
    13 ∣ n → 9161 ∈ S →
    ¬9161 ∣ v 5 → a % 4580 = 2290 → 2749 ∣ n → 5523481 ∣ n →
    v 2749 % 2 = 1 → 11 ∈ S → 125 ∣ 1 + 2749 ^ v 2749 →
    a ≤ A

/-- Exponent twice an odd number: the quadratic component supplies two further primes. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let v := n.factorization
    let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 130 ≤ a →
    (∀ p ∈ n.primeFactors, p ≠ 2 → v p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → v q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ a + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ v q) →
    a % 20 = 10 → 5 ∈ S → 41 ∈ S →
    a % 820 ≠ 410 →
    41 ∣ 1 + 5 ^ v 5 → v 5 % 20 = 10 →
    13 ∣ n → 9161 ∈ S →
    ¬9161 ∣ v 5 → a % 4580 = 2290 → 2749 ∣ n → 5523481 ∣ n →
    v 2749 % 4 = 2 → 1093 ∣ n → 3457 ∣ n →
    a ≤ A

/-- Exponent four times an odd number: the quartic component supplies two further divisors. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let v := n.factorization
    let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 130 ≤ a →
    (∀ p ∈ n.primeFactors, p ≠ 2 → v p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → v q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ a + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ v q) →
    a % 20 = 10 → 5 ∈ S → 41 ∈ S →
    a % 820 ≠ 410 →
    41 ∣ 1 + 5 ^ v 5 → v 5 % 20 = 10 →
    13 ∣ n → 9161 ∈ S →
    ¬9161 ∣ v 5 → a % 4580 = 2290 → 2749 ∣ n → 5523481 ∣ n →
    v 2749 % 8 = 4 → 97 ∣ n → 294372495433 ∣ n →
    a ≤ A

/-- Higher 2-adic valuation: an odd prime divisor has the prescribed multiplicative order. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let v := n.factorization
    let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 130 ≤ a →
    (∀ p ∈ n.primeFactors, p ≠ 2 → v p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → v q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ a + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ v q) →
    a % 20 = 10 → 5 ∈ S → 41 ∈ S →
    a % 820 ≠ 410 →
    41 ∣ 1 + 5 ^ v 5 → v 5 % 20 = 10 →
    13 ∣ n → 9161 ∈ S →
    ¬9161 ∣ v 5 → a % 4580 = 2290 → 2749 ∣ n → 5523481 ∣ n →
    8 ∣ v 2749 →
    (∃ k m r : ℕ, 3 ≤ k ∧ Odd m ∧ v 2749 = 2 ^ k * m ∧
      r.Prime ∧ r ∣ n ∧ r ∣ 1 + 2749 ^ (2 ^ k) ∧ 2 ^ (k + 1) ∣ r - 1) →
    a ≤ A

private theorem two_le_of_positive_even {e : ℕ} (hpos : 1 ≤ e) (heven : e % 2 = 0) :
    2 ≤ e := by omega

private theorem eight_dvd_of_remainders {e : ℕ} (hodd : e % 2 ≠ 1)
    (h2 : e % 4 ≠ 2) (h4 : e % 8 ≠ 4) : 8 ∣ e := by omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩ ⟨D, hD⟩
  refine ⟨max (max A B) (max C D), ?_⟩
  intro n _ _ hn S hS hc hbad h3 ha hs hpar hseed hcard hsource h20 h5 h41 h820
    h41source h5exp h13 h9161 h5low h4580 hd2749 hd5523481 _
  have hp2749 : 2749 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by norm_num, hd2749, hn.2.ne'⟩
  by_cases hodd : n.factorization 2749 % 2 = 1
  · have hoddBlock : 1 + 2749 ^ 1 ∣ 1 + 2749 ^ n.factorization 2749 :=
      one_add_pow_dvd_of_odd_mul (z := 2749) (e0 := 1) hodd
    have hd11 := forced_divisor hn hp2749 (by decide : Nat.Coprime 11 2)
      ((by decide : 11 ∣ 1 + 2749 ^ 1).trans hoddBlock)
    have hp11 : 11 ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by decide, hd11, hn.2.ne'⟩
    have h11 : 11 ∈ S := by
      have hpos := fact_pos hp11
      have heven := hpar 11 hp11 (by decide)
      exact (hS 11).mpr ⟨by decide, by decide,
        ((by decide : Nat.Prime 11).pow_dvd_iff_le_factorization hn.2.ne').mpr (two_le_of_positive_even hpos heven)⟩
    exact (hA n hn S hS hc hbad h3 ha hs hpar hseed hcard hsource h20 h5 h41 h820
      h41source h5exp h13 h9161 h5low h4580 hd2749 hd5523481 hodd h11
      ((by decide : 125 ∣ 1 + 2749 ^ 1).trans hoddBlock)).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  by_cases h2mod : n.factorization 2749 % 4 = 2
  · have hd := one_add_pow_dvd_of_odd_mul (z := 2749) (e0 := 2) h2mod
    have hd1093 := forced_divisor hn hp2749 (by decide : Nat.Coprime 1093 2)
      ((by decide : 1093 ∣ 1 + 2749 ^ 2).trans hd)
    have hd3457 := forced_divisor hn hp2749 (by decide : Nat.Coprime 3457 2)
      ((by decide : 3457 ∣ 1 + 2749 ^ 2).trans hd)
    exact (hB n hn S hS hc hbad h3 ha hs hpar hseed hcard hsource h20 h5 h41 h820
      h41source h5exp h13 h9161 h5low h4580 hd2749 hd5523481 h2mod hd1093 hd3457).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  by_cases h4mod : n.factorization 2749 % 8 = 4
  · have hd := one_add_pow_dvd_of_odd_mul (z := 2749) (e0 := 4) h4mod
    have hd97 := forced_divisor hn hp2749 (by decide : Nat.Coprime 97 2)
      ((by decide : 97 ∣ 1 + 2749 ^ 4).trans hd)
    have hdlarge := forced_divisor hn hp2749 (by norm_num : Nat.Coprime 294372495433 2)
      ((by norm_num : 294372495433 ∣ 1 + 2749 ^ 4).trans hd)
    exact (hC n hn S hS hc hbad h3 ha hs hpar hseed hcard hsource h20 h5 h41 h820
      h41source h5exp h13 h9161 h5low h4580 hd2749 hd5523481 h4mod hd97 hdlarge).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have h8 := eight_dvd_of_remainders hodd h2mod h4mod
  exact (hD n hn S hS hc hbad h3 ha hs hpar hseed hcard hsource h20 h5 h41 h820
    h41source h5exp h13 h9161 h5low h4580 hd2749 hd5523481 h8
    (divisor_at_large_exponent hn hp2749 h8)).trans
    ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
