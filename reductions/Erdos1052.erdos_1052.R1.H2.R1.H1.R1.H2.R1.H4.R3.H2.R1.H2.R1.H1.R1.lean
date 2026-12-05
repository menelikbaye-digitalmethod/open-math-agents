import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R1_H2_R1
/-!
The level-9 and level-10 cases for the exponent of 17 each exclude several
odd divisors. The case of valuation 18 admits five additional exclusions.
Each modular certificate forces a second simple prime whose successor is
divisible by 3.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R1.H2.R1.H1.R1
-- Credit: @Max-Henning-Junghans
-- The modulus-3 prime divisor argument comes from the proof of R1.H1.
-- PR #42756 established the valuation-8 exclusion. Several low-valuation
-- divisors and the binary certificate method also appear in related branches.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R1_H2_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one one_add_pow_dvd_of_odd_mul prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

/-- The divisor forces a second simple prime supplying 3, which 5 already supplies. -/
private theorem exclude_residue {n d q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) (h5 : 5 ∣ n)
    (hq2 : ¬ 2 ∣ q) (hq5 : ¬ 5 ∣ q) (hq3 : q % 3 = 2) (hqd : q ∣ 1 + 17 ^ d) :
    n.factorization 17 % (2 * d) ≠ d := by
  intro he
  obtain ⟨p, hp, hpq, hp3⟩ := exists_prime_mod3 q hq3
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hq2 hpq
  have hp5 : p ≠ 5 := by
    rintro rfl
    exact hq5 hpq
  have hp17 : p ≠ 17 := by
    intro h
    subst p
    have hd := hpq.trans hqd
    by_cases hd0 : d = 0
    · subst d
      norm_num at hd
    · have hpow : 17 ∣ (17 : ℕ) ^ d := dvd_pow_self 17 hd0
      have hOne : 17 ∣ (1 : ℕ) := by
        simpa only [Nat.add_sub_cancel] using Nat.dvd_sub hd hpow
      norm_num at hOne
  obtain ⟨h17, hs⟩ := simple_of_unique_repeated hn.2.ne' hu
  have h17pf := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 17), h17, hn.2.ne'⟩
  obtain ⟨hP, balance⟩ := kernel_balance_one hn h17pf (by decide) hs
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({17} : Finset ℕ))
  obtain ⟨_, _, unique, _, _, _, seed, _⟩ := facts hP
    (prime_dvd_prime_pow (e := n.factorization 17) (by decide : Nat.Prime 17)) balance
  have h5P : 5 ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨by decide, h5, hn.2.ne'⟩⟩,
      by decide⟩
  have hpP : p ∈ P := seed p hp hp2 (by simpa using hp17)
    ((hpq.trans hqd).trans (one_add_pow_dvd_of_odd_mul he))
  have hpSupply : 3 ∣ p + 1 := by omega
  exact hp5 (unique 3 (by decide) (by decide) (by decide) p hpP 5 h5P hpSupply (by decide))

private theorem exclude_odd_divisor {e b s : ℕ} (hb : 0 < b) (hk : e % (2 * b) = b)
    (hexclude : e % (2 * (b * s)) ≠ b * s) : ¬ s ∣ e / b := by
  rintro ⟨m, hm⟩
  have hbdiv : b ∣ e := by
    have h := Nat.div_add_mod e (2 * b)
    rw [hk] at h
    exact ⟨2 * (e / (2 * b)) + 1, by linear_combination -h⟩
  have he : e = b * (s * m) := by
    rw [← hm]
    exact (Nat.mul_div_cancel' hbdiv).symm
  have hmod : (s * m) % 2 = 1 := by
    rw [he, mul_comm 2 b, Nat.mul_mod_mul_left] at hk
    exact Nat.eq_of_mul_eq_mul_left hb (hk.trans (Nat.mul_one b).symm)
  have hmOdd : m % 2 = 1 := by
    rw [Nat.mul_mod] at hmod
    by_contra h
    have hmEven : m % 2 = 0 := by omega
    simp [hmEven] at hmod
  apply hexclude
  rw [he, ← mul_assoc, mul_comm 2 (b * s), Nat.mul_mod_mul_left, hmOdd, mul_one]

/-- Check the residue with binary modular exponentiation. -/
private theorem checked_mod {d q : ℕ} (h : 1 + npowBinRecAuto d (17 : ZMod q) = 0) :
    q ∣ 1 + 17 ^ d := by
  apply (ZMod.natCast_eq_zero_iff ..).mp
  push_cast
  have power (k : ℕ) : (17 : ZMod q) ^ k = npowBinRecAuto k (17 : ZMod q) := by
    induction k with
    | zero => exact (pow_zero _).trans (npowBinRec_zero _).symm
    | succ k ih => simp only [pow_succ, npowBinRecAuto, npowBinRec_succ, ih]
  rw [power]
  exact h

private theorem forbidden_512 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) (h5 : 5 ∣ n)
    (hlevel : n.factorization 17 % 1024 = 512) :
    ∀ s ∈ ({13, 43, 53, 79} : Finset ℕ), ¬ s ∣ n.factorization 17 / 512 := by
  intro s hs
  apply exclude_odd_divisor (by decide) hlevel
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact exclude_residue (q := 1051649) hn hu h5 (by decide) (by decide) (by decide)
      (checked_mod (q := 1051649) (d := 512 * 13) (by decide +kernel))
  · exact exclude_residue (q := 176129) hn hu h5 (by decide) (by decide) (by decide)
      (checked_mod (q := 176129) (d := 512 * 43) (by decide +kernel))
  · exact exclude_residue (q := 7760897) hn hu h5 (by decide) (by decide) (by decide)
      (checked_mod (q := 7760897) (d := 512 * 53) (by decide +kernel))
  · exact exclude_residue (q := 80897) hn hu h5 (by decide) (by decide) (by decide)
      (checked_mod (q := 80897) (d := 512 * 79) (by decide +kernel))

private theorem forbidden_1024 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) (h5 : 5 ∣ n)
    (hlevel : n.factorization 17 % 2048 = 1024) :
    ∀ s ∈ ({7, 17, 29, 37, 41, 59} : Finset ℕ), ¬ s ∣ n.factorization 17 / 1024 := by
  intro s hs
  apply exclude_odd_divisor (by decide) hlevel
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact exclude_residue (q := 329729) hn hu h5 (by decide) (by decide) (by decide)
      (checked_mod (q := 329729) (d := 1024 * 7) (by decide +kernel))
  · exact exclude_residue (q := 557057) hn hu h5 (by decide) (by decide) (by decide)
      (checked_mod (q := 557057) (d := 1024 * 17) (by decide +kernel))
  · exact exclude_residue (q := 59393) hn hu h5 (by decide) (by decide) (by decide)
      (checked_mod (q := 59393) (d := 1024 * 29) (by decide +kernel))
  · exact exclude_residue (q := 151553) hn hu h5 (by decide) (by decide) (by decide)
      (checked_mod (q := 151553) (d := 1024 * 37) (by decide +kernel))
  · exact exclude_residue (q := 83969) hn hu h5 (by decide) (by decide) (by decide)
      (checked_mod (q := 83969) (d := 1024 * 41) (by decide +kernel))
  · exact exclude_residue (q := 120833) hn hu h5 (by decide) (by decide) (by decide)
      (checked_mod (q := 120833) (d := 1024 * 59) (by decide +kernel))


/-- The same obstruction applies to five odd divisors at valuation 18. -/
private theorem forbidden_262144 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) (h5 : 5 ∣ n)
    (hlevel : n.factorization 17 % 524288 = 262144) :
    ∀ s ∈ ({11, 31, 41, 67, 89} : Finset ℕ), ¬ s ∣ n.factorization 17 / 262144 := by
  intro s hs
  apply exclude_odd_divisor (by decide) hlevel
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact exclude_residue (q := 23068673) hn hu h5 (by decide) (by decide) (by decide)
      (checked_mod (q := 23068673) (d := 262144 * 11) (by decide +kernel))
  · exact exclude_residue (q := 763887617) hn hu h5 (by decide) (by decide) (by decide)
      (checked_mod (q := 763887617) (d := 262144 * 31) (by decide +kernel))
  · exact exclude_residue (q := 21495809) hn hu h5 (by decide) (by decide) (by decide)
      (checked_mod (q := 21495809) (d := 262144 * 41) (by decide +kernel))
  · exact exclude_residue (q := 70254593) hn hu h5 (by decide) (by decide) (by decide)
      (checked_mod (q := 70254593) (d := 262144 * 67) (by decide +kernel))
  · exact exclude_residue (q := 1306525697) hn hu h5 (by decide) (by decide) (by decide)
      (checked_mod (q := 1306525697) (d := 262144 * 89) (by decide +kernel))


/-- Bound the dyadic exponent when the exponent of 17 has valuation 9. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 7 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    padicValNat 2 n % 6 ≠ 3 → (z ≠ 11 → padicValNat 2 n % 10 ≠ 5) →
    (z ≠ 11 → z ≠ 43 → padicValNat 2 n % 14 ≠ 7) → (z % 3 = 1 → padicValNat 2 n % 6 ≠ 5) →
    padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    (z ≠ 17 → padicValNat 2 n % 8 ≠ 4) → (z ≠ 11 → z ≠ 43 → z ≠ 257 → padicValNat 2 n % 16 ≠ 8) →
    (z ≠ 743 → padicValNat 2 n % 4096 ≠ 2048) →
    (∀ r ∈ ({4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    5 ∣ n → (¬ 3 ∣ 1 + z ^ n.factorization z) →
    (padicValNat 2 n % 8 = 4 ∧ z = 17) →
    (∀ d ∈ ({76, 116, 164, 268, 284, 56, 296, 536} : Finset ℕ), padicValNat 2 n % (2*d) ≠ d) →
    256∣n.factorization z → ¬3∣padicValNat 2 n →
    (∀ d ∈ ({4096, 8192} : Finset ℕ), n.factorization z % (2*d) ≠ d) →
    (∀ d ∈ ({12, 20, 44, 52, 68, 124, 196, 236, 244, 316, 332, 412, 436, 452} : Finset ℕ), padicValNat 2 n % (2*d) ≠ d) →
    n.factorization z % 1024 = 512 →
    (∀ s ∈ ({13, 43, 53, 79} : Finset ℕ), ¬ s ∣ n.factorization z / 512) →
    padicValNat 2 n ≤ A

/-- Bound the dyadic exponent when the exponent of 17 has valuation 10. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 7 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    padicValNat 2 n % 6 ≠ 3 → (z ≠ 11 → padicValNat 2 n % 10 ≠ 5) →
    (z ≠ 11 → z ≠ 43 → padicValNat 2 n % 14 ≠ 7) → (z % 3 = 1 → padicValNat 2 n % 6 ≠ 5) →
    padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    (z ≠ 17 → padicValNat 2 n % 8 ≠ 4) → (z ≠ 11 → z ≠ 43 → z ≠ 257 → padicValNat 2 n % 16 ≠ 8) →
    (z ≠ 743 → padicValNat 2 n % 4096 ≠ 2048) →
    (∀ r ∈ ({4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    5 ∣ n → (¬ 3 ∣ 1 + z ^ n.factorization z) →
    (padicValNat 2 n % 8 = 4 ∧ z = 17) →
    (∀ d ∈ ({76, 116, 164, 268, 284, 56, 296, 536} : Finset ℕ), padicValNat 2 n % (2*d) ≠ d) →
    256∣n.factorization z → ¬3∣padicValNat 2 n →
    (∀ d ∈ ({4096, 8192} : Finset ℕ), n.factorization z % (2*d) ≠ d) →
    (∀ d ∈ ({12, 20, 44, 52, 68, 124, 196, 236, 244, 316, 332, 412, 436, 452} : Finset ℕ), padicValNat 2 n % (2*d) ≠ d) →
    n.factorization z % 2048 = 1024 →
    (∀ s ∈ ({7, 17, 29, 37, 41, 59} : Finset ℕ), ¬ s ∣ n.factorization z / 1024) →
    padicValNat 2 n ≤ A

/-- Bound the dyadic exponent when the exponent of 17 is divisible by 2048. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 7 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    padicValNat 2 n % 6 ≠ 3 → (z ≠ 11 → padicValNat 2 n % 10 ≠ 5) →
    (z ≠ 11 → z ≠ 43 → padicValNat 2 n % 14 ≠ 7) → (z % 3 = 1 → padicValNat 2 n % 6 ≠ 5) →
    padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    (z ≠ 17 → padicValNat 2 n % 8 ≠ 4) → (z ≠ 11 → z ≠ 43 → z ≠ 257 → padicValNat 2 n % 16 ≠ 8) →
    (z ≠ 743 → padicValNat 2 n % 4096 ≠ 2048) →
    (∀ r ∈ ({4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    5 ∣ n → (¬ 3 ∣ 1 + z ^ n.factorization z) →
    (padicValNat 2 n % 8 = 4 ∧ z = 17) →
    (∀ d ∈ ({76, 116, 164, 268, 284, 56, 296, 536} : Finset ℕ), padicValNat 2 n % (2*d) ≠ d) →
    256∣n.factorization z → ¬3∣padicValNat 2 n →
    (∀ d ∈ ({4096, 8192} : Finset ℕ), n.factorization z % (2*d) ≠ d) →
    (∀ d ∈ ({12, 20, 44, 52, 68, 124, 196, 236, 244, 316, 332, 412, 436, 452} : Finset ℕ), padicValNat 2 n % (2*d) ≠ d) →
    2048 ∣ n.factorization z →
    (n.factorization z % 524288 = 262144 →
      ∀ s ∈ ({11, 31, 41, 67, 89} : Finset ℕ), ¬ s ∣ n.factorization z / 262144) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R1_H2_R1.H1 := by
  rintro ⟨A₁, h₁⟩ ⟨A₂, h₂⟩ ⟨A₃, h₃⟩
  refine ⟨max A₁ (max A₂ A₃), ?_⟩
  intro n hn z hp hzlo hzhi hu hodd hseven h6 h10 h14 h6five h20 h28 h8 h16 h4096
    hdyadic h5 h3 hfixed hlarge h256 h3a hcores hsmall
  rcases hfixed with ⟨ha, rfl⟩
  have he8 := exclude_residue (d := 256) (q := 416420137483480695801857) hn hu h5
    (by decide) (by decide) (by decide) (checked_mod (q := 416420137483480695801857) (d := 256) (by decide +kernel))
  have he9 : 512 ∣ n.factorization 17 := by omega
  by_cases h9 : n.factorization 17 % 1024 = 512
  · exact (h₁ n hn 17 hp hzlo hzhi hu hodd hseven h6 h10 h14 h6five h20 h28 h8 h16 h4096
      hdyadic h5 h3 ⟨ha, rfl⟩ hlarge h256 h3a hcores hsmall h9
      (forbidden_512 hn hu h5 h9)).trans (le_max_left _ _)
  have he10 : 1024 ∣ n.factorization 17 := by omega
  by_cases h10level : n.factorization 17 % 2048 = 1024
  · exact (h₂ n hn 17 hp hzlo hzhi hu hodd hseven h6 h10 h14 h6five h20 h28 h8 h16 h4096
      hdyadic h5 h3 ⟨ha, rfl⟩ hlarge h256 h3a hcores hsmall h10level
      (forbidden_1024 hn hu h5 h10level)).trans ((le_max_left _ _).trans (le_max_right _ _))
  have he11 : 2048 ∣ n.factorization 17 := by omega
  exact (h₃ n hn 17 hp hzlo hzhi hu hodd hseven h6 h10 h14 h6five h20 h28 h8 h16 h4096
    hdyadic h5 h3 ⟨ha, rfl⟩ hlarge h256 h3a hcores hsmall he11 (forbidden_262144 hn hu h5)).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R1_H2_R1_H1_R1
