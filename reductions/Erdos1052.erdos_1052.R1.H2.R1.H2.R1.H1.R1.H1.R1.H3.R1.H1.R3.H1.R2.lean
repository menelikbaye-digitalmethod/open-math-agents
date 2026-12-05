import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3

/-!
# Cyclotomic divisor sieve on `2 ^ v₂(n) + 1` for the 65537-repeated 8191-simple branch

Since `n` is unitary perfect with `v₂(n) % 32 = 16` and `48 ≤ v₂(n)`, the odd factor
`2 ^ v₂(n) + 1` divides `n`. Whenever an odd `d` divides `v₂(n)`, `2 ^ (16 * d) + 1` divides
`2 ^ v₂(n) + 1` and hence divides `n`:
- `d = 3` forces `193 ∣ 2 ^ 48 + 1 ∣ n`, contradicting the allowed prime list below 1899.
- `d = 7` forces `449 ∣ 2 ^ 112 + 1 ∣ n`, contradicting the allowed prime list below 1899.

Thus `¬ 3 ∣ v₂(n)` and `¬ 7 ∣ v₂(n)` unconditionally, upgrading `48 ≤ v₂(n)` to `80 ≤ v₂(n)`.
Splitting on `5 ∣ v₂(n)`:
- `H1`: `5 ∣ v₂(n)` forces `414721 ∣ 2 ^ 80 + 1 ∣ n` alongside `¬ 3 ∣ v₂(n)`, `¬ 7 ∣ v₂(n)`,
  and `80 ≤ v₂(n)`.
- `H2`: `¬ 5 ∣ v₂(n)` excludes `v₂(n) ∈ {48, 80, 112, 144}`, upgrading the lower bound to
  `176 ≤ v₂(n)` alongside `¬ 3 ∣ v₂(n)`, `¬ 5 ∣ v₂(n)`, and `¬ 7 ∣ v₂(n)`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3_H1_R2

/-- For a unitary perfect number with positive 2-adic valuation, `2 ^ v₂(n) + 1` divides `n`. -/
lemma two_pow_add_one_dvd {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < padicValNat 2 n) : 2 ^ padicValNat 2 n + 1 ∣ n := by
  have hn0 : n ≠ 0 := h.2.ne'
  have h2dvd : 2 ∣ n := by
    by_contra hnd
    have hz : padicValNat 2 n = 0 := padicValNat.eq_zero_of_not_dvd hnd
    omega
  have h2m : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have hd : 1 + 2 ^ n.factorization 2 ∣ 2 * n :=
    (Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2m).trans
      (Dvd.intro 1 (by rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h, mul_one]))
  rw [Nat.factorization_def n Nat.prime_two, add_comm 1] at hd
  have ho : Odd (2 ^ padicValNat 2 n + 1) :=
    ((by decide : Even (2 : ℕ)).pow_of_ne_zero (by omega)).add_one
  have hc : Nat.Coprime (2 ^ padicValNat 2 n + 1) 2 :=
    ((Nat.prime_two.coprime_iff_not_dvd).mpr
      (fun he => Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr he))).symm
  exact hc.dvd_of_dvd_mul_left hd

/-- If `a % 32 = 16` and an odd `d` divides `a`, then `2 ^ (16 * d) + 1` divides `2 ^ a + 1`. -/
lemma cyclotomic_dvd_of_odd_dvd {a d : ℕ} (hres : a % 32 = 16) (hd_odd : Odd d) (hd : d ∣ a) :
    2 ^ (16 * d) + 1 ∣ 2 ^ a + 1 := by
  have h16 : 16 ∣ a := ⟨a / 16, by omega⟩
  have hcop2 : Nat.Coprime 2 d :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (fun he => Nat.not_even_iff_odd.mpr hd_odd (even_iff_two_dvd.mpr he))
  have hcop16 : Nat.Coprime 16 d := by
    simpa only [show (16 : ℕ) = 2 ^ 4 by decide] using hcop2.pow_left 4
  obtain ⟨m, hm⟩ := hcop16.mul_dvd_of_dvd_of_dvd h16 hd
  have hm_odd : Odd m := by
    rcases Nat.even_or_odd m with hE | hO
    · obtain ⟨l, hl⟩ := even_iff_two_dvd.mp hE
      have h32 : 32 ∣ a := ⟨d * l, by rw [hm, hl]; ring⟩
      have hmod := Nat.mod_eq_zero_of_dvd h32
      omega
    · exact hO
  have hEq : (2 ^ (16 * d)) ^ m = 2 ^ a := by
    rw [← pow_mul, ← hm]
  have hs := Odd.nat_add_dvd_pow_add_pow (2 ^ (16 * d)) 1 hm_odd
  rw [hEq, one_pow] at hs
  exact hs

/-- Branch 1: `5 ∣ padicValNat 2 n`, forcing `414721 ∣ n` alongside `¬ 3 ∣ v₂(n)`, `¬ 7 ∣ v₂(n)`,
and `80 ≤ v₂(n)`. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 80 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    (¬43 ∣ padicValNat 2 n) →
    (S.card = 2 → ∀ z ∈ S,z ≠ 65537 → z<8050 ∧ (z%3 = 2 → z<4340)) →
    (8191 ∣ n ∧ ¬8191^2 ∣ n) → S.card ≤ 10 →
    (¬(7927 ∣ n ∧ ¬7927^2 ∣ n) → S.card ≤ 7) →
    (¬ 3 ∣ padicValNat 2 n) → (¬ 7 ∣ padicValNat 2 n) →
    5 ∣ padicValNat 2 n → 414721 ∣ n →
    padicValNat 2 n ≤ A

/-- Branch 2: `¬ 5 ∣ padicValNat 2 n`, upgrading the lower bound to `176 ≤ v₂(n)` alongside
`¬ 3 ∣ v₂(n)`, `¬ 5 ∣ v₂(n)`, and `¬ 7 ∣ v₂(n)`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 176 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    (¬43 ∣ padicValNat 2 n) →
    (S.card = 2 → ∀ z ∈ S,z ≠ 65537 → z<8050 ∧ (z%3 = 2 → z<4340)) →
    (8191 ∣ n ∧ ¬8191^2 ∣ n) → S.card ≤ 10 →
    (¬(7927 ∣ n ∧ ¬7927^2 ∣ n) → S.card ≤ 7) →
    (¬ 3 ∣ padicValNat 2 n) → (¬ 5 ∣ padicValNat 2 n) → (¬ 7 ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A

lemma dvd_193_two_pow_48_add_one : 193 ∣ 2 ^ (16 * 3) + 1 := by
  have h16 : (2 : ℕ) ^ 16 ≡ 109 [MOD 193] := by norm_num [Nat.ModEq]
  have h48 : (2 : ℕ) ^ (16 * 3) ≡ 192 [MOD 193] := by
    rw [pow_mul]
    exact (h16.pow 3).trans (by norm_num [Nat.ModEq])
  exact Nat.dvd_iff_mod_eq_zero.mpr (h48.add_right 1)

lemma dvd_449_two_pow_112_add_one : 449 ∣ 2 ^ (16 * 7) + 1 := by
  have h16 : (2 : ℕ) ^ 16 ≡ 431 [MOD 449] := by norm_num [Nat.ModEq]
  have h32 : (2 : ℕ) ^ 32 ≡ 324 [MOD 449] := by
    rw [show (32 : ℕ) = 16 * 2 by rfl, pow_mul]
    exact (h16.pow 2).trans (by norm_num [Nat.ModEq])
  have h64 : (2 : ℕ) ^ 64 ≡ 359 [MOD 449] := by
    rw [show (64 : ℕ) = 32 * 2 by rfl, pow_mul]
    exact (h32.pow 2).trans (by norm_num [Nat.ModEq])
  have h112 : (2 : ℕ) ^ (16 * 7) ≡ 448 [MOD 449] := by
    rw [show (16 * 7 : ℕ) = 16 + 32 + 64 by rfl, pow_add, pow_add]
    exact ((h16.mul h32).mul h64).trans (by norm_num [Nat.ModEq])
  exact Nat.dvd_iff_mod_eq_zero.mpr (h112.add_right 1)

lemma dvd_414721_two_pow_80_add_one : 414721 ∣ 2 ^ (16 * 5) + 1 := by
  have h16 : (2 : ℕ) ^ 16 ≡ 65536 [MOD 414721] := by norm_num [Nat.ModEq]
  have h32 : (2 : ℕ) ^ 32 ≡ 116620 [MOD 414721] := by
    rw [show (32 : ℕ) = 16 * 2 by rfl, pow_mul]
    exact (h16.pow 2).trans (by norm_num [Nat.ModEq])
  have h64 : (2 : ℕ) ^ 64 ≡ 278647 [MOD 414721] := by
    rw [show (64 : ℕ) = 32 * 2 by rfl, pow_mul]
    exact (h32.pow 2).trans (by norm_num [Nat.ModEq])
  have h80 : (2 : ℕ) ^ (16 * 5) ≡ 414720 [MOD 414721] := by
    rw [show (16 * 5 : ℕ) = 16 + 64 by rfl, pow_add]
    exact (h16.mul h64).trans (by norm_num [Nat.ModEq])
  exact Nat.dvd_iff_mod_eq_zero.mpr (h80.add_right 1)

lemma eighty_le_of_mod32 {a : ℕ} (ha : 48 ≤ a) (hres : a % 32 = 16) (hno3 : ¬ 3 ∣ a) :
    80 ≤ a := by
  have hne48 : a ≠ 48 := fun heq => hno3 (by rw [heq]; decide)
  omega

lemma one_seventy_six_le_of_mod32 {a : ℕ} (ha : 80 ≤ a) (hres : a % 32 = 16)
    (hno3 : ¬ 3 ∣ a) (hno5 : ¬ 5 ∣ a) (hno7 : ¬ 7 ∣ a) : 176 ≤ a := by
  have hne80 : a ≠ 80 := fun heq => hno5 (by rw [heq]; decide)
  have hne112 : a ≠ 112 := fun heq => hno7 (by rw [heq]; decide)
  have hne144 : a ≠ 144 := fun heq => hno3 (by rw [heq]; decide)
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3.H1 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n h sq S hS adm prod h4 h3 h5 h7 h19 univ h16 h64 h31 sm h223 h991 h1783 ha
    thick card res ferm no43 pair h8191 k10 k7
  have hseed : 2 ^ padicValNat 2 n + 1 ∣ n :=
    two_pow_add_one_dvd h (lt_of_lt_of_le (by decide : 0 < 48) ha)
  have hno3 : ¬ 3 ∣ padicValNat 2 n := by
    intro h3a
    have h48 : 2 ^ (16 * 3) + 1 ∣ n :=
      (cyclotomic_dvd_of_odd_dvd res (by decide : Odd 3) h3a).trans hseed
    have h193 : 193 ∣ n := dvd_193_two_pow_48_add_one.trans h48
    have hmem := sm 193 (by norm_num) h193 (by decide)
    norm_num at hmem
  have hno7 : ¬ 7 ∣ padicValNat 2 n := by
    intro h7a
    have h112 : 2 ^ (16 * 7) + 1 ∣ n :=
      (cyclotomic_dvd_of_odd_dvd res (by decide : Odd 7) h7a).trans hseed
    have h449 : 449 ∣ n := dvd_449_two_pow_112_add_one.trans h112
    have hmem := sm 449 (by norm_num) h449 (by decide)
    norm_num at hmem
  have ha80 : 80 ≤ padicValNat 2 n := eighty_le_of_mod32 ha res hno3
  by_cases h5a : 5 ∣ padicValNat 2 n
  · have h80 : 2 ^ (16 * 5) + 1 ∣ n :=
      (cyclotomic_dvd_of_odd_dvd res (by decide : Odd 5) h5a).trans hseed
    have h414721 : 414721 ∣ n := dvd_414721_two_pow_80_add_one.trans h80
    exact (hA1 n h sq S hS adm prod h4 h3 h5 h7 h19 univ h16 h64 h31 sm h223 h991 h1783
      ha80 thick card res ferm no43 pair h8191 k10 k7 hno3 hno7 h5a h414721).trans (le_max_left _ _)
  · have ha176 : 176 ≤ padicValNat 2 n := one_seventy_six_le_of_mod32 ha80 res hno3 h5a hno7
    exact (hA2 n h sq S hS adm prod h4 h3 h5 h7 h19 univ h16 h64 h31 sm h223 h991 h1783
      ha176 thick card res ferm no43 pair h8191 k10 k7 hno3 h5a hno7).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3_H1_R2
