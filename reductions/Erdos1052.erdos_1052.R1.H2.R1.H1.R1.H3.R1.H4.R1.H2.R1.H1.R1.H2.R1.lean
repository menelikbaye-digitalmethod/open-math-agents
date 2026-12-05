import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H1.R1.H2
-- Credit: @eilamc14

/-! Separate the prime-power factor at 41761 by its exponent modulo four.
The first two cases force different odd factors in the unitary product. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (dvd_of_dvd_two_mul dvd_two_mul_of_src)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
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
    (¬ 17 ∣ padicValNat 2 n) →
    (∃ q ∈ n.primeFactors, q % 102 = 67 ∧ n.factorization q = 1 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 24 = 5 ∨ r % 24 = 11) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    (3 ∣ padicValNat 2 n → 241 ∣ n ∧ (241 ∈ S ∨ 11 ∈ S)) →
    (11 ∣ padicValNat 2 n → 353 ∈ S) →
    (19 ∣ padicValNat 2 n → 1217 ∈ S) →
    (41 ∣ padicValNat 2 n → 13121 ∈ S) →
    n.factorization 17 % 8 = 4 → 41761 ∣ n →
    Odd (n.factorization 41761) →
    7 ∣ n → 19 ∣ n → 157 ∣ n → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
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
    (¬ 17 ∣ padicValNat 2 n) →
    (∃ q ∈ n.primeFactors, q % 102 = 67 ∧ n.factorization q = 1 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 24 = 5 ∨ r % 24 = 11) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    (3 ∣ padicValNat 2 n → 241 ∣ n ∧ (241 ∈ S ∨ 11 ∈ S)) →
    (11 ∣ padicValNat 2 n → 353 ∈ S) →
    (19 ∣ padicValNat 2 n → 1217 ∈ S) →
    (41 ∣ padicValNat 2 n → 13121 ∈ S) →
    n.factorization 17 % 8 = 4 → 41761 ∣ n →
    n.factorization 41761 % 4 = 2 →
    13 ∣ n → 293 ∈ S → 228929 ∈ S → padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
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
    (¬ 17 ∣ padicValNat 2 n) →
    (∃ q ∈ n.primeFactors, q % 102 = 67 ∧ n.factorization q = 1 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 24 = 5 ∨ r % 24 = 11) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    (3 ∣ padicValNat 2 n → 241 ∣ n ∧ (241 ∈ S ∨ 11 ∈ S)) →
    (11 ∣ padicValNat 2 n → 353 ∈ S) →
    (19 ∣ padicValNat 2 n → 1217 ∈ S) →
    (41 ∣ padicValNat 2 n → 13121 ∈ S) →
    n.factorization 17 % 8 = 4 → 41761 ∣ n →
    4 ∣ n.factorization 41761 →
    41761 ∈ S → padicValNat 2 n ≤ A

private theorem prime_41761 : Nat.Prime 41761 := by norm_num
private theorem prime_293 : Nat.Prime 293 := by norm_num
private theorem prime_228929 : Nat.Prime 228929 := by norm_num

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max A (max B C), ?_⟩
  intro n hn S hS hcard hnon h3 he ha hsimple h2mod3 hseed hcardodd hsupply h8 h17
    hn17 hq hr₁ hr₂ hd3 hd11 hd19 hd41 he17 h41761
  have hp : 41761 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨prime_41761, h41761, hn.2.ne'⟩
  have divides {r : ℕ} (hc : r.Coprime 2)
      (hd : r ∣ 1 + 41761 ^ n.factorization 41761) : r ∣ n :=
    dvd_of_dvd_two_mul hc (dvd_two_mul_of_src hn hp hd)
  have repeat_mem {r : ℕ} (hpr : r.Prime) (hmod : r % 3 = 2)
      (hne : r ≠ 2) (hd : r ∣ n) : r ∈ S := by
    have hmem := Nat.mem_primeFactors.mpr ⟨hpr, hd, hn.2.ne'⟩
    have hh := h2mod3 r hmem hmod
    have hpos := hpr.factorization_pos_of_dvd hn.2.ne' hd
    exact (hS r).mpr ⟨hpr, hne, (hpr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
  by_cases hodd : Odd (n.factorization 41761)
  · have hd : 1 + 41761 ∣ 1 + 41761 ^ n.factorization 41761 := by
      simpa [add_comm] using hodd.nat_add_dvd_pow_add_pow 41761 1
    exact (hA n hn S hS hcard hnon h3 he ha hsimple h2mod3 hseed hcardodd hsupply h8 h17
      hn17 hq hr₁ hr₂ hd3 hd11 hd19 hd41 he17 h41761 hodd
      (divides (by decide) ((by decide : 7 ∣ 1 + 41761).trans hd))
      (divides (by decide) ((by decide : 19 ∣ 1 + 41761).trans hd))
      (divides (by decide) ((by decide : 157 ∣ 1 + 41761).trans hd))).trans (le_max_left _ _)
  by_cases hmod : n.factorization 41761 % 4 = 2
  · have hd : 1 + 41761 ^ 2 ∣ 1 + 41761 ^ n.factorization 41761 :=
      one_add_pow_dvd_of_odd_mul (e0 := 2) hmod
    have h293 := repeat_mem prime_293 (by decide) (by decide)
      (divides (by decide) ((by decide : 293 ∣ 1 + 41761 ^ 2).trans hd))
    have h228929 := repeat_mem prime_228929 (by decide) (by decide)
      (divides (by decide) ((by decide : 228929 ∣ 1 + 41761 ^ 2).trans hd))
    exact (hB n hn S hS hcard hnon h3 he ha hsimple h2mod3 hseed hcardodd hsupply h8 h17
      hn17 hq hr₁ hr₂ hd3 hd11 hd19 hd41 he17 h41761 hmod
      (divides (by decide) ((by decide : 13 ∣ 1 + 41761 ^ 2).trans hd))
      h293 h228929).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hfour : 4 ∣ n.factorization 41761 := by
    have hpar : n.factorization 41761 % 2 ≠ 1 := fun h => hodd (Nat.odd_iff.mpr h)
    omega
  have hpos := prime_41761.factorization_pos_of_dvd hn.2.ne' h41761
  have hmem : 41761 ∈ S := (hS _).mpr
    ⟨prime_41761, by decide, (prime_41761.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
  exact (hC n hn S hS hcard hnon h3 he ha hsimple h2mod3 hseed hcardodd hsupply h8 h17
    hn17 hq hr₁ hr₂ hd3 hd11 hd19 hd41 he17 h41761 hfour hmem).trans
    ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1
