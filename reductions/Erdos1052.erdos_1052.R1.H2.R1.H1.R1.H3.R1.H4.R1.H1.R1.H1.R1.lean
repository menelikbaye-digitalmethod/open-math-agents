import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
import Mathlib.Data.ZMod.Basic

/-! Additional source constraints for 41 in the 2-adic exponent class 10 modulo 20. -/

namespace Erdos1052Seed41

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (one_add_pow_dvd_of_odd_mul two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (fact2_eq fact_pos cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)

private theorem prime_from_component {n r q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors) (hr : r.Prime) (hr2 : r ≠ 2)
    (hd : r ∣ 1+q^n.factorization q) : r ∣ n :=
  dvd_of_dvd_two_mul (cop2 hr hr2) (dvd_two_mul_of_src h hq hd)

private theorem repeated_from_component {n q r : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hEven : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 0)
    (hq : q ∈ n.primeFactors) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r % 3 = 2)
    (hd : r ∣ 1+q^n.factorization q) : r ∈ S := by
  have hrd := prime_from_component h hq hr hr2 hd
  have hrF := Nat.mem_primeFactors.mpr ⟨hr,hrd,h.2.ne'⟩
  have hpos := fact_pos hrF
  have heven := hEven r hrF hr3
  exact (hS r).mpr ⟨hr,hr2,(hr.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)⟩

/-- In the 820-periodic branch, the 2-component supplies both new repeated primes. -/
theorem repeated_821_and_10169 {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hEven : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 0)
    (ha : padicValNat 2 n % 820 = 410) : 821 ∈ S ∧ 10169 ∈ S := by
  have h2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect h,h.2.ne'⟩
  have hBlock : 1+2^410 ∣ 1+2^n.factorization 2 := by
    rw [fact2_eq]
    exact one_add_pow_dvd_of_odd_mul ha
  exact ⟨repeated_from_component h hS hEven h2 (by norm_num) (by decide) (by decide)
      ((by decide +kernel : 821 ∣ 1+2^410).trans hBlock),
    repeated_from_component h hS hEven h2 (by norm_num) (by decide) (by decide)
      ((by decide +kernel : 10169 ∣ 1+2^410).trans hBlock)⟩

private theorem mod_sum_pow (q e : ℕ) :
    (1+q^e) % 41 = (1+(q%41)^e) % 41 := by
  calc
    _ = (1%41+q^e%41)%41 := Nat.add_mod _ _ _
    _ = (1%41+(q%41)^e%41)%41 := by rw [Nat.pow_mod q e 41]
    _ = _ := (Nat.add_mod _ _ _).symm

private theorem supplier_residue {q e : ℕ} (hq : ¬ 41 ∣ q) :
    (1+q^e) % 41 = (1+(q%41)^(e%40)) % 41 := by
  let : Fact (Nat.Prime 41) := ⟨by decide⟩
  have hqZ : (q : ZMod 41) ≠ 0 := fun hz => hq ((ZMod.natCast_eq_zero_iff q 41).mp hz)
  have hForty : (q : ZMod 41)^40 = 1 := ZMod.pow_card_sub_one_eq_one hqZ
  have hPeriod : (q : ZMod 41)^e = (q : ZMod 41)^(e%40) := by
    conv_lhs => rw [← Nat.mod_add_div e 40,pow_add,pow_mul,hForty,one_pow,mul_one]
  have hPow : q^e%41 = q^(e%40)%41 := by
    simpa only [← Nat.cast_pow,ZMod.val_natCast] using
      congrArg (fun z : ZMod 41 => z.val) hPeriod
  calc
    _ = (1+q^(e%40))%41 := by rw [Nat.add_mod,hPow,← Nat.add_mod]
    _ = _ := mod_sum_pow q (e%40)

theorem five_supply_exponent_iff (e : ℕ) : 41 ∣ 1+5^e ↔ e%20 = 10 := by
  rw [Nat.dvd_iff_mod_eq_zero,supplier_residue (by decide : ¬ 41 ∣ (5:ℕ))]
  have ht : ∀ r : Fin 40, (1+(5:ℕ)^(r.val))%41 = 0 ↔ r.val%20=10 := by
    decide +kernel
  exact (ht ⟨e%40,Nat.mod_lt _ (by decide)⟩).trans (by
    change (e%40)%20=10 ↔ e%20=10
    rw [Nat.mod_mod_of_dvd _ (by decide : 20 ∣ (40:ℕ))])

/-- When 5 supplies a copy of 41, the same component supplies 13 and forces 9161 to repeat. -/
theorem five_supplier_forces {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hEven : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 0)
    (h5 : 5 ∈ n.primeFactors) (hd : 41 ∣ 1+5^n.factorization 5) :
    n.factorization 5 % 20 = 10 ∧ 13 ∣ n ∧ 9161 ∈ S := by
  have he := (five_supply_exponent_iff _).mp hd
  have hBlock : 1+5^10 ∣ 1+5^n.factorization 5 := one_add_pow_dvd_of_odd_mul he
  exact ⟨he,prime_from_component h h5 (by decide) (by decide)
      ((by decide : 13 ∣ 1+5^10).trans hBlock),
    repeated_from_component h hS hEven h5 (by norm_num) (by decide) (by decide)
      ((by decide : 9161 ∣ 1+5^10).trans hBlock)⟩

set_option maxRecDepth 4096 in
private theorem simple_supplier_table :
    ∀ r : Fin 246, r.val%2=1 → r.val%3=1 → (1+r.val)%41=0 → r.val=163 := by
  decide +kernel

/-- A simple odd supplier of 41 is 163 modulo 246. -/
theorem simple_supplier_congruence {q : ℕ} (hp : q.Prime) (hq2 : q ≠ 2)
    (hq3 : q % 3 = 1) (hd : 41 ∣ 1+q) : q % 246 = 163 ∧ 163 ≤ q := by
  have hOdd := hp.eq_two_or_odd.resolve_left hq2
  have h41 := Nat.dvd_iff_mod_eq_zero.mp hd
  have hResidue := simple_supplier_table ⟨q%246,Nat.mod_lt _ (by decide)⟩
    (by simpa only [Nat.mod_mod_of_dvd q (by decide : 2 ∣ (246:ℕ))] using hOdd)
    (by simpa only [Nat.mod_mod_of_dvd q (by decide : 3 ∣ (246:ℕ))] using hq3)
    (by
      change (1+q%246)%41=0
      rw [Nat.add_mod,Nat.mod_mod_of_dvd q (by decide : 41 ∣ (246:ℕ)),← Nat.add_mod]
      exact h41)
  exact ⟨hResidue,hResidue ▸ Nat.mod_le q 246⟩

private theorem dvd_iff_residue (q e : ℕ) :
    41 ∣ 1+q^e ↔ (1+(q%41)^e)%41=0 := by
  rw [Nat.dvd_iff_mod_eq_zero,mod_sum_pow]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
private theorem finite_supplier_classification :
    ∀ b : Fin 41, ∀ e : Fin 40, (1+b.val^e.val)%41=0 →
      (e.val%2=1 ∧ (1+b.val^5)%41=0) ∨
      (e.val%4=2 ∧ (1+b.val^10)%41=0) ∨
      (e.val%8=4 ∧ (1+b.val^20)%41=0) := by
  decide +kernel

/-- The supplier exponent has 2-adic valuation 0, 1 or 2, with a restricted
residue of the supplier at the corresponding multiple of 5. -/
theorem odd_supplier_classification {q e : ℕ} (hq : ¬ 41 ∣ q) (hd : 41 ∣ 1+q^e) :
    (e%2=1 ∧ 41 ∣ 1+q^5) ∨ (e%4=2 ∧ 41 ∣ 1+q^10) ∨
      (e%8=4 ∧ 41 ∣ 1+q^20) := by
  have hr := Nat.dvd_iff_mod_eq_zero.mp hd
  rw [supplier_residue hq] at hr
  have ht := finite_supplier_classification ⟨q%41,Nat.mod_lt _ (by decide)⟩
    ⟨e%40,Nat.mod_lt _ (by decide)⟩ hr
  change ((e%40)%2=1 ∧ (1+(q%41)^5)%41=0) ∨
    ((e%40)%4=2 ∧ (1+(q%41)^10)%41=0) ∨
    ((e%40)%8=4 ∧ (1+(q%41)^20)%41=0) at ht
  rwa [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ (40:ℕ)),
    Nat.mod_mod_of_dvd _ (by decide : 4 ∣ (40:ℕ)),
    Nat.mod_mod_of_dvd _ (by decide : 8 ∣ (40:ℕ)),
    ← dvd_iff_residue,← dvd_iff_residue,← dvd_iff_residue] at ht

end Erdos1052Seed41

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1

open Erdos1052Seed41
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos)

/-- The 2-component contains the second copy of 41 and two further repeated primes. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 130 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 20 = 10 → 5 ∈ S → 41 ∈ S →
    padicValNat 2 n % 820 = 410 →
    821 ∈ S → 10169 ∈ S →
    padicValNat 2 n ≤ A

/-- The 5-component supplies the second copy of 41 along with 13 and repeated 9161. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 130 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 20 = 10 → 5 ∈ S → 41 ∈ S →
    padicValNat 2 n % 820 ≠ 410 →
    41 ∣ 1+5^n.factorization 5 → n.factorization 5 % 20 = 10 →
    13 ∣ n → 9161 ∈ S →
    padicValNat 2 n ≤ A

/-- An odd component with exponent one supplies 41 from its fixed residue class. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 130 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 20 = 10 → 5 ∈ S → 41 ∈ S →
    padicValNat 2 n % 820 ≠ 410 →
    (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧
      q % 246 = 163 ∧ 163 ≤ q ∧ 41 ∣ 1+q) →
    padicValNat 2 n ≤ A

/-- An odd repeated supplier other than 5 has one of the three possible 2-parts. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 130 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 20 = 10 → 5 ∈ S → 41 ∈ S →
    padicValNat 2 n % 820 ≠ 410 →
    (∃ q ∈ S, q ≠ 5 ∧ q ≠ 41 ∧ 41 ∣ 1+q^n.factorization q ∧
      ((n.factorization q % 2 = 1 ∧ 41 ∣ 1+q^5) ∨
        (n.factorization q % 4 = 2 ∧ 41 ∣ 1+q^10) ∨
        (n.factorization q % 8 = 4 ∧ 41 ∣ 1+q^20))) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
  rintro ⟨A1,h1⟩ ⟨A2,h2⟩ ⟨A3,h3⟩ ⟨A4,h4⟩
  refine ⟨max (max A1 A2) (max A3 A4),?_⟩
  intro n h S hS hCard hBad h3n ha hSimple hEven hSeed hOdd hSuppliers ha20 h5 h41 hSource
  by_cases hPeriod : padicValNat 2 n % 820 = 410
  · obtain ⟨h821,h10169⟩ := repeated_821_and_10169 h hS hEven hPeriod
    exact (h1 n h S hS hCard hBad h3n ha hSimple hEven hSeed hOdd hSuppliers
      ha20 h5 h41 hPeriod h821 h10169).trans ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨q,hq,hq2,hq41,hqSupply⟩ := hSource.resolve_left hPeriod
  by_cases hq5 : q = 5
  · subst q
    obtain ⟨he,h13,h9161⟩ := five_supplier_forces h hS hEven hq hqSupply
    exact (h2 n h S hS hCard hBad h3n ha hSimple hEven hSeed hOdd hSuppliers
      ha20 h5 h41 hPeriod hqSupply he h13 h9161).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hqP := Nat.prime_of_mem_primeFactors hq
  by_cases hqS : q ∈ S
  · have hqNotDiv : ¬ 41 ∣ q := fun hdiv => hq41
      ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 41) hqP).mp hdiv).symm
    have hClass := odd_supplier_classification hqNotDiv hqSupply
    exact (h4 n h S hS hCard hBad h3n ha hSimple hEven hSeed hOdd hSuppliers
      ha20 h5 h41 hPeriod ⟨q,hqS,hq5,hq41,hqSupply,hClass⟩).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  have hqSq : ¬ q^2 ∣ n := fun hd => hqS ((hS q).mpr ⟨hqP,hq2,hd⟩)
  have hqNotGe : ¬ 2 ≤ n.factorization q :=
    fun he => hqSq ((hqP.pow_dvd_iff_le_factorization h.2.ne').mpr he)
  have hqPos := fact_pos hq
  have he : n.factorization q = 1 := by omega
  have hd : 41 ∣ 1+q := by simpa only [he,pow_one] using hqSupply
  obtain ⟨h246,hLower⟩ := simple_supplier_congruence hqP hq2 (hSimple q hq hq2 he) hd
  exact (h3 n h S hS hCard hBad h3n ha hSimple hEven hSeed hOdd hSuppliers
    ha20 h5 h41 hPeriod ⟨q,hq,hqS,he,h246,hLower,hd⟩).trans
    ((le_max_left _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
