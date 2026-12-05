import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1

/-! Exact cross-congruences for 17 and the primitive seed factor 354689. -/

namespace Erdos1052Seed17Pair


private theorem cast_pow_residue {p b e r : ℕ} (h : b^e % p = r) :
    (b : ZMod p)^e = (r : ZMod p) := by
  rw [← Nat.cast_pow,← ZMod.natCast_mod (b^e) p,h]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem seventeen_power_order :
    (17 : ZMod 354689)^11084 = 1 := by
  simpa only [Nat.cast_ofNat,Nat.cast_one] using
    (cast_pow_residue (p := 354689) (b := 17) (e := 11084) (r := 1) (by decide +kernel))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem seventeen_half_power :
    (17 : ZMod 354689)^5542 = -1 := by
  have h := cast_pow_residue (p := 354689) (b := 17) (e := 5542) (r := 354689-1) (by decide +kernel)
  rw [Nat.cast_sub (by decide : 1 ≤ (354689:ℕ)),ZMod.natCast_self,Nat.cast_one,zero_sub] at h
  exact h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem order_17_mod_354689 : orderOf (17 : ZMod 354689) = 11084 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) seventeen_power_order ?_
  intro p hp hD
  have hFac : (11084:ℕ) = (2^2*17)*163 := by decide
  rw [hFac] at hD
  rcases hp.dvd_mul.mp hD with h | h
  · rcases hp.dvd_mul.mp h with h | h
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h)
      exact fun he => (by decide : (-1 : ZMod 354689) ≠ 1) (seventeen_half_power.symm.trans he)
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 17)).mp h
      have hEq := cast_pow_residue (p := 354689) (b := 17) (e := 652) (r := 354673) (by decide +kernel)
      exact fun he => (by decide : (354673 : ZMod 354689) ≠ 1) (hEq.symm.trans he)
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 163)).mp h
    have hEq := cast_pow_residue (p := 354689) (b := 17) (e := 68) (r := 129659) (by decide +kernel)
    exact fun he => (by decide : (129659 : ZMod 354689) ≠ 1) (hEq.symm.trans he)

theorem large_seed_dvd_seventeen_component_iff (e : ℕ) :
    354689 ∣ 1+17^e ↔ e % 11084 = 5542 := by
  have hEquiv : 354689 ∣ 1+17^e ↔ (17 : ZMod 354689)^e = -1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat]
    exact ⟨eq_neg_of_add_eq_zero_right,fun h => by rw [h,add_neg_cancel]⟩
  rw [hEquiv]
  constructor
  · intro h
    have hSq : (17 : ZMod 354689)^(2*e) = 1 := by
      rw [mul_comm,pow_mul,h]
      norm_num
    have hD := orderOf_dvd_of_pow_eq_one hSq
    rw [order_17_mod_354689] at hD
    by_contra hn
    have he : 11084 ∣ e := by omega
    have hOne : (17 : ZMod 354689)^e = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (order_17_mod_354689.symm ▸ he)
    exact (by decide : (-1 : ZMod 354689) ≠ 1) (h.symm.trans hOne)
  · intro h
    have he : e = 11084*(e/11084)+5542 := by
      have hh := Nat.div_add_mod e 11084
      rw [h] at hh
      exact hh.symm
    conv_lhs => rw [he]
    rw [pow_add,pow_mul,seventeen_power_order,one_pow,one_mul,seventeen_half_power]

theorem no_seventeen_from_354689 (e : ℕ) : ¬ 17 ∣ 1+354689^e := by
  intro h
  have hz := (ZMod.natCast_eq_zero_iff (1+354689^e) 17).mpr h
  rw [Nat.cast_add,Nat.cast_pow,Nat.cast_one,show ((354689:ℕ):ZMod 17) = 1 by decide,one_pow] at hz
  exact (by decide : (2 : ZMod 17) ≠ 0) hz


end Erdos1052Seed17Pair

/- Necessary supplier branches for the second seed factor in the 17 case. -/

namespace Erdos1052Seed17Pair

open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (two_dvd_of_isUnitaryPerfect one_add_pow_dvd_of_odd_mul)


private theorem large_seed_prime : Nat.Prime 354689 := by norm_num

private theorem component_dvd_double {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) : 1+p^n.factorization p ∣ 2*n := by
  rw [← prod_eq_two_mul h]
  exact dvd_prod_of_mem (fun q => 1+q^n.factorization q) hp

private theorem odd_prime_divides_n {n q : ℕ} (hp : q.Prime) (hq2 : q ≠ 2)
    (h : q ∣ 2*n) : q ∣ n :=
  (hp.dvd_mul.mp h).resolve_left fun hd =>
    hq2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)

private theorem two_member {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) : 2 ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect h,h.2.ne'⟩

private theorem from_even_component {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hP : q.Prime) (hq2 : q ≠ 2) (hSeed : q ∣ (2:ℕ)^padicValNat 2 n+1) : q ∣ n := by
  have hc := component_dvd_double h (two_member h)
  rw [Nat.factorization_def n Nat.prime_two,Nat.add_comm 1] at hc
  exact odd_prime_divides_n hP hq2 (hSeed.trans hc)

private theorem exponent_multiple_68 {a : ℕ} (ha : a%8=4) (h17 : 17 ∣ a) :
    ∃ m, a = 68*m ∧ Odd m := by
  have h4 : 4 ∣ a := ⟨a/4,by omega⟩
  have h68 := (by decide : (4:ℕ).Coprime 17).mul_dvd_of_dvd_of_dvd h4 h17
  obtain ⟨m,hm⟩ := h68
  exact ⟨m,hm,Nat.odd_iff.mpr (by omega)⟩

private theorem initial_large_seed : 354689 ∣ (2:ℕ)^68+1 := by decide +kernel

private theorem initial_large_seed_valuation : padicValNat 354689 ((2:ℕ)^68+1) = 1 := by
  let : Fact (Nat.Prime 354689) := ⟨large_seed_prime⟩
  have hNz : (2:ℕ)^68+1 ≠ 0 := by positivity
  have hLow := (padicValNat_dvd_iff_le (n := 1) hNz).mp
    (by simpa only [pow_one] using initial_large_seed)
  have hHi : ¬ 2 ≤ padicValNat 354689 ((2:ℕ)^68+1) := fun h =>
    (by decide +kernel : ¬ (354689:ℕ)^2 ∣ 2^68+1) ((padicValNat_dvd_iff_le hNz).mpr h)
  omega

theorem large_seed_valuation {a : ℕ} (ha : a%8=4) (h17 : 17 ∣ a) :
    padicValNat 354689 ((2:ℕ)^a+1) = 1+padicValNat 354689 a := by
  let : Fact (Nat.Prime 354689) := ⟨large_seed_prime⟩
  obtain ⟨m,hm,hOdd⟩ := exponent_multiple_68 ha h17
  have ht := padicValNat.pow_add_pow (p := 354689) (x := (2:ℕ)^68) (y := 1)
    (by decide) initial_large_seed (by decide +kernel) hOdd
  rw [hm,pow_mul,padicValNat.mul (by decide) (Odd.pos hOdd).ne',
    padicValNat.eq_zero_of_not_dvd (by decide : ¬ (354689:ℕ) ∣ 68),zero_add]
  simpa only [one_pow,initial_large_seed_valuation] using ht

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem additional_primitive_stage {n j : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (ha : padicValNat 2 n % 8 = 4) (h17 : 17 ∣ padicValNat 2 n)
    (hLargePow : 354689^(j+1) ∣ padicValNat 2 n)
    (hSimple : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p%3 = 1) :
    ∃ r ∈ S, 354689 < r ∧ r%3=2 ∧ 354689^(j+1) ∣ r-1 ∧
      ¬r ∣ ((2:ℕ)^68)^(354689^j)+1 := by
  obtain ⟨m,hm,hOdd⟩ := exponent_multiple_68 ha h17
  have hC : (354689^(j+1):ℕ).Coprime 68 :=
    (by decide : (354689:ℕ).Coprime 68).pow_left _
  obtain ⟨k,hk⟩ := hC.dvd_of_dvd_mul_left (hm ▸ hLargePow)
  have hKO : Odd k := by
    apply Nat.not_even_iff_odd.mp
    intro he
    apply Nat.not_even_iff_odd.mpr hOdd
    rw [hk]
    exact he.mul_left _
  obtain ⟨r,hrP,hr3,hrSeed,hrNew,hrOrd⟩ :=
    Erdos1052SeedAmplification.primitive_prime (x := (2:ℕ)^68) (p := 354689)
      (by decide +kernel) (by decide +kernel) large_seed_prime (by decide) (by decide) initial_large_seed j
  have hHuge : 354689 < r := by
    have hd : (354689:ℕ) ∣ r-1 := (dvd_pow_self _ (Nat.succ_ne_zero j)).trans hrOrd
    have hl := Nat.le_of_dvd (Nat.sub_pos_of_lt hrP.one_lt) hd
    exact hl.trans_lt (Nat.sub_lt hrP.pos (by decide : 0 < 1))
  have hr2 : r ≠ 2 := Nat.ne_of_gt ((by decide : 2 < 354689).trans hHuge)
  have hEq : (((2:ℕ)^68)^(354689^(j+1)))^k = 2^padicValNat 2 n := by
    rw [← pow_mul,← pow_mul,hm,hk]
  have hrDiv : r ∣ (2:ℕ)^padicValNat 2 n+1 := hrSeed.trans (by
    have hh := Odd.nat_add_dvd_pow_add_pow (((2:ℕ)^68)^(354689^(j+1))) 1 hKO
    simpa only [hEq,one_pow] using hh)
  have hRDiv := from_even_component h hrP hr2 hrDiv
  have hRMem := Nat.mem_primeFactors.mpr ⟨hrP,hRDiv,h.2.ne'⟩
  have hRPos := hrP.factorization_pos_of_dvd h.2.ne' hRDiv
  have hRNe : n.factorization r ≠ 1 := fun he =>
    (by decide : (2:ℕ) ≠ 1) (hr3.symm.trans (hSimple r hRMem hr2 he))
  have hRGe : 2 ≤ n.factorization r :=
    Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hRPos) hRNe.symm)
  have hRSq := (hrP.pow_dvd_iff_le_factorization h.2.ne').mpr hRGe
  exact ⟨r,(hS r).mpr ⟨hrP,hr2,hRSq⟩,hHuge,hr3,hrOrd,hrNew⟩

theorem repeated_5_and_29_in_cross_case {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (h17M : 17 ∈ n.primeFactors) (he : n.factorization 17 % 11084 = 5542)
    (hEven : ∀ q ∈ n.primeFactors, q%3=2 → n.factorization q % 2=0) :
    5^2 ∣ n ∧ 29^2 ∣ n := by
  have hn : padicValNat 17 n % 4 = 2 := by
    rw [← Nat.factorization_def _ (by decide : Nat.Prime 17)]
    omega
  have hBase : 1+(17:ℕ)^2 ∣ 1+(17:ℕ)^n.factorization 17 := by
    rw [Nat.factorization_def _ (by decide : Nat.Prime 17)]
    exact one_add_pow_dvd_of_odd_mul (z := 17) (e0 := 2) hn
  have hDouble := hBase.trans (component_dvd_double h h17M)
  have hFor {r : ℕ} (hr : r.Prime) (hr3 : r%3=2) (hr2 : r ≠ 2) (hDiv : r ∣ 1+17^2) :
      r^2 ∣ n := by
    have hrD := odd_prime_divides_n hr hr2 (hDiv.trans hDouble)
    have hrM := Nat.mem_primeFactors.mpr ⟨hr,hrD,h.2.ne'⟩
    have hrE := hEven r hrM hr3
    have hrP := hr.factorization_pos_of_dvd h.2.ne' hrD
    exact (hr.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)
  exact ⟨hFor (by decide) (by decide) (by decide) (by decide),
    hFor (by decide) (by decide) (by decide) (by decide)⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem outside_supplier_in_low_case {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 8 = 4) (h17 : 17 ∣ padicValNat 2 n)
    (hQSq : (354689:ℕ)^2 ∣ n) (hNoQ : ¬354689 ∣ padicValNat 2 n)
    (hNo17 : n.factorization 17 % 11084 ≠ 5542) :
    ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 17 ∧ q ≠ 354689 ∧ 354689 ∣ 1+q^n.factorization q := by
  let : Fact (Nat.Prime 354689) := ⟨large_seed_prime⟩
  let R := n.primeFactors.erase 2
  let g (q : ℕ) := 1+q^n.factorization q
  by_contra! hNone
  have hEach {q : ℕ} (hq : q ∈ R) : ¬354689 ∣ g q := by
    obtain ⟨hq2,hqM⟩ := mem_erase.mp hq
    by_cases hq17 : q = 17
    · subst q
      exact fun hd => hNo17 ((large_seed_dvd_seventeen_component_iff _).mp hd)
    by_cases hqLarge : q = 354689
    · subst q
      have hPos := large_seed_prime.factorization_pos_of_dvd h.2.ne'
        (Nat.dvd_of_mem_primeFactors hqM)
      have hd : (354689:ℕ) ∣ 354689^n.factorization 354689 := dvd_pow_self _ hPos.ne'
      exact fun hd' => large_seed_prime.not_dvd_one ((Nat.dvd_add_iff_left hd).mpr hd')
    · exact hNone q hqM hq2 hq17 hqLarge
  have hProdNo : ¬354689 ∣ ∏ p ∈ R, g p := by
    intro hD
    obtain ⟨p,hp,hpD⟩ := (Prime.dvd_finsetProd_iff large_seed_prime.prime _).mp hD
    exact (hEach hp) hpD
  have hProdC : ((354689:ℕ)^2).Coprime (∏ p ∈ R,g p) :=
    ((large_seed_prime.coprime_iff_not_dvd).mpr hProdNo).pow_left _
  have hProd : (354689:ℕ)^2 ∣ ∏ p ∈ n.primeFactors, g p := by
    rw [show (∏ p ∈ n.primeFactors,g p) = 2*n from prod_eq_two_mul h]
    exact dvd_mul_of_dvd_right hQSq 2
  have hSplit : (∏ p ∈ R,g p)*g 2 = ∏ p ∈ n.primeFactors,g p :=
    prod_erase_mul _ _ (two_member h)
  rw [← hSplit] at hProd
  have hd := hProdC.dvd_of_dvd_mul_left hProd
  change (354689:ℕ)^2 ∣ 1+2^n.factorization 2 at hd
  rw [Nat.factorization_def n Nat.prime_two,Nat.add_comm 1] at hd
  have hVal := (padicValNat_dvd_iff_le (by positivity : (2:ℕ)^padicValNat 2 n+1 ≠ 0)).mp hd
  rw [large_seed_valuation ha h17,padicValNat.eq_zero_of_not_dvd hNoQ] at hVal
  omega


end Erdos1052Seed17Pair

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H3
-- Credit: @CataP97

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1

open Finset Erdos1052Seed17Pair

/-- Another copy in the even seed generates a new primitive stage. -/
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
    17 ∣ padicValNat 2 n → 354689 ^ 2 ∣ n →
    padicValNat 17 (padicValNat 2 n) + 1 ≤ (S.filter (fun q => q % 3 = 2)).card →
    (∀ j : ℕ, j + 1 ≤ padicValNat 17 (padicValNat 2 n) →
      ∃ q ∈ S, q % 3 = 2 ∧ 17 ^ (j + 1) ∣ q - 1 ∧ ¬ q ∣ 16 ^ (17 ^ j) + 1) →
    354689 ∣ padicValNat 2 n →
    (∀ j : ℕ, j+1 ≤ padicValNat 354689 (padicValNat 2 n) →
      ∃ r ∈ S, 354689 < r ∧ r%3=2 ∧ 354689^(j+1) ∣ r-1 ∧
        ¬r ∣ ((2:ℕ)^68)^(354689^j)+1) →
    padicValNat 2 n ≤ A

/-- A contribution from the component at 17 forces two smaller repeats. -/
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
    17 ∣ padicValNat 2 n → 354689 ^ 2 ∣ n →
    padicValNat 17 (padicValNat 2 n) + 1 ≤ (S.filter (fun q => q % 3 = 2)).card →
    (∀ j : ℕ, j + 1 ≤ padicValNat 17 (padicValNat 2 n) →
      ∃ q ∈ S, q % 3 = 2 ∧ 17 ^ (j + 1) ∣ q - 1 ∧ ¬ q ∣ 16 ^ (17 ^ j) + 1) →
    ¬354689 ∣ padicValNat 2 n →
    n.factorization 17 % 11084 = 5542 →
    5 ∈ S → 29 ∈ S →
    padicValNat 2 n ≤ A

/-- With one copy in the even seed and none from 17, another odd component supplies 354689. -/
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
    17 ∣ padicValNat 2 n → 354689 ^ 2 ∣ n →
    padicValNat 17 (padicValNat 2 n) + 1 ≤ (S.filter (fun q => q % 3 = 2)).card →
    (∀ j : ℕ, j + 1 ≤ padicValNat 17 (padicValNat 2 n) →
      ∃ q ∈ S, q % 3 = 2 ∧ 17 ^ (j + 1) ∣ q - 1 ∧ ¬ q ∣ 16 ^ (17 ^ j) + 1) →
    ¬354689 ∣ padicValNat 2 n →
    n.factorization 17 % 11084 ≠ 5542 →
    (∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 17 ∧ q ≠ 354689 ∧
      354689 ∣ 1+q^n.factorization q) →
    padicValNat 2 n ≤ A

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H3 := by
  rintro ⟨A₁,h₁⟩ ⟨A₂,h₂⟩ ⟨A₃,h₃⟩
  refine ⟨max A₁ (max A₂ A₃),?_⟩
  intro n hp S hK hMany hOutside hThree hEvenA hLargeA hSimple hEven hInit hCount hSupplier
    hStratum h17 hDiv17 hLarge hStageCount hStageOrders
  by_cases hDivLarge : 354689 ∣ padicValNat 2 n
  · have hStages (j : ℕ) (hj : j+1 ≤ padicValNat 354689 (padicValNat 2 n)) :
        ∃ r ∈ S, 354689 < r ∧ r%3=2 ∧ 354689^(j+1) ∣ r-1 ∧
          ¬r ∣ ((2:ℕ)^68)^(354689^j)+1 := by
      let : Fact (Nat.Prime 354689) := ⟨by norm_num⟩
      have hPow := (padicValNat_dvd_iff_le ((by decide : 0 < 125).trans_le hLargeA).ne').mpr hj
      exact additional_primitive_stage hp hK hStratum hDiv17 hPow hSimple
    exact (h₁ n hp S hK hMany hOutside hThree hEvenA hLargeA hSimple hEven hInit
      hCount hSupplier hStratum h17 hDiv17 hLarge hStageCount hStageOrders hDivLarge hStages).trans (le_max_left _ _)
  · by_cases hCross : n.factorization 17 % 11084 = 5542
    · have hP17 : Nat.Prime 17 := by decide
      have hQ17 := ((hK 17).mp h17).2.2
      have hD17 : 17 ∣ n := (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans hQ17
      have hM17 := Nat.mem_primeFactors.mpr ⟨hP17,hD17,hp.2.ne'⟩
      obtain ⟨hD5,hD29⟩ := repeated_5_and_29_in_cross_case hp hM17 hCross hEven
      have hM5 := (hK 5).mpr ⟨by decide,by decide,hD5⟩
      have hM29 := (hK 29).mpr ⟨by decide,by decide,hD29⟩
      exact (h₂ n hp S hK hMany hOutside hThree hEvenA hLargeA hSimple hEven hInit
      hCount hSupplier hStratum h17 hDiv17 hLarge hStageCount hStageOrders hDivLarge hCross hM5 hM29).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · have hOut := outside_supplier_in_low_case hp hStratum hDiv17 hLarge hDivLarge hCross
      exact (h₃ n hp S hK hMany hOutside hThree hEvenA hLargeA hSimple hEven hInit
      hCount hSupplier hStratum h17 hDiv17 hLarge hStageCount hStageOrders hDivLarge hCross hOut).trans
        ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1
