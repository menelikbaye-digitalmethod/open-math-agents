import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3_H4_R1
import Mathlib.NumberTheory.Multiplicity

-- Reduction Erdos1052.erdos_1052.R1.H2.R2.H2.R3.H4.R1.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R2.H2.R3.H4.R1.H3
-- Credit: @Nutcasey


/-!
When the exponent of 5 is exactly two, the shift from that component
forces 13. The valuation of the binary seed distinguishes complete
binary supply from a single additional odd supplier. Larger exponents
give a sharper lower bound on the remaining odd abundancy product.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3_H4_R1_H3_R1

open scoped BigOperators

private theorem seed_five_valuation {a : ℕ} (ha : a % 4 = 2) :
    (1 + 2 ^ a).factorization 5 = 1 + a.factorization 5 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨t, rfl, ht⟩ : ∃ t : ℕ, a = 2 * t ∧ Odd t :=
    ⟨a / 2, by omega, Nat.odd_iff.mpr (by omega)⟩
  have hlt := padicValNat.pow_add_pow (p := 5) (x := 4) (y := 1)
    (by decide) (by decide) (by decide) ht
  rw [one_pow, show (4 : ℕ) + 1 = 5 by decide, padicValNat_self] at hlt
  rw [pow_mul, show (2 : ℕ) ^ 2 = 4 by decide, add_comm 1,
    Nat.factorization_def _ Nat.prime_five, hlt, Nat.factorization_mul (by decide) ht.pos.ne',
    Finsupp.add_apply, Nat.prime_two.factorization,
    Finsupp.single_eq_of_ne (by decide : (5 : ℕ) ≠ 2), zero_add,
    Nat.factorization_def _ Nat.prime_five]

private theorem five_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 4 = 2) :
    1 + (padicValNat 2 n).factorization 5 +
      (∑ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q).factorization 5) =
      n.factorization 5 := by
  have h2val : 0 < n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two]
    omega
  have h2mem := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, Nat.dvd_of_factorization_pos h2val.ne', hn.2.ne'⟩
  have h := congrArg (fun m : ℕ => m.factorization 5)
    (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
  change (∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q)).factorization 5 =
    (2 * n).factorization 5 at h
  rw [Nat.factorization_prod_apply (fun q _ => by positivity),
    Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization, Finsupp.single_eq_of_ne (by decide : (5 : ℕ) ≠ 2), zero_add] at h
  rw [← Finset.add_sum_erase (s := n.primeFactors) _ h2mem,
    Nat.factorization_def n Nat.prime_two, seed_five_valuation ha] at h
  exact h

private theorem thirteen_from_five_square {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h5 : 5 ∣ n) (he : n.factorization 5 = 2) : 13 ∣ n := by
  have h5mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_five, h5, hn.2.ne'⟩
  have hlocal : 13 ∣ 1 + 5 ^ n.factorization 5 := by rw [he]; decide
  have h := hlocal.trans (Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) h5mem)
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at h
  exact ((by norm_num : Nat.Prime 13).dvd_mul.mp h).resolve_left (by decide)

private theorem five_sources_at_two {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 4 = 2) (he : n.factorization 5 = 2) :
    (5 ∣ padicValNat 2 n ∧ ¬ 25 ∣ padicValNat 2 n ∧
      ∀ q ∈ n.primeFactors.erase 2, ¬ 5 ∣ 1 + q ^ n.factorization q) ∨
    (¬ 5 ∣ padicValNat 2 n ∧
      ∃! q, q ∈ n.primeFactors.erase 2 ∧ 5 ∣ 1 + q ^ n.factorization q) := by
  let a := padicValNat 2 n
  let P := n.primeFactors.erase 2
  let f (q : ℕ) := (1 + q ^ n.factorization q).factorization 5
  have ha0 : a ≠ 0 := by
    change padicValNat 2 n ≠ 0
    omega
  have hpos {q : ℕ} (hd : 5 ∣ 1 + q ^ n.factorization q) : 0 < f q :=
    Nat.prime_five.factorization_pos_of_dvd (by positivity) hd
  have h := five_balance hn ha
  rw [he] at h
  change 1 + a.factorization 5 + (∑ q ∈ P, f q) = 2 at h
  by_cases h5 : 5 ∣ a
  · refine Or.inl ⟨h5, ?_, ?_⟩
    · intro hd
      have htwo := (Nat.prime_five.pow_dvd_iff_le_factorization ha0).mp
        (show 5 ^ 2 ∣ a from hd)
      omega
    · intro q hq hd
      have hval := Nat.prime_five.factorization_pos_of_dvd ha0 h5
      have hle := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hq
      change f q ≤ ∑ r ∈ P, f r at hle
      have := hpos hd
      omega
  · refine Or.inr ⟨h5, ?_⟩
    have hzero := Nat.factorization_eq_zero_of_not_dvd h5
    have hsum : (∑ q ∈ P, f q) = 1 := by omega
    obtain ⟨q, hq, hd⟩ : ∃ q ∈ P, 5 ∣ 1 + q ^ n.factorization q := by
      by_contra! hevery
      have hs : (∑ q ∈ P, f q) = 0 := Finset.sum_eq_zero fun q hq =>
        Nat.factorization_eq_zero_of_not_dvd (hevery q hq)
      omega
    refine ⟨q, ⟨hq, hd⟩, ?_⟩
    intro r hr
    by_contra hne
    have hsub : ({r, q} : Finset ℕ) ⊆ P := Finset.insert_subset_iff.mpr
      ⟨hr.1, Finset.singleton_subset_iff.mpr hq⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := f) hsub
      (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair hne, hsum] at hle
    have hqpos := hpos hd
    have hrpos := hpos hr.2
    omega

private theorem sharper_odd_product {n : ℕ} (ha : 10 ≤ padicValNat 2 n)
    (he : 3 ≤ n.factorization 5)
    (hprod : ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((5 : ℚ) ^ n.factorization 5)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 5, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2) :
    (5120 / 2583 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 5, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) := by
  let T := ∏ p ∈ (n.primeFactors.erase 2).erase 5, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)
  have hT : 0 ≤ T := Finset.prod_nonneg (fun p _ => by positivity)
  have powTwo : (2 : ℚ) ^ 10 ≤ 2 ^ padicValNat 2 n := pow_le_pow_right₀ (by norm_num) ha
  have powFive : (5 : ℚ) ^ 3 ≤ 5 ^ n.factorization 5 := pow_le_pow_right₀ (by norm_num) he
  have hTwo : (1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹ ≤ 1 + (2 ^ 10 : ℚ)⁻¹ := by
    apply add_le_add_right
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr powTwo
  have hFive : (1 : ℚ) + ((5 : ℚ) ^ n.factorization 5)⁻¹ ≤ 1 + (5 ^ 3 : ℚ)⁻¹ := by
    apply add_le_add_right
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr powFive
  have hBound : (2 : ℚ) ≤ ((1 + (2 ^ 10 : ℚ)⁻¹) * (1 + (5 ^ 3 : ℚ)⁻¹)) * T := by
    calc
      (2 : ℚ) = (1 + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
          (1 + ((5 : ℚ) ^ n.factorization 5)⁻¹) * T := hprod.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul hTwo hFive (by positivity) (by positivity)) hT
  change (5120 / 2583 : ℚ) ≤ T
  norm_num at hBound ⊢
  linarith

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    padicValNat 2 n % 4 = 2 → 5 ∣ n → 2 ≤ n.factorization 5 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 4 = 1) →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((5 : ℚ) ^ n.factorization 5)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 5, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    n.primeFactors.card ≤ padicValNat 2 n + 2 →
    (20 / 13 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 5, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    n.factorization 5 = 2 → 13 ∣ n →
    5 ∣ padicValNat 2 n → ¬ 25 ∣ padicValNat 2 n →
    (∀ q ∈ n.primeFactors.erase 2, ¬ 5 ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    padicValNat 2 n % 4 = 2 → 5 ∣ n → 2 ≤ n.factorization 5 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 4 = 1) →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((5 : ℚ) ^ n.factorization 5)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 5, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    n.primeFactors.card ≤ padicValNat 2 n + 2 →
    (20 / 13 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 5, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    n.factorization 5 = 2 → 13 ∣ n → ¬ 5 ∣ padicValNat 2 n →
    (∃! q, q ∈ n.primeFactors.erase 2 ∧ 5 ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    padicValNat 2 n % 4 = 2 → 5 ∣ n → 2 ≤ n.factorization 5 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 4 = 1) →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((5 : ℚ) ^ n.factorization 5)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 5, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    n.primeFactors.card ≤ padicValNat 2 n + 2 →
    (20 / 13 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 5, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    3 ≤ n.factorization 5 → 10 ≤ padicValNat 2 n →
    (5120 / 2583 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 5, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3_H4_R1.H3 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max 6 (max A (max B C)), ?_⟩
  intro n hn hns ha h5 he hseed hprod hsubset hcard hweight
  by_cases haSmall : padicValNat 2 n ≤ 6
  · exact haSmall.trans (le_max_left _ _)
  by_cases heTwo : n.factorization 5 = 2
  · have h13 := thirteen_from_five_square hn h5 heTwo
    rcases five_sources_at_two hn ha heTwo with ⟨hfive, h25, hnone⟩ | ⟨hfive, hone⟩
    · exact (hA n hn hns ha h5 he hseed hprod hsubset hcard hweight heTwo h13 hfive h25 hnone).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hB n hn hns ha h5 he hseed hprod hsubset hcard hweight heTwo h13 hfive hone).trans
        ((le_max_left B C).trans ((le_max_right A _).trans (le_max_right _ _)))
  · have heThree : 3 ≤ n.factorization 5 := by omega
    have haTen : 10 ≤ padicValNat 2 n := by omega
    exact (hC n hn hns ha h5 he hseed hprod hsubset hcard hweight heThree haTen
      (sharper_odd_product haTen heThree hprod)).trans
      ((le_max_right B C).trans ((le_max_right A _).trans (le_max_right _ _)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3_H4_R1_H3_R1
