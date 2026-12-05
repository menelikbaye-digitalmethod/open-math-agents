import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H2_R2
import Mathlib

/-!
# Proof of `Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H2.R1.H2.R2.H1`

Proves H1 directly by showing no unitary perfect number has 2-adic valuation 5
together with at least 4 simple odd prime factors and at least 1 higher odd prime power.
-/

private lemma mod_four_eq_one_of_v2_eq_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h1 : (p + 1).factorization 2 = 1) : p % 4 = 1 := by
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  by_contra hne
  have h4 : 2 ^ 2 ∣ p + 1 := by omega
  have hle : 2 ≤ (p + 1).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp h4
  omega

private lemma prod_one_add_div_bound {T : Finset ℕ}
    (hT : ∀ p ∈ T, p.Prime ∧ p % 4 = 1) (hcard : 2 ≤ T.card) :
    ∏ p ∈ T, ((p + 1 : ℚ) / (p : ℚ)) ≤
      (6 / 5 : ℚ) * (14 / 13 : ℚ) * (18 / 17 : ℚ) ^ (T.card - 2) := by
  let C : Finset ℕ := {5, 13}
  have hC_card : C.card = 2 := by decide
  have hC_prod : ∏ a ∈ C, ((a + 1 : ℚ) / (a : ℚ)) = (6 / 5 : ℚ) * (14 / 13 : ℚ) := by
    simp [C]
    norm_num
  have hTC_union : (T ∩ C) ∪ (T \ C) = T := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hTC_disj : Disjoint (T ∩ C) (T \ C) := by
    refine Finset.disjoint_left.mpr (fun x hx1 hx2 => ?_)
    exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
  have hCT_union : (T ∩ C) ∪ (C \ T) = C := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hCT_disj : Disjoint (T ∩ C) (C \ T) := by
    refine Finset.disjoint_left.mpr (fun x hx1 hx2 => ?_)
    exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).1
  have hcard_T : (T ∩ C).card + (T \ C).card = T.card := by
    rw [← Finset.card_union_of_disjoint hTC_disj, hTC_union]
  have hcard_C : (T ∩ C).card + (C \ T).card = 2 := by
    rw [← Finset.card_union_of_disjoint hCT_disj, hCT_union, hC_card]
  have hcard_diff : (T \ C).card = (C \ T).card + (T.card - 2) := by omega
  have hB_le : ∏ p ∈ T \ C, ((p + 1 : ℚ) / (p : ℚ)) ≤ (18 / 17 : ℚ) ^ (T \ C).card := by
    calc
      ∏ p ∈ T \ C, ((p + 1 : ℚ) / (p : ℚ))
          ≤ ∏ _p ∈ T \ C, (18 / 17 : ℚ) := by
            refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
            · have hp' := (hT p (Finset.mem_sdiff.mp hp).1).1
              positivity
            · obtain ⟨hpT, hpC⟩ := Finset.mem_sdiff.mp hp
              obtain ⟨hprime, hmod⟩ := hT p hpT
              have hp5 : p ≠ 5 := by
                intro h; apply hpC; simp [C, h]
              have hp13 : p ≠ 13 := by
                intro h; apply hpC; simp [C, h]
              have hp17 : 17 ≤ p := by
                by_contra hlt
                have hcases : p = 1 ∨ p = 5 ∨ p = 9 ∨ p = 13 := by omega
                rcases hcases with rfl | rfl | rfl | rfl
                · exact absurd hprime (by norm_num)
                · exact hp5 rfl
                · exact absurd hprime (by norm_num)
                · exact hp13 rfl
              have hp17q : (17 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp17
              have hppos : (0 : ℚ) < (p : ℚ) := by linarith
              rw [div_le_div_iff₀ hppos (by norm_num : (0 : ℚ) < 17)]
              linarith
      _ = (18 / 17 : ℚ) ^ (T \ C).card := by rw [Finset.prod_const]
  have hC_ge : (18 / 17 : ℚ) ^ (C \ T).card ≤ ∏ a ∈ C \ T, ((a + 1 : ℚ) / (a : ℚ)) := by
    calc
      (18 / 17 : ℚ) ^ (C \ T).card
          = ∏ _a ∈ C \ T, (18 / 17 : ℚ) := by rw [Finset.prod_const]
      _ ≤ ∏ a ∈ C \ T, ((a + 1 : ℚ) / (a : ℚ)) := by
            refine Finset.prod_le_prod (fun _ _ => by norm_num) (fun a ha => ?_)
            have haC : a ∈ C := (Finset.mem_sdiff.mp ha).1
            simp only [C, Finset.mem_insert, Finset.mem_singleton] at haC
            rcases haC with rfl | rfl <;> norm_num
  have hA_nonneg : 0 ≤ ∏ p ∈ T ∩ C, ((p + 1 : ℚ) / (p : ℚ)) := by
    refine Finset.prod_nonneg (fun p hp => ?_)
    have hp' := (hT p (Finset.mem_inter.mp hp).1).1
    positivity
  have hpow_nonneg : 0 ≤ (18 / 17 : ℚ) ^ (T.card - 2) := by positivity
  calc
    ∏ p ∈ T, ((p + 1 : ℚ) / (p : ℚ))
        = (∏ p ∈ T ∩ C, ((p + 1 : ℚ) / (p : ℚ))) *
            (∏ p ∈ T \ C, ((p + 1 : ℚ) / (p : ℚ))) := by
              rw [← Finset.prod_union hTC_disj, hTC_union]
    _ ≤ (∏ p ∈ T ∩ C, ((p + 1 : ℚ) / (p : ℚ))) * (18 / 17 : ℚ) ^ (T \ C).card :=
          mul_le_mul_of_nonneg_left hB_le hA_nonneg
    _ = (∏ p ∈ T ∩ C, ((p + 1 : ℚ) / (p : ℚ))) *
          ((18 / 17 : ℚ) ^ (C \ T).card * (18 / 17 : ℚ) ^ (T.card - 2)) := by
            rw [hcard_diff, pow_add]
    _ ≤ (∏ p ∈ T ∩ C, ((p + 1 : ℚ) / (p : ℚ))) *
          ((∏ a ∈ C \ T, ((a + 1 : ℚ) / (a : ℚ))) * (18 / 17 : ℚ) ^ (T.card - 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC_ge hpow_nonneg) hA_nonneg
    _ = ((∏ p ∈ T ∩ C, ((p + 1 : ℚ) / (p : ℚ))) *
          (∏ a ∈ C \ T, ((a + 1 : ℚ) / (a : ℚ)))) * (18 / 17 : ℚ) ^ (T.card - 2) := by
            ring
    _ = (∏ a ∈ C, ((a + 1 : ℚ) / (a : ℚ))) * (18 / 17 : ℚ) ^ (T.card - 2) := by
            rw [← Finset.prod_union hCT_disj, hCT_union]
    _ = (6 / 5 : ℚ) * (14 / 13 : ℚ) * (18 / 17 : ℚ) ^ (T.card - 2) := by
            rw [hC_prod]

private lemma prime_pow_ratio_le {r e : ℕ} (hr : 1 < r) (he : 2 ≤ e) :
    ((1 + (r : ℚ) ^ e) / (r : ℚ) ^ e) ≤ (1 + (r : ℚ) ^ 2) / (r : ℚ) ^ 2 := by
  have hrpos : (0 : ℚ) < (r : ℚ) := by
    have : 0 < r := by omega
    exact_mod_cast this
  have hpow : r ^ 2 ≤ r ^ e := Nat.pow_le_pow_right (by omega) he
  have hpowq : (r : ℚ) ^ 2 ≤ (r : ℚ) ^ e := by exact_mod_cast hpow
  rw [div_le_div_iff₀ (pow_pos hrpos e) (pow_pos hrpos 2)]
  nlinarith [pow_pos hrpos 2]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H2_R2.H1 := by
  refine ⟨0, fun n hn => ?_⟩
  dsimp only
  intro h5 hS4 q hqR _ _ _ _
  exfalso
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  change 4 ≤ S.card at hS4
  change q ∈ R at hqR
  obtain ⟨hn_pos, hsum_eq⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  have hn0 : n ≠ 0 := hn_pos.ne'
  have hprod_eq : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn0, hsum_eq]
  have hn_prod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hn0
  have h2mem : 2 ∈ n.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, hn0⟩
    exact (Nat.prime_two.dvd_iff_one_le_factorization hn0).mpr (by omega)
  have hSR_disj : Disjoint S R := by
    refine Finset.disjoint_filter.mpr (fun p _ h1 h2 => h2.2 h1.2)
  have hSR_union : S ∪ R = n.primeFactors.erase 2 := by
    ext p
    simp only [S, R, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro (⟨hpf, hp2, _⟩ | ⟨hpf, hp2, _⟩) <;> exact ⟨hp2, hpf⟩
    · rintro ⟨hp2, hpf⟩
      by_cases h1 : n.factorization p = 1
      · left; exact ⟨hpf, hp2, h1⟩
      · right; exact ⟨hpf, hp2, h1⟩
  have hS_prime : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ n.factorization p = 1 := by
    intro p hp
    obtain ⟨hpf, hp2, h1⟩ := Finset.mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hpf, hp2, h1⟩
  have hR_prime : ∀ r ∈ R, r.Prime ∧ r ≠ 2 ∧ 2 ≤ n.factorization r := by
    intro r hr
    obtain ⟨hpf, hr2, hne1⟩ := Finset.mem_filter.mp hr
    have hrp := Nat.prime_of_mem_primeFactors hpf
    have hpos : 1 ≤ n.factorization r :=
      (hrp.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors hpf)
    exact ⟨hrp, hr2, by omega⟩
  have hsigma :
      33 * (∏ p ∈ S, (p + 1)) * (∏ r ∈ R, (1 + r ^ n.factorization r)) = 2 * n := by
    have hsplit :
        ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
          (1 + 2 ^ n.factorization 2) *
            ((∏ p ∈ S, (1 + p ^ n.factorization p)) *
              (∏ r ∈ R, (1 + r ^ n.factorization r))) := by
      rw [← Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem,
        ← hSR_union, Finset.prod_union hSR_disj]
    have hS_congr : ∏ p ∈ S, (1 + p ^ n.factorization p) = ∏ p ∈ S, (p + 1) := by
      refine Finset.prod_congr rfl (fun p hp => ?_)
      rw [(hS_prime p hp).2.2, pow_one, add_comm]
    rw [hsplit, h5, hS_congr] at hprod_eq
    norm_num at hprod_eq
    linarith
  have hn_fac :
      32 * (∏ p ∈ S, p) * (∏ r ∈ R, r ^ n.factorization r) = n := by
    have hsplit :
        ∏ p ∈ n.primeFactors, p ^ n.factorization p =
          2 ^ n.factorization 2 *
            ((∏ p ∈ S, p ^ n.factorization p) *
              (∏ r ∈ R, r ^ n.factorization r)) := by
      rw [← Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2mem,
        ← hSR_union, Finset.prod_union hSR_disj]
    have hS_congr : ∏ p ∈ S, p ^ n.factorization p = ∏ p ∈ S, p := by
      refine Finset.prod_congr rfl (fun p hp => ?_)
      rw [(hS_prime p hp).2.2, pow_one]
    rw [hsplit, h5, hS_congr] at hn_prod
    norm_num at hn_prod
    linarith
  have h3_dvd : 3 ∣ n := by
    have h33 : 33 ∣ 2 * n := ⟨(∏ p ∈ S, (p + 1)) * (∏ r ∈ R, (1 + r ^ n.factorization r)), by
      rw [← hsigma]; ring⟩
    have h3_2n : 3 ∣ 2 * n := dvd_trans (by norm_num : 3 ∣ 33) h33
    exact ((Nat.prime_three.dvd_mul).mp h3_2n).resolve_left (by norm_num)
  have h11_dvd : 11 ∣ n := by
    have h33 : 33 ∣ 2 * n := ⟨(∏ p ∈ S, (p + 1)) * (∏ r ∈ R, (1 + r ^ n.factorization r)), by
      rw [← hsigma]; ring⟩
    have h11_2n : 11 ∣ 2 * n := dvd_trans (by norm_num : 11 ∣ 33) h33
    have h11p : Nat.Prime 11 := by norm_num
    exact (h11p.dvd_mul.mp h11_2n).resolve_left (by norm_num)
  have h3_SR : 3 ∈ S ∪ R := by
    rw [hSR_union]
    exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3_dvd, hn0⟩⟩
  have h11_SR : 11 ∈ S ∪ R := by
    rw [hSR_union]
    exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_primeFactors.mpr ⟨by norm_num, h11_dvd, hn0⟩⟩
  have hprodS_ne0 : ∏ p ∈ S, (p + 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p _ => Nat.succ_ne_zero p)
  have hprodR_ne0 : ∏ r ∈ R, (1 + r ^ n.factorization r) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun r _ => by positivity)
  have hv2 :
      (∑ p ∈ S, (p + 1).factorization 2) +
        (∑ r ∈ R, (1 + r ^ n.factorization r).factorization 2) = 6 := by
    have hfac_eq := congrArg (fun m => m.factorization 2) hsigma
    rw [Nat.factorization_mul (mul_ne_zero (by norm_num) hprodS_ne0) hprodR_ne0,
      Nat.factorization_mul (by norm_num) hprodS_ne0,
      Nat.factorization_mul (by norm_num) hn0] at hfac_eq
    simp only [Finsupp.coe_add, Pi.add_apply] at hfac_eq
    have h33_v2 : (33 : ℕ).factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 33)
    have h2_v2 : (2 : ℕ).factorization 2 = 1 := Nat.Prime.factorization_self Nat.prime_two
    have hS_v2 : (∏ p ∈ S, (p + 1)).factorization 2 = ∑ p ∈ S, (p + 1).factorization 2 := by
      rw [Nat.factorization_prod (fun p _ => Nat.succ_ne_zero p)]
      simp
    have hR_v2 : (∏ r ∈ R, (1 + r ^ n.factorization r)).factorization 2 =
        ∑ r ∈ R, (1 + r ^ n.factorization r).factorization 2 := by
      rw [Nat.factorization_prod (fun r _ => by positivity)]
      simp
    rw [h33_v2, h2_v2, h5, hS_v2, hR_v2] at hfac_eq
    omega
  have hS_ge1 : ∀ p ∈ S, 1 ≤ (p + 1).factorization 2 := by
    intro p hp
    obtain ⟨hp_prime, hp2, _⟩ := hS_prime p hp
    have hodd : p % 2 = 1 := hp_prime.eq_two_or_odd.resolve_left hp2
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp (by omega)
  have hR_ge1 : ∀ r ∈ R, 1 ≤ (1 + r ^ n.factorization r).factorization 2 := by
    intro r hr
    obtain ⟨hr_prime, hr2, _⟩ := hR_prime r hr
    have hodd : r % 2 = 1 := hr_prime.eq_two_or_odd.resolve_left hr2
    have hpow_odd : r ^ n.factorization r % 2 = 1 := by
      rw [Nat.pow_mod, hodd, one_pow]
      rfl
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp (by omega)
  have hR_sum_ge : R.card ≤ ∑ r ∈ R, (1 + r ^ n.factorization r).factorization 2 := by
    simpa using Finset.sum_le_sum hR_ge1
  have hR_pos : 1 ≤ R.card := Finset.one_le_card.mpr ⟨q, hqR⟩
  have h3_v2 : 2 ≤ (3 + 1).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by norm_num)).mp (by norm_num : 2 ^ 2 ∣ 3 + 1)
  have h11_v2 : 2 ≤ (11 + 1).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by norm_num)).mp (by norm_num : 2 ^ 2 ∣ 11 + 1)
  have hratio :
      (33 / 32 : ℚ) * (∏ p ∈ S, ((p + 1 : ℚ) / (p : ℚ))) *
        (∏ r ∈ R, ((1 + (r : ℚ) ^ n.factorization r) / (r : ℚ) ^ n.factorization r)) = 2 := by
    have hS_den : (∏ p ∈ S, (p : ℚ)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr (fun p hp => ?_)
      have hp0 : 0 < p := (hS_prime p hp).1.pos
      exact_mod_cast hp0.ne'
    have hR_den : (∏ r ∈ R, (r : ℚ) ^ n.factorization r) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr (fun r hr => ?_)
      have hr0 : (r : ℚ) ≠ 0 := by
        have := (hR_prime r hr).1.pos.ne'
        exact_mod_cast this
      exact pow_ne_zero _ hr0
    have hsigma_q :
        (33 : ℚ) * (∏ p ∈ S, ((p : ℚ) + 1)) *
          (∏ r ∈ R, (1 + (r : ℚ) ^ n.factorization r)) = 2 * (n : ℚ) := by
      have h := congrArg (fun x : ℕ => (x : ℚ)) hsigma
      push_cast at h
      exact h
    have hn_fac_q :
        (32 : ℚ) * (∏ p ∈ S, (p : ℚ)) *
          (∏ r ∈ R, (r : ℚ) ^ n.factorization r) = (n : ℚ) := by
      have h := congrArg (fun x : ℕ => (x : ℚ)) hn_fac
      push_cast at h
      exact h
    rw [Finset.prod_div_distrib, Finset.prod_div_distrib]
    field_simp [hS_den, hR_den]
    linarith [hsigma_q, hn_fac_q]
  by_cases h3S : 3 ∈ S
  · by_cases h11S : 11 ∈ S
    · have hS_sum_ge : S.card + 2 ≤ ∑ p ∈ S, (p + 1).factorization 2 := by
        have h1 : ∑ p ∈ S, (p + 1).factorization 2 =
            (3 + 1).factorization 2 + ((11 + 1).factorization 2 +
              ∑ p ∈ (S.erase 3).erase 11, (p + 1).factorization 2) := by
          rw [← Finset.add_sum_erase S (fun p => (p + 1).factorization 2) h3S]
          have h11_er : 11 ∈ S.erase 3 := Finset.mem_erase.mpr ⟨by norm_num, h11S⟩
          rw [← Finset.add_sum_erase (S.erase 3) (fun p => (p + 1).factorization 2) h11_er]
        have hrest : ((S.erase 3).erase 11).card ≤
            ∑ p ∈ (S.erase 3).erase 11, (p + 1).factorization 2 := by
          simpa using Finset.sum_le_sum (fun p hp =>
            hS_ge1 p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)))
        have h11_er : 11 ∈ S.erase 3 := Finset.mem_erase.mpr ⟨by norm_num, h11S⟩
        have hcard_er : ((S.erase 3).erase 11).card + 2 = S.card := by
          have hc1 := Finset.card_erase_add_one h3S
          have hc2 := Finset.card_erase_add_one h11_er
          omega
        omega
      omega
    · have h11R : 11 ∈ R := (Finset.mem_union.mp h11_SR).resolve_left h11S
      let T := S.erase 3
      have hT_card_add : T.card + 1 = S.card := Finset.card_erase_add_one h3S
      have hT_sum_ge : T.card ≤ ∑ p ∈ T, (p + 1).factorization 2 := by
        simpa using Finset.sum_le_sum (fun p hp => hS_ge1 p (Finset.mem_of_mem_erase hp))
      have hS_split : ∑ p ∈ S, (p + 1).factorization 2 =
          (3 + 1).factorization 2 + ∑ p ∈ T, (p + 1).factorization 2 :=
        (Finset.add_sum_erase S (fun p => (p + 1).factorization 2) h3S).symm
      have hT_card : T.card = 3 := by omega
      have hR_card : R.card = 1 := by omega
      have hT_sum_eq : ∑ p ∈ T, (p + 1).factorization 2 = T.card := by omega
      have hR_eq : R = {11} := by
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hR_card
        rw [ha] at h11R ⊢
        simp only [Finset.mem_singleton] at h11R
        rw [h11R]
      have hT_mod4 : ∀ p ∈ T, p.Prime ∧ p % 4 = 1 := by
        intro p hp
        have hpS : p ∈ S := Finset.mem_of_mem_erase hp
        obtain ⟨hpr, hp2, _⟩ := hS_prime p hpS
        have hv1 : (p + 1).factorization 2 = 1 := by
          have hge := hS_ge1 p hpS
          have hsplitT := Finset.add_sum_erase T (fun x => (x + 1).factorization 2) hp
          have hrest : (T.erase p).card ≤ ∑ x ∈ T.erase p, (x + 1).factorization 2 := by
            simpa using Finset.sum_le_sum (fun x hx =>
              hS_ge1 x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
          have hce := Finset.card_erase_add_one hp
          omega
        exact ⟨hpr, mod_four_eq_one_of_v2_eq_one hpr hp2 hv1⟩
      have hprodT_le := prod_one_add_div_bound hT_mod4 (by omega)
      rw [hT_card] at hprodT_le
      have hprodS_eq : ∏ p ∈ S, ((p + 1 : ℚ) / (p : ℚ)) =
          (4 / 3 : ℚ) * ∏ p ∈ T, ((p + 1 : ℚ) / (p : ℚ)) := by
        rw [← Finset.mul_prod_erase S (fun p => ((p + 1 : ℚ) / (p : ℚ))) h3S]
        norm_num
        rfl
      have hprodR_le :
          ∏ r ∈ R, ((1 + (r : ℚ) ^ n.factorization r) / (r : ℚ) ^ n.factorization r) ≤
            122 / 121 := by
        rw [hR_eq, Finset.prod_singleton]
        have hle := prime_pow_ratio_le (r := 11) (by norm_num) (hR_prime 11 h11R).2.2
        norm_num at hle ⊢
        exact hle
      have hprodS_le : ∏ p ∈ S, ((p + 1 : ℚ) / (p : ℚ)) ≤
          (4 / 3 : ℚ) * ((6 / 5 : ℚ) * (14 / 13 : ℚ) * (18 / 17 : ℚ)) := by
        rw [hprodS_eq]
        have h1 : (18 / 17 : ℚ) ^ (3 - 2) = 18 / 17 := by norm_num
        rw [h1] at hprodT_le
        linarith
      have hprodS_nonneg : 0 ≤ ∏ p ∈ S, ((p + 1 : ℚ) / (p : ℚ)) :=
        Finset.prod_nonneg (fun p hp => by have := (hS_prime p hp).1; positivity)
      have hprodR_nonneg :
          0 ≤ ∏ r ∈ R, ((1 + (r : ℚ) ^ n.factorization r) / (r : ℚ) ^ n.factorization r) :=
        Finset.prod_nonneg (fun r hr => by have := (hR_prime r hr).1; positivity)
      have hlt :
          (33 / 32 : ℚ) * (∏ p ∈ S, ((p + 1 : ℚ) / (p : ℚ))) *
            (∏ r ∈ R, ((1 + (r : ℚ) ^ n.factorization r) / (r : ℚ) ^ n.factorization r)) < 2 := by
        calc
          (33 / 32 : ℚ) * (∏ p ∈ S, ((p + 1 : ℚ) / (p : ℚ))) *
              (∏ r ∈ R, ((1 + (r : ℚ) ^ n.factorization r) / (r : ℚ) ^ n.factorization r))
              ≤ (33 / 32 : ℚ) *
                  ((4 / 3 : ℚ) * ((6 / 5 : ℚ) * (14 / 13 : ℚ) * (18 / 17 : ℚ))) *
                  (122 / 121 : ℚ) := by
                have h1 : (33 / 32 : ℚ) * (∏ p ∈ S, ((p + 1 : ℚ) / (p : ℚ))) ≤
                    (33 / 32 : ℚ) *
                      ((4 / 3 : ℚ) * ((6 / 5 : ℚ) * (14 / 13 : ℚ) * (18 / 17 : ℚ))) := by
                  linarith
                exact mul_le_mul h1 hprodR_le hprodR_nonneg (by norm_num)
          _ < 2 := by norm_num
      linarith
  · have h3R : 3 ∈ R := (Finset.mem_union.mp h3_SR).resolve_left h3S
    by_cases h11S : 11 ∈ S
    · let T := S.erase 11
      have hT_card_add : T.card + 1 = S.card := Finset.card_erase_add_one h11S
      have hT_sum_ge : T.card ≤ ∑ p ∈ T, (p + 1).factorization 2 := by
        simpa using Finset.sum_le_sum (fun p hp => hS_ge1 p (Finset.mem_of_mem_erase hp))
      have hS_split : ∑ p ∈ S, (p + 1).factorization 2 =
          (11 + 1).factorization 2 + ∑ p ∈ T, (p + 1).factorization 2 :=
        (Finset.add_sum_erase S (fun p => (p + 1).factorization 2) h11S).symm
      have hT_card : T.card = 3 := by omega
      have hR_card : R.card = 1 := by omega
      have hT_sum_eq : ∑ p ∈ T, (p + 1).factorization 2 = T.card := by omega
      have hR_eq : R = {3} := by
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hR_card
        rw [ha] at h3R ⊢
        simp only [Finset.mem_singleton] at h3R
        rw [h3R]
      have hT_mod4 : ∀ p ∈ T, p.Prime ∧ p % 4 = 1 := by
        intro p hp
        have hpS : p ∈ S := Finset.mem_of_mem_erase hp
        obtain ⟨hpr, hp2, _⟩ := hS_prime p hpS
        have hv1 : (p + 1).factorization 2 = 1 := by
          have hge := hS_ge1 p hpS
          have hsplitT := Finset.add_sum_erase T (fun x => (x + 1).factorization 2) hp
          have hrest : (T.erase p).card ≤ ∑ x ∈ T.erase p, (x + 1).factorization 2 := by
            simpa using Finset.sum_le_sum (fun x hx =>
              hS_ge1 x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
          have hce := Finset.card_erase_add_one hp
          omega
        exact ⟨hpr, mod_four_eq_one_of_v2_eq_one hpr hp2 hv1⟩
      have hprodT_le := prod_one_add_div_bound hT_mod4 (by omega)
      rw [hT_card] at hprodT_le
      have hprodS_eq : ∏ p ∈ S, ((p + 1 : ℚ) / (p : ℚ)) =
          (12 / 11 : ℚ) * ∏ p ∈ T, ((p + 1 : ℚ) / (p : ℚ)) := by
        rw [← Finset.mul_prod_erase S (fun p => ((p + 1 : ℚ) / (p : ℚ))) h11S]
        norm_num
        rfl
      have hprodR_le :
          ∏ r ∈ R, ((1 + (r : ℚ) ^ n.factorization r) / (r : ℚ) ^ n.factorization r) ≤
            10 / 9 := by
        rw [hR_eq, Finset.prod_singleton]
        have hle := prime_pow_ratio_le (r := 3) (by norm_num) (hR_prime 3 h3R).2.2
        norm_num at hle ⊢
        exact hle
      have hprodS_le : ∏ p ∈ S, ((p + 1 : ℚ) / (p : ℚ)) ≤
          (12 / 11 : ℚ) * ((6 / 5 : ℚ) * (14 / 13 : ℚ) * (18 / 17 : ℚ)) := by
        rw [hprodS_eq]
        have h1 : (18 / 17 : ℚ) ^ (3 - 2) = 18 / 17 := by norm_num
        rw [h1] at hprodT_le
        linarith
      have hprodR_nonneg :
          0 ≤ ∏ r ∈ R, ((1 + (r : ℚ) ^ n.factorization r) / (r : ℚ) ^ n.factorization r) :=
        Finset.prod_nonneg (fun r hr => by have := (hR_prime r hr).1; positivity)
      have hlt :
          (33 / 32 : ℚ) * (∏ p ∈ S, ((p + 1 : ℚ) / (p : ℚ))) *
            (∏ r ∈ R, ((1 + (r : ℚ) ^ n.factorization r) / (r : ℚ) ^ n.factorization r)) < 2 := by
        calc
          (33 / 32 : ℚ) * (∏ p ∈ S, ((p + 1 : ℚ) / (p : ℚ))) *
              (∏ r ∈ R, ((1 + (r : ℚ) ^ n.factorization r) / (r : ℚ) ^ n.factorization r))
              ≤ (33 / 32 : ℚ) *
                  ((12 / 11 : ℚ) * ((6 / 5 : ℚ) * (14 / 13 : ℚ) * (18 / 17 : ℚ))) *
                  (10 / 9 : ℚ) := by
                have h1 : (33 / 32 : ℚ) * (∏ p ∈ S, ((p + 1 : ℚ) / (p : ℚ))) ≤
                    (33 / 32 : ℚ) *
                      ((12 / 11 : ℚ) * ((6 / 5 : ℚ) * (14 / 13 : ℚ) * (18 / 17 : ℚ))) := by
                  linarith
                exact mul_le_mul h1 hprodR_le hprodR_nonneg (by norm_num)
          _ < 2 := by norm_num
      linarith
    · have h11R : 11 ∈ R := (Finset.mem_union.mp h11_SR).resolve_left h11S
      have hR_sub : ({3, 11} : Finset ℕ) ⊆ R := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact h3R
        · exact h11R
      have hR_ge2 : 2 ≤ R.card := by
        have h2 : ({3, 11} : Finset ℕ).card = 2 := by decide
        rw [← h2]
        exact Finset.card_le_card hR_sub
      have hS_sum_ge : S.card ≤ ∑ p ∈ S, (p + 1).factorization 2 := by
        simpa using Finset.sum_le_sum hS_ge1
      have hS_card : S.card = 4 := by omega
      have hR_card : R.card = 2 := by omega
      have hS_sum_eq : ∑ p ∈ S, (p + 1).factorization 2 = S.card := by omega
      have hR_eq : R = {3, 11} := by
        have hcard311 : ({3, 11} : Finset ℕ).card = 2 := by decide
        exact (Finset.eq_of_subset_of_card_le hR_sub (by omega)).symm
      have hS_mod4 : ∀ p ∈ S, p.Prime ∧ p % 4 = 1 := by
        intro p hp
        obtain ⟨hpr, hp2, _⟩ := hS_prime p hp
        have hv1 : (p + 1).factorization 2 = 1 := by
          have hge := hS_ge1 p hp
          have hsplitS := Finset.add_sum_erase S (fun x => (x + 1).factorization 2) hp
          have hrest : (S.erase p).card ≤ ∑ x ∈ S.erase p, (x + 1).factorization 2 := by
            simpa using Finset.sum_le_sum (fun x hx =>
              hS_ge1 x (Finset.mem_of_mem_erase hx))
          have hce := Finset.card_erase_add_one hp
          omega
        exact ⟨hpr, mod_four_eq_one_of_v2_eq_one hpr hp2 hv1⟩
      have hprodS_le := prod_one_add_div_bound hS_mod4 (by omega)
      rw [hS_card] at hprodS_le
      have hprodR_le :
          ∏ r ∈ R, ((1 + (r : ℚ) ^ n.factorization r) / (r : ℚ) ^ n.factorization r) ≤
            (10 / 9 : ℚ) * (122 / 121 : ℚ) := by
        rw [hR_eq, Finset.prod_pair (by norm_num : (3 : ℕ) ≠ 11)]
        have h3le := prime_pow_ratio_le (r := 3) (by norm_num) (hR_prime 3 h3R).2.2
        have h11le := prime_pow_ratio_le (r := 11) (by norm_num) (hR_prime 11 h11R).2.2
        norm_num at h3le h11le
        exact mul_le_mul h3le h11le (by positivity) (by norm_num)
      have hprodR_nonneg :
          0 ≤ ∏ r ∈ R, ((1 + (r : ℚ) ^ n.factorization r) / (r : ℚ) ^ n.factorization r) :=
        Finset.prod_nonneg (fun r hr => by have := (hR_prime r hr).1; positivity)
      have hlt :
          (33 / 32 : ℚ) * (∏ p ∈ S, ((p + 1 : ℚ) / (p : ℚ))) *
            (∏ r ∈ R, ((1 + (r : ℚ) ^ n.factorization r) / (r : ℚ) ^ n.factorization r)) < 2 := by
        calc
          (33 / 32 : ℚ) * (∏ p ∈ S, ((p + 1 : ℚ) / (p : ℚ))) *
              (∏ r ∈ R, ((1 + (r : ℚ) ^ n.factorization r) / (r : ℚ) ^ n.factorization r))
              ≤ (33 / 32 : ℚ) *
                  ((6 / 5 : ℚ) * (14 / 13 : ℚ) * (18 / 17 : ℚ) ^ (4 - 2)) *
                  ((10 / 9 : ℚ) * (122 / 121 : ℚ)) := by
                have h1 : (33 / 32 : ℚ) * (∏ p ∈ S, ((p + 1 : ℚ) / (p : ℚ))) ≤
                    (33 / 32 : ℚ) *
                      ((6 / 5 : ℚ) * (14 / 13 : ℚ) * (18 / 17 : ℚ) ^ (4 - 2)) := by
                  linarith
                exact mul_le_mul h1 hprodR_le hprodR_nonneg (by norm_num)
          _ < 2 := by norm_num
      linarith
