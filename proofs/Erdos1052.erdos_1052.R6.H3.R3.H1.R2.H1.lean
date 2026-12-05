import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R3_H1_R2

/-! Proof of Erdos1052.erdos_1052.R6.H3.R3.H1.R2.H1. -/

namespace OMA.P_Erdos1052_erdos_1052_R6_H3_R3_H1_R2_H1

open Finset
open scoped BigOperators

private lemma prod_one_add_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  have hsum_all : ∑ d ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)), d = 2 * n := by
    have hself : n ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)) := by
      simp only [Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨dvd_rfl, hpos.ne'⟩, ?_⟩
      rw [Nat.div_self hpos]
      exact Nat.coprime_one_right n
    have herase : Erdos1052.properUnitaryDivisors n =
        (n.divisors.filter (fun d => Nat.Coprime d (n / d))).erase n := by
      ext d
      simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico,
        Finset.mem_erase, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨_, h2⟩, hd, hc⟩
        exact ⟨h2.ne, ⟨hd, hpos.ne'⟩, hc⟩
      · rintro ⟨hne, ⟨hd, _⟩, hc⟩
        have hd0 : d ≠ 0 := by rintro rfl; exact hpos.ne' (zero_dvd_iff.mp hd)
        exact ⟨⟨Nat.pos_of_ne_zero hd0, lt_of_le_of_ne (Nat.le_of_dvd hpos hd) hne⟩, hd, hc⟩
    rw [← Finset.sum_erase_add _ _ hself, ← herase, hs]
    ring
  rw [← hsum_all, Finset.prod_one_add]
  refine Finset.sum_bij (fun s _ => ∏ p ∈ s, p ^ n.factorization p) ?_ ?_ ?_ ?_
  · intro s hs
    have hs_sub : s ⊆ n.primeFactors := Finset.mem_powerset.mp hs
    have hprod_eq : (∏ p ∈ s, p ^ n.factorization p) *
        (∏ p ∈ n.primeFactors \ s, p ^ n.factorization p) = n := by
      rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hs_sub]
      exact (Nat.prod_primeFactors_pow_factorization hpos.ne').symm
    have hd_pos : 0 < ∏ p ∈ s, p ^ n.factorization p :=
      Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (hs_sub hp)).pos _
    have hdvd : (∏ p ∈ s, p ^ n.factorization p) ∣ n := ⟨_, hprod_eq.symm⟩
    have hdiv_eq : n / (∏ p ∈ s, p ^ n.factorization p) =
        ∏ p ∈ n.primeFactors \ s, p ^ n.factorization p :=
      Nat.div_eq_of_eq_mul_right hd_pos hprod_eq.symm
    rw [Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨hdvd, hpos.ne'⟩, ?_⟩
    rw [hdiv_eq]
    refine Nat.coprime_prod_left_iff.mpr fun p hp => Nat.coprime_prod_right_iff.mpr fun q hq => ?_
    have hp_prime := Nat.prime_of_mem_primeFactors (hs_sub hp)
    have hq_prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1
    have hpq : p ≠ q := fun h => (Finset.mem_sdiff.mp hq).2 (h ▸ hp)
    exact ((hp_prime.coprime_iff_not_dvd.mpr fun hd =>
      hpq ((Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hd)).pow_left _).pow_right _
  · intro s₁ hs₁ s₂ hs₂ heq
    have hs₁_sub : s₁ ⊆ n.primeFactors := Finset.mem_powerset.mp hs₁
    have hs₂_sub : s₂ ⊆ n.primeFactors := Finset.mem_powerset.mp hs₂
    ext p
    constructor <;> intro hp
    · have hp_prime := Nat.prime_of_mem_primeFactors (hs₁_sub hp)
      have hfac_pos : 1 ≤ n.factorization p :=
        (hp_prime.dvd_iff_one_le_factorization hpos.ne').mp (Nat.dvd_of_mem_primeFactors (hs₁_sub hp))
      have hdvd : p ∣ ∏ q ∈ s₂, q ^ n.factorization q := by
        rw [← heq]
        exact dvd_trans (dvd_pow_self p (by omega)) (Finset.dvd_prod_of_mem _ hp)
      obtain ⟨q, hq, hpq⟩ := (hp_prime.prime.dvd_finsetProd_iff _).mp hdvd
      have hq_prime := Nat.prime_of_mem_primeFactors (hs₂_sub hq)
      have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp (hp_prime.dvd_of_dvd_pow hpq)
      exact hpeq ▸ hq
    · have hp_prime := Nat.prime_of_mem_primeFactors (hs₂_sub hp)
      have hfac_pos : 1 ≤ n.factorization p :=
        (hp_prime.dvd_iff_one_le_factorization hpos.ne').mp (Nat.dvd_of_mem_primeFactors (hs₂_sub hp))
      have hdvd : p ∣ ∏ q ∈ s₁, q ^ n.factorization q := by
        rw [heq]
        exact dvd_trans (dvd_pow_self p (by omega)) (Finset.dvd_prod_of_mem _ hp)
      obtain ⟨q, hq, hpq⟩ := (hp_prime.prime.dvd_finsetProd_iff _).mp hdvd
      have hq_prime := Nat.prime_of_mem_primeFactors (hs₁_sub hq)
      have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp (hp_prime.dvd_of_dvd_pow hpq)
      exact hpeq ▸ hq
  · intro d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdvd, _⟩, hcop⟩ := hd
    have hd0 : d ≠ 0 := by rintro rfl; exact hpos.ne' (zero_dvd_iff.mp hdvd)
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hdvd hpos.ne'), ?_⟩
    have hfac_eq : ∀ p ∈ d.primeFactors, n.factorization p = d.factorization p := by
      intro p hp
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hpn : p ∣ d := Nat.dvd_of_mem_primeFactors hp
      have hp_ndvd : ¬ p ∣ n / d := fun hnd =>
        hp_prime.not_dvd_one (hcop ▸ Nat.dvd_gcd hpn hnd)
      have hnd0 : n / d ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨hd0, Nat.le_of_dvd hpos hdvd⟩
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
      rw [← hmul, Nat.factorization_mul hd0 hnd0, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hp_ndvd, add_zero]
    rw [Finset.prod_congr rfl (fun p hp => by rw [hfac_eq p hp])]
    exact (Nat.prod_primeFactors_pow_factorization hd0).symm
  · intro _ _; rfl

theorem h1_93700 :
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p ≠ q →
      let S := (n.primeFactors.erase p).erase q
      (1 + p ^ n.factorization p) * (1 + q ^ n.factorization q) *
          (∏ r ∈ S, (1 + r ^ n.factorization r)) =
        2 * p ^ n.factorization p * q ^ n.factorization q *
          (∏ r ∈ S, r ^ n.factorization r) := by
  intro n hup p hp q hq hpq
  obtain ⟨hpos, hprod⟩ := prod_one_add_eq_two_mul hup
  have hq_er : q ∈ n.primeFactors.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
  have hL : (1 + p ^ n.factorization p) * (1 + q ^ n.factorization q) *
      ∏ r ∈ (n.primeFactors.erase p).erase q, (1 + r ^ n.factorization r) =
      ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) := by
    rw [mul_assoc, Finset.mul_prod_erase (n.primeFactors.erase p) (fun r => 1 + r ^ n.factorization r) hq_er,
      Finset.mul_prod_erase n.primeFactors (fun r => 1 + r ^ n.factorization r) hp]
  have hR : p ^ n.factorization p * q ^ n.factorization q *
      ∏ r ∈ (n.primeFactors.erase p).erase q, r ^ n.factorization r = n := by
    rw [mul_assoc, Finset.mul_prod_erase (n.primeFactors.erase p) (fun r => r ^ n.factorization r) hq_er,
      Finset.mul_prod_erase n.primeFactors (fun r => r ^ n.factorization r) hp]
    exact (Nat.prod_primeFactors_pow_factorization hpos.ne').symm
  dsimp only
  rw [hL, hprod]
  linarith [show 2 * p ^ n.factorization p * q ^ n.factorization q *
      ∏ r ∈ (n.primeFactors.erase p).erase q, r ^ n.factorization r =
      2 * (p ^ n.factorization p * q ^ n.factorization q *
        ∏ r ∈ (n.primeFactors.erase p).erase q, r ^ n.factorization r) by ring]

end OMA.P_Erdos1052_erdos_1052_R6_H3_R3_H1_R2_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H3_R3_H1_R2.H1 :=
  OMA.P_Erdos1052_erdos_1052_R6_H3_R3_H1_R2_H1.h1_93700
