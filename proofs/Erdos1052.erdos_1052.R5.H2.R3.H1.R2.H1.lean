import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R3_H1_R2

/-! Proof of Erdos1052.erdos_1052.R5.H2.R3.H1.R2.H1. -/

namespace OMA.P_Erdos1052_erdos_1052_R5_H2_R3_H1_R2_H1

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

private lemma cofactor_unitary {n q : ℕ} (hup : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors) :
    let x := q ^ n.factorization q
    let m := n / x
    0 < m ∧ m * x = n ∧ m.Coprime q ∧
      (q ≠ 2 → padicValNat 2 m = padicValNat 2 n) ∧
      (1 + x) * (∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)) = 2 * n := by
  obtain ⟨hpos, hprod⟩ := prod_one_add_eq_two_mul hup
  have hqp := Nat.prime_of_mem_primeFactors hq
  set x := q ^ n.factorization q with hx_def
  set m := n / x with hm_def
  have hx_pos : 0 < x := pow_pos hqp.pos _
  have hx_dvd : x ∣ n := Nat.ordProj_dvd n q
  have hmx : m * x = n := Nat.div_mul_cancel hx_dvd
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_eq0 : m = 0 := Nat.eq_zero_of_not_pos hm0
    rw [hm_eq0, zero_mul] at hmx
    omega
  have hfac_add : ∀ p, n.factorization p = m.factorization p + x.factorization p := by
    intro p
    rw [← hmx, Nat.factorization_mul hm_pos.ne' hx_pos.ne', Finsupp.add_apply]
  have hq_ndvd : ¬ q ∣ m := by
    intro hd
    have h1 : 1 ≤ m.factorization q := (hqp.dvd_iff_one_le_factorization hm_pos.ne').mp hd
    have h2 : x.factorization q = n.factorization q := by
      rw [hx_def, Nat.Prime.factorization_pow hqp, Finsupp.single_eq_same]
    have h3 := hfac_add q
    omega
  have hcop : m.Coprime q := (hqp.coprime_iff_not_dvd.mpr hq_ndvd).symm
  have hv2 : q ≠ 2 → padicValNat 2 m = padicValNat 2 n := by
    intro hq2
    have h2ndvd : ¬ 2 ∣ x := fun h2 =>
      hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hqp).mp (Nat.prime_two.dvd_of_dvd_pow h2)).symm
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [← hmx, padicValNat.mul hm_pos.ne' hx_pos.ne',
      padicValNat.eq_zero_of_not_dvd h2ndvd, add_zero]
  have hpf_eq : m.primeFactors = n.primeFactors.erase q := by
    ext p
    simp only [Finset.mem_erase, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hpp, hpm, _⟩
      have hpq : p ≠ q := fun h => hq_ndvd (h ▸ hpm)
      exact ⟨hpq, hpp, dvd_trans hpm ⟨x, hmx.symm⟩, hpos.ne'⟩
    · rintro ⟨hpq, hpp, hpn, _⟩
      refine ⟨hpp, ?_, hm_pos.ne'⟩
      have hcop_px : p.Coprime x :=
        (hpp.coprime_iff_not_dvd.mpr fun h => hpq ((Nat.prime_dvd_prime_iff_eq hpp hqp).mp h)).pow_right _
      rw [← hmx] at hpn
      exact hcop_px.dvd_of_dvd_mul_right hpn
  have hfac_eq : ∀ p ∈ n.primeFactors.erase q, m.factorization p = n.factorization p := by
    intro p hp
    have hpq : p ≠ q := (Finset.mem_erase.mp hp).1
    have hxp : x.factorization p = 0 := by
      rw [hx_def, Nat.Prime.factorization_pow hqp, Finsupp.single_eq_of_ne hpq]
    have := hfac_add p
    omega
  have hprod_m : (1 + x) * ∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p) = 2 * n := by
    rw [hpf_eq, Finset.prod_congr rfl (fun p hp => by rw [hfac_eq p hp])]
    rw [hx_def, Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) hq]
    exact hprod
  exact ⟨hm_pos, hmx, hcop, hv2, hprod_m⟩

theorem h1_93609 :
    ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n → q.Prime → 5 ≤ q →
      q ∣ n → n.factorization q = 1 →
      let m := n / q
      let s := ∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)
      m.Coprime q ∧ padicValNat 2 m = padicValNat 2 n ∧
        0 < 2 * m - s ∧ s = q * (2 * m - s) := by
  intro n q hup hqp hq5 hqn hfac
  have hn_pos : 0 < n := hup.2
  have hqmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqn, hn_pos.ne'⟩
  have hc := cofactor_unitary hup hqmem
  dsimp only at hc
  rw [hfac, pow_one] at hc
  obtain ⟨hm_pos, hmx, hcop, hv2, hprod_m⟩ := hc
  dsimp only
  set m := n / q
  set s := ∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)
  have hs_pos : 0 < s := Finset.prod_pos fun p _ => by omega
  have heq : (1 + q) * s = 2 * (m * q) := by rw [hmx]; exact hprod_m
  have hs_le : s < 2 * m := by nlinarith
  refine ⟨hcop, hv2 (by omega), by omega, ?_⟩
  have hmul : q * (2 * m - s) = s := by
    zify [hs_le.le]
    linarith [show (1 + (q : ℤ)) * (s : ℤ) = 2 * ((m : ℤ) * (q : ℤ)) by exact_mod_cast heq]
  exact hmul.symm

end OMA.P_Erdos1052_erdos_1052_R5_H2_R3_H1_R2_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H1_R2.H1 :=
  OMA.P_Erdos1052_erdos_1052_R5_H2_R3_H1_R2_H1.h1_93609
