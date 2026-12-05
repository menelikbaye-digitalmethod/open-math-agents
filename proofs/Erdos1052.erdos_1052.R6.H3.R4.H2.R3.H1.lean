import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R4_H2_R3

/-! Proof of Erdos1052.erdos_1052.R6.H3.R4.H2.R3.H1. -/

namespace OMA.P_Erdos1052_erdos_1052_R6_H3_R4_H2_R3_H1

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

private lemma prod_mod_const (s : Finset ℕ) (f : ℕ → ℕ) (c m : ℕ)
    (h : ∀ x ∈ s, f x % m = c % m) :
    (∏ x ∈ s, f x) % m = (c ^ s.card) % m := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.card_insert_of_notMem hat, pow_succ',
      Nat.mul_mod, h a (Finset.mem_insert_self a t),
      ih (fun x hx => h x (Finset.mem_insert_of_mem hx)),
      Nat.mul_mod c (c ^ t.card) m]

theorem h1_93722 :
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → Even (padicValNat 2 n) →
      0 < padicValNat 2 n →
      (∀ p ∈ n.primeFactors.erase 2, p ^ n.factorization p % 6 = 1) →
      Even (n.primeFactors.erase 2).card := by
  intro n hup hev ha_pos hmod6
  obtain ⟨hpos, hprod⟩ := prod_one_add_eq_two_mul hup
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, hpos.ne'⟩
    exact (Nat.prime_two.dvd_iff_one_le_factorization hpos.ne').mpr (by omega)
  have h2a_mod3 : (2 ^ n.factorization 2) % 3 = 1 := by
    rw [hfac2]
    rcases hev with ⟨m, hm⟩
    rw [hm, ← two_mul, pow_mul, Nat.pow_mod]
    norm_num
  have hodd_prod_mod3 : (∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p) % 3 = 1 := by
    have h1 : ∀ p ∈ n.primeFactors.erase 2, (p ^ n.factorization p) % 3 = 1 % 3 := fun p hp => by
      have := hmod6 p hp; omega
    simpa using prod_mod_const (n.primeFactors.erase 2) (fun p => p ^ n.factorization p) 1 3 h1
  have hn_mod3 : n % 3 = 1 := by
    have hsplit : 2 ^ n.factorization 2 * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p = n := by
      rw [Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2mem]
      exact (Nat.prod_primeFactors_pow_factorization hpos.ne').symm
    rw [← hsplit, Nat.mul_mod, h2a_mod3, hodd_prod_mod3]
  have hL_mod3 : (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) % 3 =
      (2 ^ (n.primeFactors.erase 2).card) % 3 := by
    have h2 : ∀ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) % 3 = 2 % 3 := fun p hp => by
      have := hmod6 p hp; omega
    exact prod_mod_const (n.primeFactors.erase 2) (fun p => 1 + p ^ n.factorization p) 2 3 h2
  have hprod_split : (1 + 2 ^ n.factorization 2) *
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) = 2 * n := by
    rw [Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem]
    exact hprod
  have h2k_mod3 : (2 ^ (n.primeFactors.erase 2).card) % 3 = 1 := by
    have h := congrArg (· % 3) hprod_split
    rw [Nat.mul_mod, Nat.mul_mod 2 n 3, hn_mod3, hL_mod3] at h
    have h12 : (1 + 2 ^ n.factorization 2) % 3 = 2 := by omega
    rw [h12] at h
    omega
  by_contra hnot
  have hodd : Odd (n.primeFactors.erase 2).card := Nat.not_even_iff_odd.mp hnot
  rcases hodd with ⟨m, hm⟩
  rw [hm, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod] at h2k_mod3
  norm_num at h2k_mod3

end OMA.P_Erdos1052_erdos_1052_R6_H3_R4_H2_R3_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H3_R4_H2_R3.H1 :=
  OMA.P_Erdos1052_erdos_1052_R6_H3_R4_H2_R3_H1.h1_93722
