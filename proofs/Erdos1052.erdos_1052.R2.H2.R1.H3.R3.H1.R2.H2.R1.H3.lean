import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R2_H2_R1
import Mathlib

open Finset
open scoped BigOperators

private lemma prod_one_add_primeFactors_eq_sum_unitary {n : ℕ} (hn : 0 < n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
      ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d := by
  classical
  rw [Finset.prod_one_add]
  refine Finset.sum_bij (fun A _ => ∏ p ∈ A, p ^ n.factorization p) ?_ ?_ ?_ ?_
  · intro A hA
    have hAsub : A ⊆ n.primeFactors := Finset.mem_powerset.mp hA
    have hprod_all : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
      rw [← Nat.support_factorization]
      exact Nat.factorization_prod_pow_eq_self hn.ne'
    have hmul : (∏ p ∈ A, p ^ n.factorization p) *
        (∏ p ∈ n.primeFactors \ A, p ^ n.factorization p) = n := by
      rw [mul_comm, Finset.prod_sdiff hAsub, hprod_all]
    have hposA : 0 < ∏ p ∈ A, p ^ n.factorization p := by
      refine Finset.prod_pos fun p hp => pow_pos ?_ _
      exact (Nat.prime_of_mem_primeFactors (hAsub hp)).pos
    have hdvd : (∏ p ∈ A, p ^ n.factorization p) ∣ n := ⟨_, hmul.symm⟩
    have hdiv : n / (∏ p ∈ A, p ^ n.factorization p) =
        ∏ p ∈ n.primeFactors \ A, p ^ n.factorization p := by
      calc n / (∏ p ∈ A, p ^ n.factorization p)
          = ((∏ p ∈ A, p ^ n.factorization p) *
              ∏ p ∈ n.primeFactors \ A, p ^ n.factorization p) /
              (∏ p ∈ A, p ^ n.factorization p) := congrArg (· / _) hmul.symm
        _ = ∏ p ∈ n.primeFactors \ A, p ^ n.factorization p :=
            Nat.mul_div_cancel_left _ hposA
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hn.ne'⟩, ?_⟩
    rw [hdiv]
    refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
    have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors (hAsub hp)
    have hqPrime : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1
    have hpq : p ≠ q := fun h => (Finset.mem_sdiff.mp hq).2 (h ▸ hp)
    exact ((hpPrime.coprime_iff_not_dvd.mpr fun h =>
      hpq ((Nat.prime_dvd_prime_iff_eq hpPrime hqPrime).mp h)).pow_left _).pow_right _
  · intro A hA B hB hEq
    have hAsub : A ⊆ n.primeFactors := Finset.mem_powerset.mp hA
    have hBsub : B ⊆ n.primeFactors := Finset.mem_powerset.mp hB
    have hdvd_iff : ∀ (S : Finset ℕ), S ⊆ n.primeFactors → ∀ p : ℕ, p.Prime →
        (p ∣ ∏ q ∈ S, q ^ n.factorization q ↔ p ∈ S) := by
      intro S hS p hp
      constructor
      · intro hpd
        obtain ⟨q, hqS, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpd
        have hqP : q.Prime := Nat.prime_of_mem_primeFactors (hS hqS)
        have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqP).mp (hp.dvd_of_dvd_pow hpq)
        exact hpeq ▸ hqS
      · intro hpS
        have hv : 1 ≤ n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (hS hpS))
        have h1 : p ∣ p ^ n.factorization p := dvd_pow_self p (by omega)
        exact dvd_trans h1 (Finset.dvd_prod_of_mem _ hpS)
    ext p
    by_cases hp : p.Prime
    · rw [← hdvd_iff A hAsub p hp, ← hdvd_iff B hBsub p hp, hEq]
    · constructor
      · intro h; exact absurd (Nat.prime_of_mem_primeFactors (hAsub h)) hp
      · intro h; exact absurd (Nat.prime_of_mem_primeFactors (hBsub h)) hp
  · intro d hd
    have hmem := Finset.mem_filter.mp hd
    have hdvd : d ∣ n := (Nat.mem_divisors.mp hmem.1).1
    have hcop : d.Coprime (n / d) := hmem.2
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn
    have hq_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hdvd) hd_pos
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hdvd hn.ne'), ?_⟩
    have hfact : ∀ p ∈ d.primeFactors, n.factorization p = d.factorization p := by
      intro p hp
      have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
      have hpnd : ¬ (p ∣ n / d) := fun h => by
        have h1 : p ∣ Nat.gcd d (n / d) := Nat.dvd_gcd hpd h
        rw [hcop.gcd_eq_one] at h1
        exact hpPrime.not_dvd_one h1
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
      rw [← hmul, Nat.factorization_mul hd_pos.ne' hq_pos.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hpnd, add_zero]
    rw [Finset.prod_congr rfl fun p hp => by rw [hfact p hp], ← Nat.support_factorization]
    exact Nat.factorization_prod_pow_eq_self hd_pos.ne'
  · intro _ _; rfl

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R2_H2_R1.H3 := by
  intro n hup
  refine ⟨hup.2, ?_⟩
  have hn : 0 < n := hup.2
  rw [prod_one_add_primeFactors_eq_sum_unitary hn]
  have hset : n.divisors.filter (fun d => d.Coprime (n / d)) =
      insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
      Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hdvd, -⟩, hcop⟩
      by_cases hdn : d = n
      · exact Or.inl hdn
      · right
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn
        have hd_le : d ≤ n := Nat.le_of_dvd hn hdvd
        exact ⟨⟨hd_pos, lt_of_le_of_ne hd_le hdn⟩, hdvd, hcop⟩
    · rintro (rfl | ⟨⟨_, _⟩, hdvd, hcop⟩)
      · refine ⟨⟨dvd_rfl, hn.ne'⟩, ?_⟩
        rw [Nat.div_self hn]
        exact Nat.coprime_one_right _
      · exact ⟨⟨hdvd, hn.ne'⟩, hcop⟩
  have hnotmem : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  rw [hset, Finset.sum_insert hnotmem, hup.1, two_mul]
