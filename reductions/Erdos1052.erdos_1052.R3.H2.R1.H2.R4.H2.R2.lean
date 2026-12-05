import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4
import Mathlib

-- Reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R4.H2.R2 of step Erdos1052.erdos_1052.R3.H2.R1.H2.R4.H2
-- Credit: @Narden91

/-!
# Odd-part prime-power decomposition and Subbarao-Warren 2-adic balance for unitary perfect numbers

Reduces `OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4.H2` (uniform boundedness of the odd part
`n / 2 ^ padicValNat 2 n` of unitary perfect numbers with at least four distinct prime factors)
to two independent finiteness milestones on odd prime factors (orthogonal to `R1`, which bounds
the quotient `m = n / 2^v_2(n)` via a generic `m ≤ B ^ ω(m)` lemma without using unitary-divisor
structure):

1. `H1`: Uniform upper bound `p ≤ P` on every odd prime factor `p ∣ n` of a unitary perfect
   number `n` with `4 ≤ n.primeFactors.card`.
2. `H2`: Uniform upper bound `n.factorization p ≤ E` on every odd prime exponent `v_p(n)` of
   a unitary perfect number `n` with `4 ≤ n.primeFactors.card`.

Both `H1` and `H2` are strictly implied by the target `R4.H2` (every odd prime power
`p ^ (n.factorization p)` divides `n / 2 ^ padicValNat 2 n ≤ M`), so `H1 ∧ H2 ↔ target`.

Inside `section Helpers` and `main`, we prove unconditionally:
- Exact unitary-divisor bijection between `n.primeFactors.powerset` and the unitary divisors
  `{d ∈ Finset.Icc 1 n | d ∣ n ∧ d.Coprime (n / d)}`, yielding the multiplicative identity
  `∏ p ∈ n.primeFactors, (1 + p ^ (n.factorization p)) = 2 * n` for every unitary perfect `n`.
- Subbarao-Warren 2-adic valuation balance: every odd prime factor contributes a factor of `2`
  to `1 + p ^ (n.factorization p)`, forcing `2 ^ (n.primeFactors.erase 2).card ∣ 2 * n`,
  `(n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1`, hence `2 ≤ padicValNat 2 n` (`4 ∣ n`)
  and `2 ∈ n.primeFactors` whenever `4 ≤ n.primeFactors.card`.
- Exact odd-part prime-power factorization
  `n / 2 ^ padicValNat 2 n = ∏ p ∈ n.primeFactors.erase 2, p ^ (n.factorization p)` and
  explicit computable bound `M = ∏ p ∈ (Finset.range (P + 1)).filter (fun p => p.Prime ∧ p ≠ 2), p ^ E`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R2

open Finset Nat

/-- Uniform upper bound on every odd prime factor of a unitary perfect number with at least
four distinct prime factors. -/
def H1 : Prop :=
  ∃ P : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ n.primeFactors.card →
    ∀ p ∈ n.primeFactors, p ≠ 2 → p ≤ P

/-- Uniform upper bound on every odd prime exponent of a unitary perfect number with at least
four distinct prime factors. -/
def H2 : Prop :=
  ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ n.primeFactors.card →
    ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p ≤ E

section Helpers

private lemma prod_primePow_dvd_self {n : ℕ} (hn : n ≠ 0) {T : Finset ℕ}
    (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ (n.factorization p)) * (∏ p ∈ n.primeFactors \ T, p ^ (n.factorization p)) = n := by
  have hpart : T ∪ (n.primeFactors \ T) = n.primeFactors := Finset.union_sdiff_of_subset hT
  have hdisj : Disjoint T (n.primeFactors \ T) := Finset.disjoint_sdiff
  rw [← Finset.prod_union hdisj, hpart]
  have hfac := Nat.prod_factorization_pow_eq_self hn
  simpa [Finsupp.prod, Nat.support_factorization] using hfac

private lemma prime_dvd_prod_primePow_iff {n : ℕ} {T : Finset ℕ}
    (hT : T ⊆ n.primeFactors) {q : ℕ} (hq : q.Prime) :
    q ∣ ∏ p ∈ T, p ^ (n.factorization p) ↔ q ∈ T := by
  constructor
  · intro hdvd
    obtain ⟨p, hpT, hqp⟩ := (hq.prime.dvd_finsetProd_iff _).mp hdvd
    have hq_dvd_p : q ∣ p := hq.dvd_of_dvd_pow hqp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (hT hpT)
    have hEq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp_prime).mp hq_dvd_p
    exact hEq ▸ hpT
  · intro hqT
    have hq_pos : 0 < n.factorization q :=
      Nat.Prime.factorization_pos_of_dvd hq
        (Nat.mem_primeFactors.mp (hT hqT)).2.2
        (Nat.dvd_of_mem_primeFactors (hT hqT))
    exact dvd_trans (dvd_pow_self q hq_pos.ne') (Finset.dvd_prod_of_mem _ hqT)

private lemma unitary_divisors_sum_eq_prod {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ (Finset.Icc 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d)), d =
      ∏ p ∈ n.primeFactors, (1 + p ^ (n.factorization p)) := by
  classical
  rw [Finset.prod_one_add]
  symm
  refine Finset.sum_bij (fun T _ => ∏ p ∈ T, p ^ (n.factorization p)) ?_ ?_ ?_ ?_
  · intro T hT
    have hTsub : T ⊆ n.primeFactors := Finset.mem_powerset.mp hT
    have hmul := prod_primePow_dvd_self hn.ne' hTsub
    set d := ∏ p ∈ T, p ^ (n.factorization p)
    set e := ∏ p ∈ n.primeFactors \ T, p ^ (n.factorization p)
    have hd_pos : 0 < d := Finset.prod_pos fun p hp =>
      pow_pos (Nat.prime_of_mem_primeFactors (hTsub hp)).pos _
    have hd_dvd : d ∣ n := ⟨e, hmul.symm⟩
    have hd_le : d ≤ n := Nat.le_of_dvd hn hd_dvd
    have hdiv : n / d = e := by
      rw [← hmul, Nat.mul_div_cancel_left _ hd_pos]
    have hcop : d.Coprime (n / d) := by
      rw [hdiv]
      refine Nat.coprime_of_dvd fun q hq hqd hqe => ?_
      have hqT : q ∈ T := (prime_dvd_prod_primePow_iff hTsub hq).mp hqd
      have hqS : q ∈ n.primeFactors \ T :=
        (prime_dvd_prod_primePow_iff Finset.sdiff_subset hq).mp hqe
      exact (Finset.mem_sdiff.mp hqS).2 hqT
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩, hd_dvd, hcop⟩
  · intro T₁ hT₁ T₂ hT₂ hEq
    have hsub1 : T₁ ⊆ n.primeFactors := Finset.mem_powerset.mp hT₁
    have hsub2 : T₂ ⊆ n.primeFactors := Finset.mem_powerset.mp hT₂
    ext q
    constructor
    · intro hq1
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (hsub1 hq1)
      have hdvd1 : q ∣ ∏ p ∈ T₁, p ^ (n.factorization p) :=
        (prime_dvd_prod_primePow_iff hsub1 hq_prime).mpr hq1
      rw [hEq] at hdvd1
      exact (prime_dvd_prod_primePow_iff hsub2 hq_prime).mp hdvd1
    · intro hq2
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (hsub2 hq2)
      have hdvd2 : q ∣ ∏ p ∈ T₂, p ^ (n.factorization p) :=
        (prime_dvd_prod_primePow_iff hsub2 hq_prime).mpr hq2
      rw [← hEq] at hdvd2
      exact (prime_dvd_prod_primePow_iff hsub1 hq_prime).mp hdvd2
  · intro d hd
    obtain ⟨hdIcc, hd_dvd, hd_cop⟩ := Finset.mem_filter.mp hd
    have hd_pos : 0 < d := (Finset.mem_Icc.mp hdIcc).1
    let T := n.primeFactors.filter (fun p => p ∣ d)
    refine ⟨T, Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    have hd_fac := Nat.prod_factorization_pow_eq_self hd_pos.ne'
    have hpf_eq : d.primeFactors = T := by
      ext p
      simp only [T, Finset.mem_filter, Nat.mem_primeFactors]
      constructor
      · rintro ⟨hp, hpd, _⟩
        exact ⟨⟨hp, dvd_trans hpd hd_dvd, hn.ne'⟩, hpd⟩
      · rintro ⟨⟨hp, _, _⟩, hpd⟩
        exact ⟨hp, hpd, hd_pos.ne'⟩
    have hval_eq : ∀ p ∈ T, n.factorization p = d.factorization p := by
      intro p hpT
      obtain ⟨hpn, hpd⟩ := Finset.mem_filter.mp hpT
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hpn
      have hnot : ¬ p ∣ n / d := fun hpq =>
        hp_prime.not_dvd_one (hd_cop.gcd_eq_one ▸ Nat.dvd_gcd hpd hpq)
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
      have hq_ne : n / d ≠ 0 := fun h0 => by rw [h0, mul_zero] at hmul; exact hn.ne' hmul.symm
      rw [← hmul, Nat.factorization_mul hd_pos.ne' hq_ne, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hnot, add_zero]
    rw [← hd_fac]
    simpa [Finsupp.prod, Nat.support_factorization, hpf_eq] using
      Finset.prod_congr rfl fun p hp => by rw [hval_eq p hp]
  · intro _ _; rfl

private lemma unitary_perfect_prod_eq {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ (n.factorization p)) = 2 * n := by
  classical
  have hpos : 0 < n := hn.2
  have hunion : (Finset.Icc 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d)) =
      insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Erdos1052.properUnitaryDivisors, Finset.mem_insert, Finset.mem_filter,
      Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1, hle⟩, hdvd, hcop⟩
      rcases eq_or_lt_of_le hle with rfl | hlt
      · left; rfl
      · right; exact ⟨⟨h1, hlt⟩, hdvd, hcop⟩
    · rintro (rfl | ⟨⟨h1, hlt⟩, hdvd, hcop⟩)
      · refine ⟨⟨hpos, le_rfl⟩, dvd_rfl, ?_⟩
        rw [Nat.div_self hpos]
        exact Nat.coprime_one_right _
      · exact ⟨⟨h1, hlt.le⟩, hdvd, hcop⟩
  have hnot : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  rw [← unitary_divisors_sum_eq_prod hpos, hunion, Finset.sum_insert hnot, hn.1]
  omega

private lemma subbarao_warren_two_val {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 := by
  have hpos : 0 < n := hn.2
  have hprod := unitary_perfect_prod_eq hn
  have hodd_even : ∀ p ∈ n.primeFactors.erase 2, 2 ∣ 1 + p ^ (n.factorization p) := by
    intro p hp
    obtain ⟨hp2, hpn⟩ := Finset.mem_erase.mp hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hpn
    have hp_odd : Odd p := hp_prime.odd_of_ne_two hp2
    have hpow_odd : Odd (p ^ (n.factorization p)) := hp_odd.pow
    exact even_iff_two_dvd.mp (Odd.add_odd odd_one hpow_odd)
  have hpow_dvd_odd :
      2 ^ (n.primeFactors.erase 2).card ∣
        ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ (n.factorization p)) := by
    have h1 : (∏ _p ∈ n.primeFactors.erase 2, (2 : ℕ)) ∣
        ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ (n.factorization p)) :=
      Finset.prod_dvd_prod_of_dvd _ _ hodd_even
    simpa using h1
  have hsub_dvd :
      (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ (n.factorization p))) ∣
        ∏ p ∈ n.primeFactors, (1 + p ^ (n.factorization p)) :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset 2 n.primeFactors)
  have hdvd_2n : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
    rw [← hprod]
    exact dvd_trans hpow_dvd_odd hsub_dvd
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle := (padicValNat_dvd_iff_le (show 2 * n ≠ 0 by omega)).mp hdvd_2n
  rw [padicValNat.mul (by norm_num) hpos.ne', padicValNat.self (by norm_num)] at hle
  omega

private lemma odd_part_eq_prod_erase_two {n : ℕ} (hn : n ≠ 0) (h2 : 2 ∈ n.primeFactors) :
    n / 2 ^ padicValNat 2 n = ∏ p ∈ n.primeFactors.erase 2, p ^ (n.factorization p) := by
  have h2val : n.factorization 2 = padicValNat 2 n :=
    Nat.factorization_def n Nat.prime_two
  have hfac : ∏ p ∈ n.primeFactors, p ^ (n.factorization p) = n := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
  have hmul : 2 ^ (n.factorization 2) * ∏ p ∈ n.primeFactors.erase 2, p ^ (n.factorization p) = n := by
    rw [Finset.mul_prod_erase n.primeFactors (fun p => p ^ (n.factorization p)) h2, hfac]
  rw [h2val] at hmul
  have hdiv := Nat.mul_div_cancel_left
    (∏ p ∈ n.primeFactors.erase 2, p ^ (n.factorization p))
    (pow_pos (by norm_num : 0 < 2) (padicValNat 2 n))
  rwa [hmul] at hdiv

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4.H2 := by
  rintro ⟨P, hP⟩ ⟨E, hE⟩
  let Q : Finset ℕ := (Finset.range (P + 1)).filter (fun p => p.Prime ∧ p ≠ 2)
  refine ⟨∏ p ∈ Q, p ^ E, ?_⟩
  intro n hn hcard
  have hpos : 0 < n := hn.2
  have hsw := subbarao_warren_two_val hn
  have herase_ge : 3 ≤ (n.primeFactors.erase 2).card := by
    have hle : n.primeFactors.card - 1 ≤ (n.primeFactors.erase 2).card := by
      by_cases h2 : 2 ∈ n.primeFactors
      · rw [Finset.card_erase_of_mem h2]
      · rw [Finset.erase_eq_of_notMem h2]; omega
    omega
  have hval2_ge : 2 ≤ padicValNat 2 n := by omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2_dvd : 2 ∣ n := by
    have hd : 2 ^ 1 ∣ n := (padicValNat_dvd_iff_le hpos.ne').mpr (by omega)
    simpa using hd
  have h2_mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2_dvd, hpos.ne'⟩
  have hsub : n.primeFactors.erase 2 ⊆ Q := by
    intro p hp
    obtain ⟨hp2, hpn⟩ := Finset.mem_erase.mp hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hpn
    have hp_le : p ≤ P := hP n hn hcard p hpn hp2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp_prime, hp2⟩
  rw [odd_part_eq_prod_erase_two hpos.ne' h2_mem]
  calc
    ∏ p ∈ n.primeFactors.erase 2, p ^ (n.factorization p)
        ≤ ∏ p ∈ n.primeFactors.erase 2, p ^ E := by
          refine Finset.prod_le_prod' fun p hp => ?_
          obtain ⟨hp2, hpn⟩ := Finset.mem_erase.mp hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hpn).pos (hE n hn hcard p hpn hp2)
    _ ≤ ∏ p ∈ Q, p ^ E := by
          refine Finset.prod_le_prod_of_subset_of_one_le' hsub fun p hpQ _ => ?_
          exact Nat.one_le_pow E p (Finset.mem_filter.mp hpQ).2.1.pos

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R2
