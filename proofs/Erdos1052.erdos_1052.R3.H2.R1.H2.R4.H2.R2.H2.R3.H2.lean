import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R2_H2_R3
import Mathlib

namespace A6Tr

open scoped BigOperators

/-! unitary divisor sum = ∏ (1 + p ^ e) (from a merged Erdos1052 proof) -/

private lemma od_ppe (n : ℕ) (hn : n ≠ 0) : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  rw [← Nat.support_factorization]
  first
    | exact Nat.factorization_prod_pow_eq_self hn
    | exact Nat.prod_factorization_pow_eq_self hn

private lemma od_g_pf (e : ℕ → ℕ) : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → (∀ p ∈ T, e p ≠ 0) →
    (∏ p ∈ T, p ^ e p).primeFactors = T := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro _ _; simp
  | @insert a T ha ih =>
    intro hT he
    have hap : a.Prime := hT a (Finset.mem_insert_self a T)
    have hT' : ∀ p ∈ T, p.Prime := fun p hp => hT p (Finset.mem_insert_of_mem hp)
    have he' : ∀ p ∈ T, e p ≠ 0 := fun p hp => he p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert ha, Nat.primeFactors_mul (pow_ne_zero _ hap.ne_zero)
      (Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hT' p hp).ne_zero),
      Nat.primeFactors_pow _ (he a (Finset.mem_insert_self a T)), hap.primeFactors, ih hT' he']
    exact (Finset.insert_eq a T).symm

private lemma od_usum (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ Erdos1052.properUnitaryDivisors n, d + n =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  classical
  have hn0 : n ≠ 0 := hn.ne'
  have hPp : ∀ p ∈ n.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hPe : ∀ p ∈ n.primeFactors, n.factorization p ≠ 0 := fun p hp => by
    have h := Nat.mem_primeFactors.mp hp
    exact (h.1.factorization_pos_of_dvd h.2.2 h.2.1).ne'
  have hU : ∑ d ∈ Erdos1052.properUnitaryDivisors n, d + n =
      ∑ d ∈ (Finset.Icc 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d)), d := by
    have hins : (Finset.Icc 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d)) =
        insert n (Erdos1052.properUnitaryDivisors n) := by
      unfold Erdos1052.properUnitaryDivisors
      rw [← Finset.Ico_insert_right hn, Finset.filter_insert,
        if_pos ⟨dvd_rfl, by rw [Nat.div_self hn]; exact Nat.coprime_one_right n⟩]
    rw [hins, Finset.sum_insert (by simp [Erdos1052.properUnitaryDivisors]), add_comm]
  have key : ∑ T ∈ n.primeFactors.powerset, ∏ p ∈ T, p ^ n.factorization p =
      ∑ d ∈ (Finset.Icc 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d)), d := by
    refine Finset.sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
      ?_ ?_ ?_ ?_ ?_
    · intro T hT
      try simp only [Finset.mem_coe] at hT ⊢
      have hT' : T ⊆ n.primeFactors := Finset.mem_powerset.mp hT
      have hsd := Finset.prod_sdiff (f := fun p => p ^ n.factorization p) hT'
      rw [od_ppe n hn0] at hsd
      have hapos : 0 < ∏ p ∈ T, p ^ n.factorization p :=
        Finset.prod_pos fun p hp => pow_pos (hPp p (hT' hp)).pos _
      have hdvd : (∏ p ∈ T, p ^ n.factorization p) ∣ n := Dvd.intro_left _ hsd
      have hdiv : n / ∏ p ∈ T, p ^ n.factorization p =
          ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p :=
        Nat.div_eq_of_eq_mul_left hapos hsd.symm
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hapos, Nat.le_of_dvd hn hdvd⟩, hdvd, ?_⟩
      rw [hdiv]
      refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
      have hq' := Finset.mem_sdiff.mp hq
      exact Nat.coprime_pow_primes _ _ (hPp p (hT' hp)) (hPp q hq'.1)
        (fun h => hq'.2 (h ▸ hp))
    · intro d hd
      try simp only [Finset.mem_coe] at hd ⊢
      have hd' := Finset.mem_filter.mp hd
      exact Finset.mem_powerset.mpr (Nat.primeFactors_mono hd'.2.1 hn0)
    · intro T hT
      try simp only [Finset.mem_coe] at hT
      have hT' : T ⊆ n.primeFactors := Finset.mem_powerset.mp hT
      exact od_g_pf n.factorization T (fun p hp => hPp p (hT' hp)) (fun p hp => hPe p (hT' hp))
    · intro d hd
      try simp only [Finset.mem_coe] at hd
      obtain ⟨hd1, hdn, hcop⟩ := Finset.mem_filter.mp hd
      have hd1' := (Finset.mem_Icc.mp hd1).1
      have hd0 : d ≠ 0 := by omega
      have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hdn) (by omega)).ne'
      have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hdn).symm
      have hfe : ∀ p ∈ d.primeFactors, n.factorization p = d.factorization p := by
        intro p hp
        have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hnot : ¬ p ∣ n / d := by
          intro h
          have h1 := Nat.dvd_gcd hpd h
          rw [Nat.Coprime.gcd_eq_one hcop] at h1
          exact hpp.one_lt.ne' (Nat.dvd_one.mp h1)
        conv_lhs => rw [hnd]
        rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hnot, add_zero]
      calc ∏ p ∈ d.primeFactors, p ^ n.factorization p
          = ∏ p ∈ d.primeFactors, p ^ d.factorization p :=
            Finset.prod_congr rfl (fun p hp => by rw [hfe p hp])
        _ = d := od_ppe d hd0
    · intro T _
      rfl
  rw [hU, ← key, Finset.prod_one_add]

private lemma od_upf_iff : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n ↔
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  intro n
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    rw [← od_usum n h2, h1]
    ring
  · rintro ⟨h2, h3⟩
    refine ⟨?_, h2⟩
    have := od_usum n h2
    omega


theorem prod_ne_zero (n : ℕ) : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun q _ => by omega)

/-- the `p`-part of the unitary product, for a prime `p` -/
theorem fact_prod (n p : ℕ) :
    (∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q)).factorization p =
      ∑ q ∈ n.primeFactors, (1 + q ^ n.factorization q).factorization p := by
  rw [Nat.factorization_prod (fun q _ => by omega), Finsupp.finsetSum_apply]

theorem v2_sum (n : ℕ) (hpos : 0 < n)
    (hprod : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n) :
    ∑ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q).factorization 2 =
      n.factorization 2 + 1 := by
  have hv := congrArg (fun m : ℕ => m.factorization 2) hprod
  rw [fact_prod, Nat.factorization_mul (by norm_num) hpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self] at hv
  by_cases h2 : 2 ∈ n.primeFactors
  · rw [← Finset.add_sum_erase _ _ h2] at hv
    have hodd : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      have hpos2 : 0 < n.factorization 2 := by
        have h' := Nat.mem_primeFactors.mp h2
        exact h'.1.factorization_pos_of_dvd h'.2.2 h'.2.1
      have h2p : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 hpos2.ne'
      intro hd
      have : 2 ∣ 1 := (Nat.dvd_add_left h2p).mp hd
      omega
    rw [hodd, zero_add] at hv
    omega
  · rw [Finset.erase_eq_of_notMem h2]
    omega

theorem odd_term_pos (n q : ℕ) (hq : q ∈ n.primeFactors.erase 2) :
    1 ≤ (1 + q ^ n.factorization q).factorization 2 := by
  have hq' := Finset.mem_erase.mp hq
  have hqp := Nat.prime_of_mem_primeFactors hq'.2
  have hodd : Odd q := hqp.eq_two_or_odd'.resolve_left hq'.1
  have hev : 2 ∣ 1 + q ^ n.factorization q := even_iff_two_dvd.mp (odd_one.add_odd hodd.pow)
  exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp hev

theorem bounds (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (h4 : 4 ≤ n.primeFactors.card)
    (p : ℕ) (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) :
    2 ≤ padicValNat 2 n ∧ (1 + p ^ n.factorization p) ∣ 2 * n ∧
      padicValNat 2 (1 + p ^ n.factorization p) + (n.primeFactors.erase 2).card ≤
        padicValNat 2 n + 2 := by
  obtain ⟨hpos, hprod⟩ := (od_upf_iff n).mp hn
  have hsum := v2_sum n hpos hprod
  have hpO : p ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨hp2, hp⟩
  rw [← Finset.add_sum_erase _ _ hpO] at hsum
  have hrest : ((n.primeFactors.erase 2).erase p).card ≤
      ∑ q ∈ (n.primeFactors.erase 2).erase p, (1 + q ^ n.factorization q).factorization 2 := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum (fun q hq => odd_term_pos n q (Finset.mem_of_mem_erase hq))
  have hcard := Finset.card_erase_of_mem hpO
  have hcardO : n.primeFactors.card ≤ (n.primeFactors.erase 2).card + 1 := by
    have := Finset.pred_card_le_card_erase (s := n.primeFactors) (a := 2)
    omega
  have hcO : 1 ≤ (n.primeFactors.erase 2).card := Finset.card_pos.mpr ⟨p, hpO⟩
  have hpterm := odd_term_pos n p hpO
  rw [← Nat.factorization_def _ Nat.prime_two, ← Nat.factorization_def _ Nat.prime_two]
  refine ⟨by omega, ?_, by omega⟩
  rw [← hprod]
  exact Finset.dvd_prod_of_mem _ hp

end A6Tr

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R2_H2_R3.H2 := by
  intro n hn h4 p hp hp2
  exact A6Tr.bounds n hn h4 p hp hp2
