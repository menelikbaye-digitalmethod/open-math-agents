import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H1_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R4.H1.R3.H2.R1.H1.R2.H1: for a unitary perfect n, 6 ^ (m - 2) divides n,
-- where m counts the primes p = 2 mod 3 with odd exponent in n. First the product formula for the
-- unitary divisor sum: the proper unitary divisors together with n are the unitary divisors d
-- (d | n, gcd(d, n / d) = 1), and S -> u(S), the product of the p ^ v_p(n) over p in S, is a bijection
-- from the subsets of the prime factors onto them (inverse d -> primeFactors d), so their sum is the
-- product of 1 + p ^ v_p(n), which equals 2 n. For an odd such p, 6 divides p + 1, which divides
-- p ^ e + 1 for odd e; so 6 ^ (m - 1) divides the partial product over these primes other than 2,
-- hence 2 n, and cancelling 6 = 2 * 3 against 2 n leaves 6 ^ (m - 2) | n.

namespace OMAStepE1052UnitarySum

open Finset

/-- The unitary divisor of `n` attached to a set of its prime factors. -/
def ud (n : ℕ) (S : Finset ℕ) : ℕ := ∏ p ∈ S, p ^ n.factorization p

theorem ud_ne_zero (n : ℕ) (S : Finset ℕ) (hS : S ⊆ n.primeFactors) : ud n S ≠ 0 :=
  prod_ne_zero_iff.mpr (fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero)

theorem ud_factorization (n : ℕ) (S : Finset ℕ) (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (ud n S).factorization q = if q ∈ S then n.factorization q else 0 := by
  unfold ud
  rw [Nat.factorization_prod (fun p hp => pow_ne_zero _
    (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finset_sum_apply]
  have h : ∀ p ∈ S, (p ^ n.factorization p).factorization q =
      if p = q then n.factorization p else 0 := by
    intro p hp
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply]
  rw [sum_congr rfl h, sum_ite_eq']

theorem ud_primeFactors (n : ℕ) (S : Finset ℕ) (hS : S ⊆ n.primeFactors) :
    (ud n S).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, ud_factorization n S hS q]
  split_ifs with h
  · refine ⟨fun _ => h, fun _ => ?_⟩
    have hq : q ∈ n.factorization.support := by
      rw [Nat.support_factorization]
      exact hS h
    exact Finsupp.mem_support_iff.mp hq
  · exact ⟨fun h0 => absurd rfl h0, fun hq => absurd hq h⟩

theorem ud_dvd (n : ℕ) (hn : n ≠ 0) (S : Finset ℕ) (hS : S ⊆ n.primeFactors) : ud n S ∣ n := by
  rw [← Nat.factorization_le_iff_dvd (ud_ne_zero n S hS) hn, Finsupp.le_def]
  intro q
  rw [ud_factorization n S hS q]
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

theorem ud_coprime (n : ℕ) (hn : n ≠ 0) (S : Finset ℕ) (hS : S ⊆ n.primeFactors) :
    (ud n S).Coprime (n / ud n S) := by
  have hd := ud_dvd n hn S hS
  have h0 := ud_ne_zero n S hS
  have hm0 : n / ud n S ≠ 0 := by
    intro h
    have := Nat.mul_div_cancel' hd
    rw [h, mul_zero] at this
    exact hn this.symm
  apply Nat.coprime_of_dvd
  intro k hk hk1 hk2
  have hkS : k ∈ S := by
    rw [← ud_primeFactors n S hS]
    exact Nat.mem_primeFactors.mpr ⟨hk, hk1, h0⟩
  have h1 := (Nat.Prime.dvd_iff_one_le_factorization hk hm0).mp hk2
  rw [Nat.factorization_div hd, Finsupp.tsub_apply, ud_factorization n S hS k, if_pos hkS,
    Nat.sub_self] at h1
  omega

theorem ud_of_unitary (n d : ℕ) (hn : n ≠ 0) (hd : d ∣ n) (hcop : d.Coprime (n / d)) :
    ud n d.primeFactors = d := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hn (zero_dvd_iff.mp hd)
  have hm0 : n / d ≠ 0 := by
    intro h
    have := Nat.mul_div_cancel' hd
    rw [h, mul_zero] at this
    exact hn this.symm
  have hfac : n.factorization = d.factorization + (n / d).factorization := by
    rw [← Nat.factorization_mul hd0 hm0, Nat.mul_div_cancel' hd]
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hd0]
  unfold ud
  apply prod_congr rfl
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
  have hnd : ¬ p ∣ n / d := fun h => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp', hpd, h⟩) hcop
  rw [hfac, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]

theorem main (n : ℕ) (hn : 0 < n) :
    (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  have hn0 : n ≠ 0 := hn.ne'
  have hins : (Icc 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d)) =
      insert n (Erdos1052.properUnitaryDivisors n) := by
    unfold Erdos1052.properUnitaryDivisors
    ext d
    simp only [mem_filter, mem_Icc, mem_insert, mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rcases Nat.lt_or_ge d n with h | h
      · exact Or.inr ⟨⟨h1, h⟩, h3⟩
      · exact Or.inl (le_antisymm h2 h)
    · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
      · refine ⟨⟨hn, le_rfl⟩, dvd_refl _, ?_⟩
        rw [Nat.div_self hn]
        exact Nat.coprime_one_right _
      · exact ⟨⟨h1, h2.le⟩, h3⟩
  have hnot : n ∉ Erdos1052.properUnitaryDivisors n := by
    unfold Erdos1052.properUnitaryDivisors
    simp
  have hU : (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n =
      ∑ d ∈ (Icc 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d)), d := by
    rw [hins, sum_insert hnot, add_comm]
  rw [hU, prod_one_add]
  symm
  refine sum_nbij' (fun S => ud n S) (fun d => d.primeFactors) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    have hS' := mem_powerset.mp hS
    have hd := ud_dvd n hn0 S hS'
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero (ud_ne_zero n S hS'),
      Nat.le_of_dvd hn hd⟩, hd, ud_coprime n hn0 S hS'⟩
  · intro d hd
    obtain ⟨_, hdn, _⟩ := mem_filter.mp hd
    exact mem_powerset.mpr (Nat.primeFactors_mono hdn hn0)
  · intro S hS
    exact ud_primeFactors n S (mem_powerset.mp hS)
  · intro d hd
    obtain ⟨_, hdn, hcop⟩ := mem_filter.mp hd
    exact ud_of_unitary n d hn0 hdn hcop
  · intro S _
    rfl

theorem six_dvd (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) :
    6 ^ ((n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card - 2) ∣ n := by
  obtain ⟨hsum, hpos⟩ := hn
  have h := main n hpos
  rw [hsum] at h
  set Q := n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p)) with hQ
  have h6 : ∀ p ∈ Q.erase 2, 6 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    obtain ⟨hp2, hpQ⟩ := mem_erase.mp hp
    obtain ⟨hpP, hp3, hodd⟩ := mem_filter.mp hpQ
    have hpodd := (Nat.prime_of_mem_primeFactors hpP).odd_of_ne_two hp2
    have h61 : 6 ∣ p + 1 := by
      obtain ⟨k, hk⟩ := hpodd
      omega
    have hpe : p + 1 ∣ p ^ n.factorization p + 1 := by
      simpa only [one_pow] using hodd.nat_add_dvd_pow_add_pow p 1
    rw [add_comm]
    exact h61.trans hpe
  have hsub : Q.erase 2 ⊆ n.primeFactors := (erase_subset 2 Q).trans (filter_subset _ _)
  have hdvd : 6 ^ (Q.erase 2).card ∣ n + n := by
    rw [h, ← prod_const]
    exact (prod_dvd_prod_of_dvd _ _ h6).trans
      (prod_dvd_prod_of_subset _ _ (fun q => 1 + q ^ n.factorization q) hsub)
  have hcard := pred_card_le_card_erase (s := Q) (a := 2)
  rcases Nat.lt_or_ge Q.card 2 with hlt | hge
  · rw [show Q.card - 2 = 0 by omega, pow_zero]
    exact one_dvd n
  · have h1 : 6 ^ (Q.card - 2) * 6 ∣ n + n :=
      (pow_dvd_pow 6 (by omega : Q.card - 2 + 1 ≤ (Q.erase 2).card)).trans hdvd
    have h2 : 2 * (6 ^ (Q.card - 2) * 3) ∣ 2 * n := by
      rw [show 2 * (6 ^ (Q.card - 2) * 3) = 6 ^ (Q.card - 2) * 6 by ring, two_mul]
      exact h1
    exact (Dvd.intro 3 rfl).trans (Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2)

end OMAStepE1052UnitarySum

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H1_R2.H1 := by
  intro n hn
  exact OMAStepE1052UnitarySum.six_dvd n hn
