import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1

-- Credit: @Venkat-RJ
/-!
# Extra prime factors in the odd part of a unitary perfect number

If a prime occurs to odd order in F and even order in n, the odd part of n
contains another copy of the prime after division by F.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (fact2_eq dvd_two_mul_of_src)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro n hn ha heven
  let F : ℕ := 1 + 2 ^ padicValNat 2 n
  let u : ℕ := n / 2 ^ n.factorization 2
  let S := F.primeFactors.filter (fun p => p % 3 = 2 ∧ F.factorization p % 2 = 1)
  change F * (∏ p ∈ S, p) ∣ u
  have n0 := hn.2.ne'
  have u0 : 0 < u := Nat.ordCompl_pos 2 n0
  have decomp : 2 ^ n.factorization 2 * u = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have f0 : 0 < F := Nat.add_pos_left (by decide) _
  have evenPow : Even (2 ^ padicValNat 2 n) := Even.pow_of_ne_zero (by decide) ha.ne'
  have fodd : Odd F := by
    obtain ⟨b, hb⟩ := evenPow
    exact ⟨b, by dsimp only [F]; omega⟩
  have fcop : F.Coprime 2 := Nat.coprime_two_right.mpr fodd
  have twoMem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, n0⟩
  have fdiv2 : F ∣ 2 * n := dvd_two_mul_of_src hn twoMem (by simp [F, fact2_eq])
  have fdivn : F ∣ n := fcop.dvd_of_dvd_mul_left fdiv2
  have fdivu : F ∣ u := (fcop.pow_right _).dvd_of_dvd_mul_left (decomp.symm ▸ fdivn)
  obtain ⟨c, hc⟩ := fdivu
  have c0 : c ≠ 0 := by intro h; rw [h, mul_zero] at hc; omega
  have sub : S ⊆ c.primeFactors := by
    intro p hp
    obtain ⟨hpF, hpmod, hf⟩ := Finset.mem_filter.mp hp
    obtain ⟨prime, pdF, _⟩ := Nat.mem_primeFactors.mp hpF
    have pN := (Nat.mem_primeFactors.mpr ⟨prime, pdF.trans fdivn, n0⟩)
    have pOdd : p ≠ 2 := by
      rintro rfl
      exact fodd.not_two_dvd_nat pdF
    have hpu : u.factorization p = n.factorization p := by
      change (ordCompl[2] n).factorization p = _
      rw [Nat.factorization_ordCompl, Finsupp.erase_ne pOdd]
    refine Nat.mem_primeFactors.mpr ⟨prime, ?_, c0⟩
    by_contra hpc
    have hz := Nat.factorization_eq_zero_of_not_dvd hpc
    have hsum : u.factorization p = F.factorization p + c.factorization p := by
      rw [hc, Nat.factorization_mul f0.ne' c0, Finsupp.add_apply]
    have hnEven := heven p pN hpmod
    omega
  have hd : (∏ p ∈ S, p) ∣ c :=
    (Finset.prod_dvd_prod_of_subset S c.primeFactors id sub).trans (Nat.prod_primeFactors_dvd c)
  rw [hc]
  exact Nat.mul_dvd_mul_left F hd
