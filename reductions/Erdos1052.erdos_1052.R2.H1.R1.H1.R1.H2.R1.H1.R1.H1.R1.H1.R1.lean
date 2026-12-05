import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1 of step Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1
-- Credit: @eilamc14

/-! Split the companion-prime bound by whether the binary seed supplies
both copies or an odd prime-power factor supplies the second copy. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

open Nat Finset

private theorem seed_or_supplier {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hql : 2 < q) (hqn : q ^ 2 ∣ n)
    (seed : q ∣ 2 ^ n.factorization 2 + 1) :
    q ^ 2 ∣ 2 ^ n.factorization 2 + 1 ∨
      ∃ z ∈ n.primeFactors.erase 2, z ≠ q ∧ q ∣ 1 + z ^ n.factorization z := by
  classical
  by_cases twice : q ^ 2 ∣ 2 ^ n.factorization 2 + 1
  · exact Or.inl twice
  right
  obtain ⟨hnpos, bal⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hnpos.ne'] at bal
  have h2 : 2 ∈ n.primeFactors := by
    by_contra h
    have hzero : n.factorization 2 = 0 := by
      rwa [← Nat.support_factorization, Finsupp.notMem_support_iff] at h
    simp [hzero] at seed
    exact (not_le_of_gt hql) (Nat.le_of_dvd (by decide) seed)
  let P := ∏ z ∈ n.primeFactors.erase 2, (1 + z ^ n.factorization z)
  have hbal : (2 ^ n.factorization 2 + 1) * P = 2 * n := by
    rw [← bal, ← Finset.mul_prod_erase _ _ h2, add_comm 1]
  obtain ⟨k, hk⟩ := seed
  have hd : q ^ 2 ∣ (2 ^ n.factorization 2 + 1) * P := hbal ▸ hqn.trans (dvd_mul_left n 2)
  rw [hk, mul_assoc, pow_two, mul_dvd_mul_iff_left hq.ne_zero] at hd
  have hkp : ¬ q ∣ k := by
    intro h
    apply twice
    rw [hk, pow_two, mul_dvd_mul_iff_left hq.ne_zero]
    exact h
  obtain ⟨z, hz, hzs⟩ := (hq.prime.dvd_finsetProd_iff _).mp ((hq.dvd_mul.mp hd).resolve_left hkp)
  refine ⟨z, hz, ?_, hzs⟩
  rintro rfl
  have exp_pos := hq.factorization_pos_of_dvd hnpos.ne' (dvd_trans (dvd_pow_self z (by decide : 2 ≠ 0)) hqn)
  have hpow : z ∣ z ^ n.factorization z := dvd_pow_self z exp_pos.ne'
  exact hq.not_dvd_one ((Nat.dvd_add_iff_left hpow).mpr hzs)

def H1 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun z => z ≠ 2 ∧ n.factorization z = 1)).card →
    ∀ p q : ℕ, p.Prime → p ≠ 2 → p^2 ∣ n → q.Prime → p < q →
      let a := n.factorization 2
      let x := 2^(ordCompl[p] a)
      p ∣ x+1 → q ∣ 2^a+1 → orderOf (-(x : ZMod q)) = p →
      q^2 ∣ n →
      q^2 ∣ 2^a+1 → p ≤ B

def H2 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun z => z ≠ 2 ∧ n.factorization z = 1)).card →
    ∀ p q : ℕ, p.Prime → p ≠ 2 → p^2 ∣ n → q.Prime → p < q →
      let a := n.factorization 2
      let x := 2^(ordCompl[p] a)
      p ∣ x+1 → q ∣ 2^a+1 → orderOf (-(x : ZMod q)) = p →
      q^2 ∣ n →
      ¬ q^2 ∣ 2^a+1 →
      ∀ z ∈ n.primeFactors.erase 2, z ≠ q → q ∣ 1 + z ^ n.factorization z → p ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨B₁, h₁⟩ ⟨B₂, h₂⟩
  refine ⟨max B₁ B₂, ?_⟩
  intro n hn hf p q hp hp2 hpp hq hpq a x hpx hqs hord hqq
  have hql : 2 < q := lt_of_le_of_lt hp.two_le hpq
  by_cases twice : q ^ 2 ∣ 2 ^ n.factorization 2 + 1
  · exact (h₁ n hn hf p q hp hp2 hpp hq hpq hpx hqs hord hqq twice).trans (le_max_left _ _)
  · obtain ⟨z, hz, hne, hdiv⟩ := (seed_or_supplier hn hq hql hqq hqs).resolve_left twice
    exact (h₂ n hn hf p q hp hp2 hpp hq hpq hpx hqs hord hqq twice z hz hne hdiv).trans
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
