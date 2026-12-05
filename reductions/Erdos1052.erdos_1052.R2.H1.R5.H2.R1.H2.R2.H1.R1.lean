import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1_H2_R2_H1_R1

def H1 : Prop :=
  ∃ P : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 1)
    let R₃ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3)
    let R₃_odd := n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3 ∧ Odd (n.factorization p))
    let c₁ := ∏ p ∈ R₁, p ^ n.factorization p
    let c₃ := ∏ p ∈ R₃, p ^ n.factorization p
    4 ≤ S₁.card →
    3 ∈ R₃ →
    2 ≤ n.factorization 3 →
    3 ≤ n.factorization 2 →
    S₁.card + R₁.card + R₃.card + R₃_odd.card ≤ n.factorization 2 + 1 →
    (∏ p ∈ R₁, (1 + p ^ n.factorization p)).factorization 2 = R₁.card →
    (∀ p ∈ R₁, 13 ≤ (1 + p ^ n.factorization p) / 2 ∧
      ((1 + p ^ n.factorization p) / 2) % 2 = 1 ∧
      (1 + p ^ n.factorization p) / 2 ∣ n ∧
      Nat.Coprime p ((1 + p ^ n.factorization p) / 2)) →
    7 * (∏ p ∈ R₁, (1 + p ^ n.factorization p)) ≤ 8 * c₁ →
    63 * (∏ p ∈ R₃, (1 + p ^ n.factorization p)) ≤ 80 * c₃ →
    ∀ q ∈ n.primeFactors, ∀ p : ℕ, p ≠ 2 →
      2 ≤ (1 + q ^ n.factorization q).factorization p → p ≤ P

def H2 : Prop :=
  ∃ P : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 1)
    let R₃ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3)
    let R₃_odd := n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3 ∧ Odd (n.factorization p))
    let c₁ := ∏ p ∈ R₁, p ^ n.factorization p
    let c₃ := ∏ p ∈ R₃, p ^ n.factorization p
    4 ≤ S₁.card →
    3 ∈ R₃ →
    2 ≤ n.factorization 3 →
    3 ≤ n.factorization 2 →
    S₁.card + R₁.card + R₃.card + R₃_odd.card ≤ n.factorization 2 + 1 →
    (∏ p ∈ R₁, (1 + p ^ n.factorization p)).factorization 2 = R₁.card →
    (∀ p ∈ R₁, 13 ≤ (1 + p ^ n.factorization p) / 2 ∧
      ((1 + p ^ n.factorization p) / 2) % 2 = 1 ∧
      (1 + p ^ n.factorization p) / 2 ∣ n ∧
      Nat.Coprime p ((1 + p ^ n.factorization p) / 2)) →
    7 * (∏ p ∈ R₁, (1 + p ^ n.factorization p)) ≤ 8 * c₁ →
    63 * (∏ p ∈ R₃, (1 + p ^ n.factorization p)) ≤ 80 * c₃ →
    ∀ q ∈ n.primeFactors, ∀ r ∈ n.primeFactors, q ≠ r →
      ∀ p : ℕ, p.Prime → p ≠ 2 →
        p ∣ 1 + q ^ n.factorization q → p ∣ 1 + r ^ n.factorization r → p ≤ P

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1_H2_R2.H1 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn
  dsimp only
  intro hs h3 hv3 hv2 hc hval hd ha hb p hp
  specialize hA n hn hs h3 hv3 hv2 hc hval hd ha hb
  specialize hB n hn hs h3 hv3 hv2 hc hval hd ha hb
  have mem : p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p ≠ 1 := by
    rcases Finset.mem_union.mp hp with h | h <;>
      obtain ⟨hm, hn2, he, _⟩ := Finset.mem_filter.mp h <;> exact ⟨hm, hn2, he⟩
  obtain ⟨hm, hn2, he⟩ := mem
  obtain ⟨hprime, hdvd, hn0⟩ := Nat.mem_primeFactors.mp hm
  have hpos := (hprime.dvd_iff_one_le_factorization hn0).mp hdvd
  let f := fun q : ℕ => (1 + q ^ n.factorization q).factorization p
  have hprod := (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn0).symm.trans
    (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).2
  have hsum : ∑ q ∈ n.primeFactors, f q = n.factorization p := by
    have hne (q : ℕ) (_ : q ∈ n.primeFactors) : 1 + q ^ n.factorization q ≠ 0 := by positivity
    simpa only [f, Nat.factorization_prod hne, Finsupp.finsetSum_apply,
      Nat.factorization_mul (by decide : 2 ≠ 0) hn0, Finsupp.add_apply,
      Nat.prime_two.factorization, Finsupp.single_eq_of_ne hn2, zero_add] using
      congrArg (fun m : ℕ => m.factorization p) hprod
  by_contra! hlarge
  obtain ⟨q, hq, hqpos⟩ : ∃ q ∈ n.primeFactors, f q ≠ 0 := by
    by_contra! h
    have hz := Finset.sum_eq_zero h
    omega
  have small : f q ≤ 1 := by
    by_contra! h
    have := hA q hq p hn2 h
    omega
  have zero (r) (hr : r ∈ n.primeFactors) (hrq : r ≠ q) : f r = 0 := by
    by_contra h
    have to_dvd (t : ℕ) (ht : f t ≠ 0) : p ∣ 1 + t ^ n.factorization t :=
      (hprime.dvd_iff_one_le_factorization (by positivity)).mpr (by change 1 ≤ f t; omega)
    have := hB r hr q hq hrq p hprime hn2 (to_dvd r h) (to_dvd q hqpos)
    omega
  rw [Finset.sum_eq_single q zero (by simp [hq])] at hsum
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1_H2_R2_H1_R1
