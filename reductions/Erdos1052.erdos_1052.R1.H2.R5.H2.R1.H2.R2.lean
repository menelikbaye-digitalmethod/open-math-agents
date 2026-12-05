import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R1_H2_R2

def H1 : Prop :=
  ∃ K : ℕ, ∀ n p c q : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) → p ∈ n.primeFactors → p ≠ 2 →
    (∀ r ∈ n.primeFactors, r ≠ 2 → p ≤ r) → n.factorization p = 1 → p + 1 = 2 ^ c →
    Even (n.factorization 2) → q ∈ n.primeFactors → p < q → Odd (n.factorization q) →
    (1 + q ^ n.factorization q).factorization p = 1 →
    (∀ r ∈ n.primeFactors, r ≠ q → ¬ p ∣ 1 + r ^ n.factorization r) →
    (n.primeFactors.filter (fun r => r % 3 = 1)).card ≤ K

def H2 : Prop :=
  ∃ K : ℕ, ∀ n p c q : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) → p ∈ n.primeFactors → p ≠ 2 →
    (∀ r ∈ n.primeFactors, r ≠ 2 → p ≤ r) → n.factorization p = 1 → p + 1 = 2 ^ c →
    Even (n.factorization 2) → q ∈ n.primeFactors → p < q → Odd (n.factorization q) →
    (1 + q ^ n.factorization q).factorization p = 1 →
    (∀ r ∈ n.primeFactors, r ≠ q → ¬ p ∣ 1 + r ^ n.factorization r) →
    (n.primeFactors.filter (fun r => r % 3 = 2 ∧ Even (n.factorization r))).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A + B + 3, ?_⟩
  intro n p c q hn hs hp hp2 hm he hc ha hq hl ho hv hu
  specialize hA n p c q hn hs hp hp2 hm he hc ha hq hl ho hv hu
  specialize hB n p c q hn hs hp hp2 hm he hc ha hq hl ho hv hu
  let S := n.primeFactors.filter (fun r => r % 3 = 1)
  let T := n.primeFactors.filter (fun r => r % 3 = 2 ∧ Even (n.factorization r))
  have cover : n.primeFactors ⊆ (S ∪ T) ∪ {2, 3, q} := by
    intro r hr
    by_contra h
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h
    have h1 : r % 3 ≠ 1 := fun h1 => h (Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hr, h1⟩)))
    have h0 : r % 3 ≠ 0 := by
      intro hz
      have hd := Nat.dvd_of_mod_eq_zero hz
      have := ((Nat.prime_of_mem_primeFactors hr).eq_one_or_self_of_dvd 3 hd).resolve_left (by decide)
      exact h (Or.inr (Or.inr (Or.inl this.symm)))
    have h2 : r % 3 = 2 := by omega
    have hod : Odd (n.factorization r) := by
      by_contra hh
      exact h (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hr, h2, Nat.not_odd_iff_even.mp hh⟩)))
    have hd : 3 ∣ 1 + r ^ n.factorization r :=
      (show 3 ∣ 1 + r from by omega).trans (by simpa using hod.nat_add_dvd_pow_add_pow 1 r)
    have hdprod := hd.trans (Finset.dvd_prod_of_mem (fun i => 1 + i ^ n.factorization i) hr)
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at hdprod
    have h3n := (Nat.prime_three.dvd_mul.mp hdprod).resolve_left (by decide)
    have := hm 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn.2.ne'⟩) (by decide)
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    have ep : p = 3 := by omega
    subst p
    exact hu r hr (fun eq => h (Or.inr (Or.inr (Or.inr eq)))) hd
  have hsize : ({2, 3, q} : Finset ℕ).card ≤ 3 := by
    have := Finset.card_insert_le 2 ({3, q} : Finset ℕ)
    have := Finset.card_insert_le 3 ({q} : Finset ℕ)
    simp only [Finset.card_singleton] at *
    omega
  have := Finset.card_le_card cover
  have := Finset.card_union_le (S ∪ T) ({2, 3, q} : Finset ℕ)
  have := Finset.card_union_le S T
  change S.card ≤ A at hA
  change T.card ≤ B at hB
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R1_H2_R2
