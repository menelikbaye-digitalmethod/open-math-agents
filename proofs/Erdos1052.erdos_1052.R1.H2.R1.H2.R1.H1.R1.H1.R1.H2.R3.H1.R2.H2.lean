import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R3_H1_R2

-- uses note #238096

-- Uses @ChristFollower873461 DONE note #238096, extended to the empty filter.
open OMA.R_Erdos1052_erdos_1052_R1

namespace MediumComplement

theorem simple_residue_one {n p : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hlo : ∀ q ∈ S, 128 ≤ q) (h5 : 5 ∣ n)
    (hp : p ∈ n.primeFactors) (he : n.factorization p = 1)
    (hlarge : 5057 ≤ p) : p % 3 = 1 := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have h9 : ¬9 ∣ n := by
    intro hd
    have hm : 3 ∈ S := (hS 3).mpr ⟨Nat.prime_three, by decide, hd⟩
    have := hlo 3 hm
    omega
  have he5 : n.factorization 5 = 1 := by
    have hpos := Nat.prime_five.factorization_pos_of_dvd hn0 h5
    have hlt : n.factorization 5 < 2 := by
      by_contra! hge
      have hd := (Nat.prime_five.pow_dvd_iff_le_factorization hn0).mpr hge
      have hm := (hS 5).mpr ⟨Nat.prime_five, by decide, hd⟩
      have := hlo 5 hm
      omega
    omega
  have hm5 := Nat.mem_primeFactors.mpr ⟨Nat.prime_five, h5, hn0⟩
  have hr2 : p % 3 ≠ 2 := by
    intro hr
    have hsub : ({p,5} : Finset ℕ) ⊆ n.primeFactors := by
      simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hp hm5
    have hd := Finset.prod_dvd_prod_of_subset _ _ (fun t => 1+t^n.factorization t) hsub
    rw [Finset.prod_insert (by simp only [Finset.mem_singleton]; omega), Finset.prod_singleton, he, he5,
      pow_one, pow_one, prod_eq_two_mul hn] at hd
    exact h9 ((by decide : Nat.Coprime 9 2).dvd_of_dvd_mul_left
      ((Nat.mul_dvd_mul (by omega : 3 ∣ 1+p) (by decide : 3 ∣ 1+5)).trans hd))
  have hr0 : p % 3 ≠ 0 := by
    intro hz
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero hz
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three
      (Nat.prime_of_mem_primeFactors hp)).mp hd
    omega
  omega

theorem complement_count_zero {n : ℕ} {S : Finset ℕ} (X : ℕ)
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hlo : ∀ q ∈ S, 128 ≤ q) (h5 : 5 ∣ n) :
    (n.primeFactors.filter (fun p => 5057 ≤ p ∧ n.factorization p = 1 ∧
      p < X ∧ p % 3 ≠ 1)).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hp, hlarge, he, _, hmod⟩ := Finset.mem_filter.mp hp
  exact hmod (simple_residue_one hn hS hlo h5 hp he hlarge)

end MediumComplement

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R3_H1_R2.H2 := by
  refine ⟨0, ?_⟩
  intro n hn _ S hS hlo _ _ _ h5 _ _ _ _ _ _ _ _ _ _ _ _
  rw [MediumComplement.complement_count_zero _ hn hS (fun q hq => (hlo q hq).1) h5]
