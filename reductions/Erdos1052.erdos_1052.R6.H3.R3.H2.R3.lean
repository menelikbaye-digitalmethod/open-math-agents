import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R3

namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R3_H2_R3

/-
The fourth power plus one is two modulo three. Its prime factorization
therefore contains a prime two modulo three with odd multiplicity.
At each prime divisor the order of the fourth root of minus one is eight.
-/
def H1 : Prop :=
  ∀ a : ℕ, 0 < a → 4 ∣ a →
    ∃ q ∈ (1 + 2 ^ a).primeFactors, q % 24 = 17 ∧
      Odd ((1 + 2 ^ a).factorization q)

def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    52 ≤ n.factorization 2 → 4 ∣ n.factorization 2 →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1) →
    (∃ q ∈ (1 + 2 ^ n.factorization 2).primeFactors,
      q % 24 = 17 ∧ Odd ((1 + 2 ^ n.factorization 2).factorization q) ∧
      (1 + 2 ^ n.factorization 2).factorization q < n.factorization q) →
    n.primeFactors.card ≤ K

open OMA.R_Erdos1052_erdos_1052_R6_H3_R3

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H3_R3.H2 := by
  rintro hw ⟨K, hK⟩
  have hf : (⋃ k ∈ Finset.range (K + 1),
      {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card = k}).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) fun k _ => finite_of_primeFactors_card k
  obtain ⟨B, hB⟩ := (hf.image (fun n : ℕ => n.factorization 2)).bddAbove
  refine ⟨B, ?_⟩
  intro n hn ha h4 _ _ _ hmod _ heven
  obtain ⟨q, hq, hr, ho⟩ := hw _ (by omega) h4
  have hd := one_add_two_pow_dvd hn
  have hm := Nat.primeFactors_mono hd hn.2.ne' hq
  obtain ⟨t, ht⟩ := (heven q hm (by omega) (by omega)).1
  have hle := (Nat.factorization_le_iff_dvd (by positivity) hn.2.ne').mpr hd q
  have hlt : (1 + 2 ^ n.factorization 2).factorization q < n.factorization q := by
    obtain ⟨s, hs⟩ := ho
    omega
  have hc := hK n hn ha h4 hmod ⟨q, hq, hr, ho, hlt⟩
  apply hB
  refine ⟨n, ?_, rfl⟩
  simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_setOf_eq]
  exact ⟨_, by omega, hn, rfl⟩

end OMA.R_Erdos1052_erdos_1052_R6_H3_R3_H2_R3
