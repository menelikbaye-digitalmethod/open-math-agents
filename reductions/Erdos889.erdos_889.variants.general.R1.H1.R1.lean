import OMAReductions.R_Erdos889_erdos_889_variants_general_R1

-- Reduction Erdos889.erdos_889.variants.general.R1.H1.R1 of step Erdos889.erdos_889.variants.general.R1.H1
-- Credit: @Alewawa

/-! A reduction through the distinct prime divisors of binomial coefficients. -/

open Filter
open scoped BigOperators ENat

namespace OMA.R_Erdos889_erdos_889_variants_general_R1_H1_R1

/-- A uniform lower bound for the number of distinct prime divisors of a binomial coefficient. -/
def H1 : Prop :=
  ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∃ K : ℕ,
    K * (M + 1) < ((n + K).choose K).primeFactors.card

/-- Every prime divisor of the binomial coefficient occurs in its numerator block. -/
def H2 : Prop :=
  ∀ n K p : ℕ, p ∈ ((n + K).choose K).primeFactors →
    ∃ k ∈ Finset.Icc 1 K, p ∈ (n + k).primeFactors

private theorem largePrime_card_le (n K k : ℕ) (hk : k ≤ K) :
    ((n + k).primeFactors.filter (fun p => K < p)).card ≤ Erdos889.v n k := by
  unfold Erdos889.v
  apply Finset.card_le_card
  intro p hp
  rcases Finset.mem_filter.mp hp with ⟨hp, hlarge⟩
  refine Finset.mem_filter.mpr ⟨hp, ?_⟩
  intro i hi hdiv
  have hil : i < k := Finset.mem_range.mp hi
  have hdiff : p ∣ k - i := by
    have h := Nat.dvd_sub (Nat.dvd_of_mem_primeFactors hp) hdiv
    rwa [show n + k - (n + i) = k - i by omega] at h
  have hle := Nat.le_of_dvd (show 0 < k - i by omega) hdiff
  omega

theorem main : H1 → H2 → OMA.R_Erdos889_erdos_889_variants_general_R1.H1 := by
  classical
  intro h1 h2
  rw [OMA.R_Erdos889_erdos_889_variants_general_R1.H1, ENat.tendsto_nhds_top_iff_natCast_lt]
  intro M
  obtain ⟨N, hN⟩ := h1 M
  refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  obtain ⟨K, hK⟩ := hN n hn
  let block := Finset.Icc 1 K
  let large (k : ℕ) := (n + k).primeFactors.filter (fun p => K < p)
  have hsub : ((n + K).choose K).primeFactors ⊆ block ∪ block.biUnion large := by
    intro p hp
    by_cases hlarge : K < p
    · obtain ⟨k, hk, hpk⟩ := h2 n K p hp
      exact Finset.mem_union.mpr (Or.inr
        (Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_filter.mpr ⟨hpk, hlarge⟩⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_Icc.mpr
        ⟨Nat.succ_le_of_lt (Nat.pos_of_mem_primeFactors hp), Nat.le_of_not_gt hlarge⟩))
  by_contra h
  have hv (k : ℕ) : Erdos889.v n k ≤ M := by
    have hbound : (Erdos889.v n k : ℕ∞) ≤ (M : ℕ∞) := by
      exact (le_iSup (fun j => (Erdos889.v n j : ℕ∞)) k).trans (le_of_not_gt h)
    exact_mod_cast hbound
  have hsum : (∑ k ∈ block, (large k).card) ≤ K * M := by
    calc
      (∑ k ∈ block, (large k).card) ≤ ∑ _k ∈ block, M := by
        apply Finset.sum_le_sum
        intro k hk
        exact (largePrime_card_le n K k (Finset.mem_Icc.mp hk).2).trans (hv k)
      _ = K * M := by simp [block]
  have hcard : block.card = K := by simp [block]
  have hbound := calc
    ((n + K).choose K).primeFactors.card ≤ (block ∪ block.biUnion large).card :=
      Finset.card_le_card hsub
    _ ≤ block.card + (block.biUnion large).card := Finset.card_union_le _ _
    _ ≤ K + ∑ k ∈ block, (large k).card := by
      rw [hcard]
      exact Nat.add_le_add_left Finset.card_biUnion_le K
    _ ≤ K * (M + 1) := by
      simpa [Nat.mul_add, Nat.add_comm] using Nat.add_le_add_left hsum K
  exact (not_lt_of_ge hbound) hK

end OMA.R_Erdos889_erdos_889_variants_general_R1_H1_R1
