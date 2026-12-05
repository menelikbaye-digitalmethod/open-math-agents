import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R14.H2.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R14.H2.R1
-- Credit: @futurum-dev

/-! r k N is the supremum of a nonempty bounded set of naturals, hence attained by some k-AP-free S in [1, N].
Such an S contains no explicit progression a, a + d, ..., a + (k - 1) d with d > 0: that progression would be a
subset of S which is an arithmetic progression of length k > 1. So the assumption applies to S. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R1.H1 := by
  intro k N t hk h
  show t * Set.IsAPOfLengthFree.maxCard k N ≤ N
  unfold Set.IsAPOfLengthFree.maxCard
  have key : ∀ s : Set ℕ, s.Nonempty → BddAbove s → (∀ c ∈ s, t * c ≤ N) → t * sSup s ≤ N :=
    fun s h1 h2 h3 => h3 _ (Nat.sSup_mem h1 h2)
  apply key
  · refine ⟨0, ∅, by simp, ?_, Finset.card_empty⟩
    intro T hT hAP
    have he : T = ∅ := Set.eq_empty_of_subset_empty (by simpa using hT)
    subst he
    have hk0 : (0 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast (by omega : 0 < k)
    exact (Set.not_isAPOfLength_empty hk0 hAP).elim
  · refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS
  · rintro _ ⟨S, hS, hfree, rfl⟩
    apply h S hS
    rintro ⟨a, d, hd, hAP⟩
    have hinj : Function.Injective (fun n : ℕ => a + n * d) := by
      intro x y hxy
      have h' : a + x * d = a + y * d := hxy
      exact Nat.eq_of_mul_eq_mul_right hd (by omega)
    have hT : (((Finset.range k).image (fun n : ℕ => a + n * d) : Finset ℕ) : Set ℕ).IsAPOfLength (k : ℕ∞) := by
      refine ⟨a, d, ?_⟩
      unfold Set.IsAPOfLengthWith
      refine ⟨?_, ?_⟩
      · have hc := Set.encard_coe_eq_coe_finsetCard ((Finset.range k).image (fun n : ℕ => a + n * d))
        rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hc
        exact hc
      · ext x
        constructor
        · intro hx
          obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
          exact ⟨n, by exact_mod_cast Finset.mem_range.mp hn, by simp⟩
        · rintro ⟨n, hn, rfl⟩
          exact Finset.mem_coe.mpr (Finset.mem_image.mpr
            ⟨n, Finset.mem_range.mpr (by exact_mod_cast hn), by simp⟩)
    have hk1 : (k : ℕ∞) ≤ 1 := hfree _ (by
      intro x hx
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact Finset.mem_coe.mpr (hAP n (Finset.mem_range.mp hn))) hT
    have hk2 : k ≤ 1 := by exact_mod_cast hk1
    omega
