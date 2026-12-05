import FormalConjectures.ErdosProblems.«494»

/-! Multiplying every element by a nontrivial cube root of unity preserves triple products. -/

open Erdos494 Finset

theorem OMA.solution : type_of% @Erdos494.erdos_494.variants.product := by
  obtain ⟨ω, hω⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω 3 := ⟨_, Complex.isPrimitiveRoot_exp 3 (by decide)⟩
  have h0 := hω.ne_zero (by decide)
  have h3 := hω.pow_eq_one
  refine ⟨{1, 2, 3, 4}, map ⟨(ω * ·), mul_right_injective₀ h0⟩ {1, 2, 3, 4}, by norm_num, (card_map _).symm,
    by norm_num, by simpa [eq_comm] using h0, ?_, fun h => ?_⟩
  · unfold prodMultiset
    rw [powersetCard_map, map_val, Multiset.map_map]
    refine Multiset.map_congr rfl fun s hs => ?_
    simp
    rw [prod_mul_distrib, prod_const, (mem_powersetCard.1 (mem_def.2 hs)).2, h3, one_mul]
  · have : ω ∈ ({1, 2, 3, 4} : Finset ℂ) := h ▸ mem_map.mpr ⟨1, by simp, mul_one _⟩
    simp only [mem_insert, mem_singleton] at this
    rcases this with h | h | h | h
    · exact hω.ne_one (by decide) h
    all_goals norm_num [h] at h3
