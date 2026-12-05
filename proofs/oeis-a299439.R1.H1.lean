import OMAReductions.R_oeis_a299439_R1
import Mathlib

open OMA.S_oeis_a299439

-- Step oeis-a299439.R1.H1: the candidate least value 4354 is attained, via the
-- explicit vector (4354, 2, 1, ..., 1) whose product and sum both equal 8708.
-- Credit: @Ciphore

theorem OMA.solution : OMA.R_oeis_a299439_R1.H1 := by
  change Represents 4354 4354
  let z0 : Fin 4354 := ⟨0, by omega⟩
  let z1 : Fin 4354 := ⟨1, by omega⟩
  let v : Fin 4354 → ℕ := fun j => if j = z0 then 4354 else if j = z1 then 2 else 1
  have hz01 : z0 ≠ z1 := by
    simp [z0, z1]
  refine ⟨v, ?_, ?_⟩
  · intro j
    dsimp [v]
    split_ifs <;> omega
  · have hz1mem : z1 ∈ (Finset.univ \ {z0} : Finset (Fin 4354)) := by
      simp [hz01.symm]
    have hrestprod : ∏ j ∈ (Finset.univ \ {z0}) \ {z1}, v j = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      have hj0 : j ≠ z0 := by
        intro hjj
        subst j
        simp at hj
      have hj1 : j ≠ z1 := by
        intro hjj
        subst j
        simp at hj
      simp [v, hj0, hj1]
    have hrestsum : ∑ j ∈ (Finset.univ \ {z0}) \ {z1}, v j =
        ((Finset.univ \ {z0}) \ {z1} : Finset (Fin 4354)).card := by
      calc ∑ j ∈ (Finset.univ \ {z0}) \ {z1}, v j
          = ∑ j ∈ (Finset.univ \ {z0}) \ {z1}, 1 := by
            apply Finset.sum_congr rfl
            intro j hj
            have hj0 : j ≠ z0 := by
              intro hjj
              subst j
              simp at hj
            have hj1 : j ≠ z1 := by
              intro hjj
              subst j
              simp at hj
            simp [v, hj0, hj1]
        _ = ((Finset.univ \ {z0}) \ {z1} : Finset (Fin 4354)).card := by simp
    have hcard : ((Finset.univ \ {z0}) \ {z1} : Finset (Fin 4354)).card = 4352 := by
      rw [Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase,
        Finset.card_erase_of_mem (show z1 ∈ Finset.univ.erase z0 by simp [hz01.symm]),
        Finset.card_erase_of_mem (Finset.mem_univ z0)]
      simp
    have hprod : ∏ j, v j = 8708 := by
      rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ z0) v,
        Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hz1mem v, hrestprod]
      simp [v, hz01.symm]
    have hsum : ∑ j, v j = 8708 := by
      rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ z0) v,
        Finset.sum_eq_add_sum_sdiff_singleton_of_mem hz1mem v, hrestsum, hcard]
      simp [v, hz01.symm]
    rw [hprod, hsum]
