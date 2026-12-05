import FormalConjectures.Wikipedia.LeinsterGroup

/-! Match normal subgroups to their orders, with kernels of power maps as the inverse.
This version simplifies the kernel bijection proof by @savioxavier. -/

open Nat

open scoped IsMulCommutative in
theorem OMA.solution : type_of% @LeinsterGroup.cyclic_of_perfect_is_leinster := by
  intro G _ _ _ hp
  change _ = _
  rw [← (perfect_iff_sum_divisors_eq_two_mul hp.2).1 hp]
  have c := IsCyclic.card_powMonoidHom_ker G
  refine Finset.sum_nbij' (fun H => Nat.card H.1) (fun d => ⟨(powMonoidHom (α := G) d).ker, inferInstance⟩)
    (fun H _ => by simpa [mem_divisors] using H.1.card_subgroup_dvd_card)
    (by simp) (fun H _ => Subtype.ext ?_)
    (fun d hd => (c d).trans (gcd_eq_right (by simpa using dvd_of_mem_divisors hd)))
    (by simp)
  symm
  exact Subgroup.eq_of_le_of_card_ge
    (fun x hx => orderOf_dvd_iff_pow_eq_one.1 (H.1.orderOf_dvd_natCard hx))
    ((c _).trans_le (gcd_le_right _ card_pos))
