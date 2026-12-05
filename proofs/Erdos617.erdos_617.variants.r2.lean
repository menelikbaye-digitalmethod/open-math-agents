import FormalConjectures.ErdosProblems.«617»

/-! Use the slope of an edge over the prime field to color the pair. For a
prescribed slope, use the repeated intercept in the selected vertex subtype.
This uses the original slope-coloring construction. -/

-- Original Lean proof: @Deldor14. Prior shortest version: @jacklarmer.
-- SPDX-License-Identifier: Apache-2.0

theorem OMA.solution : type_of% @Erdos617.erdos_617.variants.r2 := by
  refine Nat.infinite_setOfPred_prime.mono fun p hp => ?_
  have : Fact p.Prime := ⟨hp⟩
  let e := ZMod.finEquiv p
  refine ⟨ZMod p × ZMod p, inferInstance, inferInstance, by simp [pow_two],
    Sym2.lift ⟨fun u v => e.symm ((u.2 - v.2) / (u.1 - v.1)), fun u v => by
      simp only [← neg_sub v.2, ← neg_sub v.1, neg_div_neg_eq]⟩, fun S hS k => ?_⟩
  obtain ⟨u, v, h, c⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun u : S => u.val.2 - e k * u.val.1) (by simp [hS])
  refine ⟨u, u.2, v, v.2, by grind, e.symm_apply_eq.2
    ((div_eq_iff ?_).2 (by linear_combination c))⟩
  grind [Prod.ext_iff, Subtype.ext_iff]
