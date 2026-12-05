import OMAStatements.S_mo_320124
import Mathlib

namespace OMA.P320124

open OMA.S_mo_320124

theorem reps_three : reps 3 = {(1, 1, 1)} := by
  ext ⟨a, b, c⟩
  simp only [reps, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨ha, hab, hbc, h⟩
    have hc : c ≤ 1 := by
      refine Nat.le_of_not_lt fun hc => ?_
      have : 8 ≤ c ^ 3 := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ c ^ 3 := Nat.pow_le_pow_left hc 3
      omega
    omega
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

end OMA.P320124

open OMA.P320124 in
theorem OMA.solution : type_of% @OMA.S_mo_320124.main :=
  ⟨3, by norm_num, by rw [reps_three, Set.ncard_singleton]⟩
