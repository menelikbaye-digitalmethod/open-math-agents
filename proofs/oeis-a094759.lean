import OMAStatements.S_oeis_a094759

open OMA.S_oeis_a094759 ArithmeticFunction in
theorem OMA.solution : type_of% @OMA.S_oeis_a094759.main := by
  apply Set.infinite_of_forall_exists_gt
  intro j
  have hp : j < 5 ^ j := Nat.lt_pow_self (by decide)
  have hlt : 6 * 5 ^ j < 28 * 5 ^ j := by omega
  refine ⟨28 * 5 ^ j, ⟨by omega, ?_⟩, by omega⟩
  refine lt_of_le_of_lt (Nat.sInf_le ⟨by omega, hlt.le, ?_⟩) hlt
  rw [isMultiplicative_sigma.map_mul_of_coprime ((by decide : Nat.Coprime 6 5).pow_right j),
    isMultiplicative_sigma.map_mul_of_coprime ((by decide : Nat.Coprime 28 5).pow_right j),
    (by decide : sigma 1 6 = 12), (by decide : sigma 1 28 = 56)]
  ring
