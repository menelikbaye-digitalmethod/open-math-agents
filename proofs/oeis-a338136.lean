import OMAStatements.S_oeis_a338136

open OMA.S_oeis_a338136

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a338136.main) := by
  intro h
  have hp : SafePrime (7702 + 1) := by
    change Nat.Prime 7703 ∧ Nat.Prime 3851
    constructor <;> norm_num
  have hle : a 7702 ≤ 23 := by
    unfold a
    apply csInf_le'
    change 2 ≤ (23 : ℕ) ∧ ∃ j : ℕ, 2 ≤ j ∧ 7702 ^ j < 7703 ^ 23 ∧
      1 < 7703 ^ 23 % 7702 ^ j ∧ IsPerfPow (7703 ^ 23 % 7702 ^ j)
    refine ⟨by decide, 2, by decide, by decide, by decide, 3, 11, by decide, by decide⟩
  rw [h.2 7702 hp (by decide) (by decide)] at hle
  exact (by decide : ¬ (7702 - 2 : ℕ) ≤ 23) hle
