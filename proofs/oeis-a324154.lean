import OMAStatements.S_oeis_a324154

open OMA.S_oeis_a324154

private theorem term_two : a 2 = 2 := by
  let qualifies := {N | 0 < N ∧ atLeastAsManyPrimes 2 N}
  have h₂ : 2 ∈ qualifies := by
    unfold qualifies atLeastAsManyPrimes
    decide
  have hmin : sInf qualifies ∈ qualifies := Nat.sInf_mem ⟨2, h₂⟩
  have hle : sInf qualifies ≤ 2 := Nat.sInf_le h₂
  change 0 < sInf qualifies ∧ atLeastAsManyPrimes 2 (sInf qualifies) at hmin
  change sInf qualifies = 2
  by_contra! h
  have he : sInf qualifies = 1 := by omega
  rw [he] at hmin
  have h₁ : ¬ atLeastAsManyPrimes 2 1 := by
    unfold atLeastAsManyPrimes
    decide
  exact h₁ hmin.2

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a324154.main) := by
  intro h
  obtain ⟨k, m, j, hk, _, hm, _, ha⟩ := h 2 (by decide)
  have hpow : 4 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 2 ≤ m by omega)
  have hmultiplication : 2 ^ m ≤ k * 2 ^ m := by
    simpa using Nat.mul_le_mul_right (2 ^ m) (show 1 ≤ k by omega)
  rw [term_two] at ha
  omega
