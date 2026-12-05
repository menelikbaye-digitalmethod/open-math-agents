import OMAStatements.S_oeis_a225538

-- Reduction oeis-a225538.R1
-- Credit: @attaboy11

namespace OMA.R_oeis_a225538_R1

open OMA.S_oeis_a225538

private theorem first_eq {n : ℕ}
    (h : n = 1895 ∨ n = 1985 ∨ n = 2894 ∨ n = 2984 ∨ n = 3893 ∨ n = 3983) :
    step n = 8877 := by
  rcases h with h | h | h | h | h | h <;> subst n <;> decide +kernel

private theorem zero_iff (n : ℕ) :
    a n = 0 ↔ ¬∃ m : ℕ, 1 ≤ m ∧ IsPal (step^[m] n) := by
  classical
  unfold a
  split <;> rename_i h
  · obtain ⟨hm, _⟩ := Nat.find_spec h
    simp [h, Nat.ne_of_gt hm]
  · simp [h]

/-- Every ordinary seed in the stated interval reaches a palindrome within 23 steps. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 3983 →
    ¬(n = 1895 ∨ n = 1985 ∨ n = 2894 ∨ n = 2984 ∨ n = 3893 ∨ n = 3983) →
    ∃ m : Fin 24, 0 < m.val ∧ IsPal (step^[m.val] n)

/-- The common first iterate of the six exceptional seeds never reaches a palindrome. -/
def H2 : Prop := ∀ k : ℕ, ¬IsPal (step^[k] 8877)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a225538.main := by
  intro ordinary common n hn
  rw [zero_iff]
  constructor
  · intro h
    by_contra hnormal
    obtain ⟨m, hm, hpal⟩ := ordinary n hn hnormal
    exact h ⟨m.val, hm, hpal⟩
  · rintro hex ⟨m, hm, hpal⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [Function.iterate_succ_apply, first_eq hex] at hpal
    exact common k hpal

end OMA.R_oeis_a225538_R1
