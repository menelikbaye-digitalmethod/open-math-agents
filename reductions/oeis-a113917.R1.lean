import OMAStatements.S_oeis_a113917

open OMA.S_oeis_a113917

namespace OMA.R_oeis_a113917_R1

/-- The reachable set has a greatest element in every power-of-two base. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ m : ℕ,
    IsGreatest {y | Relation.ReflTransGen (ZeroSplit (2 ^ k)) 2 y} m

/-- The reachable set has a greatest element in every remaining base. -/
def H2 : Prop :=
  ∀ b : ℕ, 2 ≤ b → (∀ k : ℕ, b ≠ 2 ^ k) → ∃ m : ℕ,
    IsGreatest {y | Relation.ReflTransGen (ZeroSplit b) 2 y} m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a113917.main := by
  intro hp ho b hb
  by_cases h : ∃ k : ℕ, b = 2 ^ k
  · obtain ⟨k, rfl⟩ := h
    apply hp
    by_contra! he
    have hk : k = 0 := by omega
    subst k
    norm_num at hb
  · exact ho b hb (fun k hk => h ⟨k, hk⟩)

end OMA.R_oeis_a113917_R1
