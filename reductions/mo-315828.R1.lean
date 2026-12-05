import OMAStatements.S_mo_315828

-- Reduction mo-315828.R1
-- Credit: @advancedsuperintelligence

namespace OMA.R_mo_315828_R1

def H1 : Prop :=
  ∀ n b e : ℕ, n ≤ 30 → 2 ≤ b → 2 ≤ e → Fintype.card (Nat.Partition n) ≠ b ^ e

def H2 : Prop :=
  ∀ n b e : ℕ, 30 < n → 2 ≤ b → 2 ≤ e → Fintype.card (Nat.Partition n) ≠ b ^ e

theorem main : H1 → H2 → type_of% @OMA.S_mo_315828.main := by
  intro h1 h2 n b e hb he
  by_cases hn : n ≤ 30
  · exact h1 n b e hn hb he
  · exact h2 n b e (Nat.lt_of_not_le hn) hb he

end OMA.R_mo_315828_R1
