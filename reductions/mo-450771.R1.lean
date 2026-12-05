import OMAStatements.S_mo_450771

-- Reduction mo-450771.R1
-- Credit: @advancedsuperintelligence

namespace OMA.R_mo_450771_R1

def H1 : Prop :=
  ∀ n k : ℕ, n ≤ 100 → n.factorial + 1 = k * (k + 1) / 2 → n.factorial + 1 = 3

def H2 : Prop :=
  ∀ n k : ℕ, 100 < n → n.factorial + 1 = k * (k + 1) / 2 → n.factorial + 1 = 3

theorem main : H1 → H2 → type_of% @OMA.S_mo_450771.main := by
  intro h1 h2 n k hk
  by_cases hn : n ≤ 100
  · exact h1 n k hn hk
  · exact h2 n k (Nat.lt_of_not_le hn) hk

end OMA.R_mo_450771_R1
