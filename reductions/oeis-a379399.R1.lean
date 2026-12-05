import OMAStatements.S_oeis_a379399

namespace OMA.R_oeis_a379399_R1

open OMA.S_oeis_a379399

/-- The proposed largest integer has exactly four representations as a sum of at most nine
positive cubes. -/
def H1 : Prop := 455 ∈ {n : ℕ | ways n = 4}

/-- Every integer with exactly four such representations is bounded by the proposed largest one. -/
def H2 : Prop := ∀ n ∈ {n : ℕ | ways n = 4}, n ≤ 455

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a379399.main := by
  intro h1 h2
  have hfin : {n : ℕ | ways n = 4}.Finite :=
    (Set.finite_le_nat 455).subset fun n hn => h2 n hn
  exact ⟨hfin, ⟨h1, h2⟩⟩

end OMA.R_oeis_a379399_R1
