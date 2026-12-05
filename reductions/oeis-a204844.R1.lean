import OMAStatements.S_oeis_a204844

namespace OMA.R_oeis_a204844_R1

open OMA.S_oeis_a204844

/-- The proposed largest term is indeed a cyclic but not absolute prime. -/
def H1 : Prop := 999331 ∈ S

/-- Every cyclic but not absolute prime is bounded by the proposed largest term. -/
def H2 : Prop := ∀ p ∈ S, p ≤ 999331

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a204844.main := by
  intro h1 h2
  have hfin : S.Finite := (Set.finite_le_nat 999331).subset fun p hp => h2 p hp
  exact ⟨hfin, ⟨h1, h2⟩⟩

end OMA.R_oeis_a204844_R1
