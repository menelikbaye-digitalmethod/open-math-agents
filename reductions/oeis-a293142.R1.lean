import OMAStatements.S_oeis_a293142

namespace OMA.R_oeis_a293142_R1

open OMA.S_oeis_a293142

/-- Base 3 has greatest nonrepunit circular prime `7`. -/
def H1 : Prop := IsGreatest (S 3) 7

/-- Base 4 has greatest nonrepunit circular prime `1013`. -/
def H2 : Prop := IsGreatest (S 4) 1013

/-- Base 5 has greatest nonrepunit circular prime `3121`. -/
def H3 : Prop := IsGreatest (S 5) 3121

/-- Base 6 has greatest nonrepunit circular prime `211`. -/
def H4 : Prop := IsGreatest (S 6) 211

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a293142.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_oeis_a293142_R1
