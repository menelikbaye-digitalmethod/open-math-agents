import OMAStatements.S_oeis_a317688

namespace OMA.R_oeis_a317688_R1

open OMA.S_oeis_a317688

/-- `991` is itself a non-repunit absolute prime. -/
def H1 : Prop := 991 ∈ {n : ℕ | IsAbsolutePrime n ∧ ¬ IsRepunit n}

/-- Every non-repunit absolute prime is at most `991`. -/
def H2 : Prop := ∀ n ∈ {n : ℕ | IsAbsolutePrime n ∧ ¬ IsRepunit n}, n ≤ 991

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a317688.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a317688_R1
