import OMAReductions.R_oeis_a113889_R1

namespace OMA.R_oeis_a113889_R1_H1_R1

/-- The bounded cases outside the two longest certificate chains. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 < n → n ≤ 100 → n ≠ 62 → n ≠ 87 → OMA.S_oeis_a113889.HasPrime n

/-- The bounded case with a 464-digit prime candidate. -/
def H2 : Prop := OMA.S_oeis_a113889.HasPrime 87

/-- The bounded case with a 2,505-digit prime candidate. -/
def H3 : Prop := OMA.S_oeis_a113889.HasPrime 62

theorem main : H1 → H2 → H3 → OMA.R_oeis_a113889_R1.H1 := by
  intro ordinary case87 case62 n hlo hhi
  by_cases heq62 : n = 62
  · subst n
    exact case62
  by_cases heq87 : n = 87
  · subst n
    exact case87
  exact ordinary n hlo hhi heq62 heq87

end OMA.R_oeis_a113889_R1_H1_R1
