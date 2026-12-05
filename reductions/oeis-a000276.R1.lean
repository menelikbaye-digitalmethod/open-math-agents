import OMAStatements.S_oeis_a000276

namespace OMA.R_oeis_a000276_R1

open OMA.S_oeis_a000276

/-- The first displayed recurrence. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → (-(n:ℚ)+2)*a n+((n:ℚ)-1)*(2*(n:ℚ)-5)*a (n-1)-
    ((n:ℚ)-1)*((n:ℚ)-2)*((n:ℚ)-3)*a (n-2)=0

/-- The second displayed recurrence. -/
def H2 : Prop :=
  ∀ n : ℕ, 7 ≤ n → a n+2*(-(n:ℚ)+2)*a (n-1)+
    ((n:ℚ)^2-6*(n:ℚ)+10)*a (n-2)+((n:ℚ)-3)*((n:ℚ)-4)*a (n-3)=0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a000276.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a000276_R1
