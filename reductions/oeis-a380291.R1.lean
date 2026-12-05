import OMAStatements.S_oeis_a380291

namespace OMA.R_oeis_a380291_R1

open OMA.S_oeis_a380291
open PowerSeries

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ p : ℕ, p.Prime → 7 ≤ p → ∃ z : ℤ, a p - 1 = ((p : ℚ) ^ 3) * (z : ℚ))

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ p n r : ℕ, p.Prime → 7 ≤ p → 1 ≤ n → 1 ≤ r → ∃ z : ℤ, a (n * p ^ r) - a (n * p ^ (r - 1)) = ((p : ℚ) ^ (3 * r)) * (z : ℚ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a380291.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a380291_R1
