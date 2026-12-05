import OMAStatements.S_mo_376777

namespace OMA.R_mo_376777_R1

open OMA.S_mo_376777
open ArithmeticFunction

/-- The product of totient and sigma is injective on squares. -/
def H1 : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n →
    Nat.totient (m ^ 2) * sigma 1 (m ^ 2) = Nat.totient (n ^ 2) * sigma 1 (n ^ 2) → m = n

/-- The ratio of sigma to totient is injective on squares. -/
def H2 : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n →
    (sigma 1 (m ^ 2) : ℚ) / (Nat.totient (m ^ 2) : ℚ) =
      (sigma 1 (n ^ 2) : ℚ) / (Nat.totient (n ^ 2) : ℚ) → m = n

theorem main : H1 → H2 → type_of% @OMA.S_mo_376777.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_376777_R1
