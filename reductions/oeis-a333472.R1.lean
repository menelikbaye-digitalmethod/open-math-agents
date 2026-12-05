import OMAStatements.S_oeis_a333472

namespace OMA.R_oeis_a333472_R1

open OMA.S_oeis_a333472
open PowerSeries

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n k : ℕ, 0 < n → 0 < k → (p : ℤ) ^ (2 * k) ∣ A333472 (n * p ^ k) - A333472 (n * p ^ (k - 1)))

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ p : ℕ, p.Prime → 5 ≤ p → ∀ r : ℕ, 0 < r → ∀ s : ℤ, ∀ n k : ℕ, 0 < n → 0 < k → (p : ℤ) ^ (2 * k) ∣ a r s (n * p ^ k) - a r s (n * p ^ (k - 1)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a333472.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a333472_R1
