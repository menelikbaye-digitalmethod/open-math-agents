import OMAStatements.S_oeis_a119479

namespace OMA.R_oeis_a119479_R1

open OMA.S_oeis_a119479

/-- The prime case `a(2p) = 3`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → IsGreatest (runs (2 * p)) 3

/-- The two-prime case `a(2pq) = 3`. -/
def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → 4 < Nat.gcd (p - 1) (q - 1) →
    IsGreatest (runs (2 * p * q)) 3

/-- The odd-prime case `a(6p) = 5`. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → IsGreatest (runs (6 * p)) 5

/-- The divisible-by-four case `a(n) = 7`. -/
def H4 : Prop :=
  ∀ n : ℕ, 4 < n → 4 ∣ n → ¬ 3 ∣ n → IsGreatest (runs n) 7

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a119479.main := by
  intro h1 h2 h3 h4 hH
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_oeis_a119479_R1
