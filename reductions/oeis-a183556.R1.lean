import OMAStatements.S_oeis_a183556

namespace OMA.R_oeis_a183556_R1

open OMA.S_oeis_a183556

/-- The odd negative-value least-index assertion. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → IsLeast {m : ℕ | a179319 m = -((2 * n - 1 : ℕ) : ℤ)} (a059973 (4 * n - 1) - 1)

/-- The even negative-value least-index assertion. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → IsLeast {m : ℕ | a179319 m = -((2 * n : ℕ) : ℤ)} (a059973 (4 * n) - 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a183556.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, h2 n hn⟩

end OMA.R_oeis_a183556_R1
