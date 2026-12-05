import OMAStatements.S_mse_948616

namespace OMA.R_mse_948616_R1

open OMA.S_mse_948616

/-- In the squarefree case there are infinitely many valid primes. -/
def H1 : Prop :=
  ∀ d : ℕ, Squarefree (d + 1) → {p : ℕ | p.Prime ∧ Valid d (p * (d + 1))}.Infinite

/-- In the non-squarefree case there are no nontrivial valid multiples. -/
def H2 : Prop :=
  ∀ d : ℕ, ¬ Squarefree (d + 1) → ∀ n, d + 1 ∣ n → n ≠ d + 1 → ¬ Valid d n

theorem main : H1 → H2 → type_of% @OMA.S_mse_948616.main := by
  intro h1 h2 d
  exact ⟨h1 d, h2 d⟩

end OMA.R_mse_948616_R1
