import OMAStatements.S_oeis_a280814

namespace OMA.R_oeis_a280814_R1

open OMA.S_oeis_a280814

/-- The proposed greatest value belongs to the defining set. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → (⌊((n : ℝ) + (n % 2 : ℕ) + ((n : ℝ) + 1 / 2) * Real.sqrt 2) / 4⌋₊) ∈ {c : ℕ | ∃ σ : Equiv.Perm (Fin n), c = sq n σ}

/-- Every element of the defining set has the proposed greatest value as its bound. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ m ∈ {c : ℕ | ∃ σ : Equiv.Perm (Fin n), c = sq n σ}, m ≤ (⌊((n : ℝ) + (n % 2 : ℕ) + ((n : ℝ) + 1 / 2) * Real.sqrt 2) / 4⌋₊)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a280814.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, fun m hm => h2 n hn m hm⟩

end OMA.R_oeis_a280814_R1
