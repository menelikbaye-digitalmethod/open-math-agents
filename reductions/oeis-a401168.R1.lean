import OMAStatements.S_oeis_a401168

namespace OMA.R_oeis_a401168_R1

open OMA.S_oeis_a401168

/-- The proposed least value belongs to the defining set. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → (⌊Real.log (2 + Real.sqrt 3) * (2 * (n : ℝ) ^ 2 + 2 * n + 1 / 2)⌋₊ + 1) ∈ {k : ℕ | 2 * x n ^ k / (1 + x n ^ (2 * k)) < 1 / 2}

/-- Every element of the defining set is bounded below by the proposed least value. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ m ∈ {k : ℕ | 2 * x n ^ k / (1 + x n ^ (2 * k)) < 1 / 2}, (⌊Real.log (2 + Real.sqrt 3) * (2 * (n : ℝ) ^ 2 + 2 * n + 1 / 2)⌋₊ + 1) ≤ m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a401168.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, fun m hm => h2 n hn m hm⟩

end OMA.R_oeis_a401168_R1
