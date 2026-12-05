import OMAStatements.S_oeis_a402155

namespace OMA.R_oeis_a402155_R1

open OMA.S_oeis_a402155

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ N : ℕ, ∀ m : ℤ, |(c N m : ℤ) - (c N (-m) : ℤ)| ≤ 1)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ N : ℕ, ((Finset.Icc 1 N).filter (fun n => a n < 0)).card ≤ ((Finset.Icc 1 N).filter (fun n => 0 < a n)).card)

/-- Component 3 of the original conjunction. -/
def H3 : Prop :=
  (∀ m : ℤ, 1 ≤ m → ∀ n : ℕ, 1 ≤ n → a n = -m → ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ a k = m)

/-- Component 4 of the original conjunction. -/
def H4 : Prop :=
  (∀ m : ℤ, ∃ B : ℝ, ∀ N : ℕ, |(c N m : ℝ) - N * q m| ≤ B)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a402155.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_oeis_a402155_R1
