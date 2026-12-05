import OMAStatements.S_oeis_a370740

namespace OMA.R_oeis_a370740_R1

open OMA.S_oeis_a370740

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m})

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ i j : ℕ, 1 ≤ i → i < j → IsPrimorial (a i) → IsPrimorial (a j) → a i < a j)

/-- Component 3 of the original conjunction. -/
def H3 : Prop :=
  (∀ i j : ℕ, 1 ≤ i → i < j → (a i).Prime → (a j).Prime → a i < a j)

/-- Component 4 of the original conjunction. -/
def H4 : Prop :=
  (∀ p : ℕ, p.Prime → ∀ i j e f : ℕ, 1 ≤ i → i < j → 1 ≤ e → 1 ≤ f → a i = p ^ e → a j = p ^ f → a i < a j)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a370740.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_oeis_a370740_R1
