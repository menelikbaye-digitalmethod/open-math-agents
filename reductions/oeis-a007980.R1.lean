import OMAStatements.S_oeis_a007980

namespace OMA.R_oeis_a007980_R1

open OMA.S_oeis_a007980

/-- The proposed greatest value belongs to the defining set. -/
def H1 : Prop :=
  ∀ n : ℕ, ((a n).toNat) ∈ { m : ℕ | ∃ c : Fin n → Fin 3 × ℝ, (∀ i, 0 < (c i).2 ∧ (c i).2 < 1) ∧ m = Nat.card (ConnectedComponents ↑(openTriangle \ ⋃ i, cevianSet (c i).1 (c i).2)) }

/-- Every element of the defining set has the proposed greatest value as its bound. -/
def H2 : Prop :=
  ∀ n : ℕ, ∀ m ∈ { m : ℕ | ∃ c : Fin n → Fin 3 × ℝ, (∀ i, 0 < (c i).2 ∧ (c i).2 < 1) ∧ m = Nat.card (ConnectedComponents ↑(openTriangle \ ⋃ i, cevianSet (c i).1 (c i).2)) }, m ≤ ((a n).toNat)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a007980.main := by
  intro h1 h2 n
  exact ⟨h1 n, fun m hm => h2 n m hm⟩

end OMA.R_oeis_a007980_R1
