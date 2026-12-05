import OMAStatements.S_oeis_a036496

namespace OMA.R_oeis_a036496_R1

open OMA.S_oeis_a036496

/-- The proposed least hexagonal-animal perimeter is attained for every positive `n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (2 * a n) ∈ {p : ℕ | ∃ S : Finset (ℤ × ℤ), S.card = n ∧
    (hexGraph.induce (S : Set (ℤ × ℤ))).Connected ∧ perimeter S = p}

/-- Every attainable perimeter is bounded below by the proposed least perimeter. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ p ∈ {p : ℕ | ∃ S : Finset (ℤ × ℤ), S.card = n ∧
    (hexGraph.induce (S : Set (ℤ × ℤ))).Connected ∧ perimeter S = p}, 2 * a n ≤ p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a036496.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, fun m hm => h2 n hn m hm⟩

end OMA.R_oeis_a036496_R1
