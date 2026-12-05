import OMAStatements.S_oeis_a064796

namespace OMA.R_oeis_a064796_R1

open OMA.S_oeis_a064796

/-- The proposed value has the universal permutation product property for every `n ≥ 3`. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → (f n) ∈ {m : ℕ | ∀ σ : Equiv.Perm (Fin n), ∃ i : Fin n,
    m ≤ ((σ i : ℕ) + 1) * ((σ (finRotate n i) : ℕ) + 1)}

/-- Every value with the universal permutation product property is at most `f n` for every `n ≥ 3`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ m ∈ {m : ℕ | ∀ σ : Equiv.Perm (Fin n), ∃ i : Fin n,
    m ≤ ((σ i : ℕ) + 1) * ((σ (finRotate n i) : ℕ) + 1)}, m ≤ f n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a064796.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, fun m hm => h2 n hn m hm⟩

end OMA.R_oeis_a064796_R1
