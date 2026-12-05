import OMAStatements.S_oeis_a375204

namespace OMA.R_oeis_a375204_R1

open OMA.S_oeis_a375204
open Classical

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ k : ℕ, IsRecord ((2 : ℤ) ^ k))

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ k : ℕ, IsRecord (3 * (2 : ℤ) ^ k))

/-- Component 3 of the original conjunction. -/
def H3 : Prop :=
  (∀ k : ℕ, IsRecord (5 * (2 : ℤ) ^ k))

/-- Component 4 of the original conjunction. -/
def H4 : Prop :=
  (∀ v : ℕ, 1 ≤ v → IsRecord (v : ℤ) → v.primeFactors ⊆ {2, 3, 5})

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a375204.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_oeis_a375204_R1
