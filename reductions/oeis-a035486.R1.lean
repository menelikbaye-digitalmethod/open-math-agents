import OMAStatements.S_oeis_a035486
import Mathlib

/-! # Reduction oeis-a035486.R1 - bijection = maps + injective + surjective

The Kimberling diagonal conjecture `Set.BijOn diag {i | 1 ≤ i} {n | 1 ≤ n}`
splits into its three definitional components:

* `H1` : the diagonal stays positive on positive indices (provable by induction
  on the row construction: every row entry is a positive integer).
* `H2` : the diagonal is injective.
* `H3` : the diagonal reaches every positive integer. -/

namespace OMA.R_oeis_a035486_R1

/-- The diagonal only takes positive values on positive indices. -/
def H1 : Prop :=
  Set.MapsTo OMA.S_oeis_a035486.diag {i : ℕ | 1 ≤ i} {n : ℕ | 1 ≤ n}

/-- The diagonal is injective on positive indices. -/
def H2 : Prop :=
  Set.InjOn OMA.S_oeis_a035486.diag {i : ℕ | 1 ≤ i}

/-- The diagonal reaches every positive integer. -/
def H3 : Prop :=
  Set.SurjOn OMA.S_oeis_a035486.diag {i : ℕ | 1 ≤ i} {n : ℕ | 1 ≤ n}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a035486.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a035486_R1
