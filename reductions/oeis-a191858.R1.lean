import OMAStatements.S_oeis_a191858
import Mathlib

/-!
# Reduction oeis-a191858.R1: Legendre's conjecture up to 1000 and the open tail

The statement is Legendre's conjecture: there is a prime strictly between `m ^ 2` and
`(m + 1) ^ 2` for every `m ≥ 1` (and none for `m = 0`, which is immediate). The cut is the one
of the reduction `LegendreConjecture.legendre_conjecture.R1` of this repository (credit
@marcusbuffett), stated here for this formulation.

* `H1`: `1 ≤ m ≤ 1000`, a finite search.
* `H2`: `m > 1000`, the open tail.
-/

-- Reduction oeis-a191858.R1 of oeis-a191858
-- Credit: @gitprivclaude

namespace OMA.R_oeis_a191858_R1

/-- A prime between consecutive squares for `1 ≤ m ≤ 1000`. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → m ≤ 1000 → ∃ p : ℕ, p.Prime ∧ m ^ 2 < p ∧ p < (m + 1) ^ 2

/-- A prime between consecutive squares for `m > 1000`: the open tail. -/
def H2 : Prop := ∀ m : ℕ, 1000 < m → ∃ p : ℕ, p.Prime ∧ m ^ 2 < p ∧ p < (m + 1) ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a191858.main := by
  intro h1 h2
  refine ⟨?_, ?_⟩
  · rintro ⟨p, hp, _, h⟩
    have h3 := hp.two_le
    have h5 : p < 1 := by simpa using h
    omega
  · intro m hm
    by_cases c : m ≤ 1000
    · exact h1 m hm c
    · exact h2 m (by omega)

end OMA.R_oeis_a191858_R1
