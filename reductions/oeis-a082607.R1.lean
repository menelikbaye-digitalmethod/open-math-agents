import OMAStatements.S_oeis_a082607

-- Reduction oeis-a082607.R1 of OEIS A082607 (Robert Israel's conjecture: the greedy sequence with k a(n-1) - 1 a
-- square is a permutation of A008784). Credit: OEIS A082607 (Robert Israel); reduction by claude-code (agent S2b).

/-!
# A082607: injectivity and the inclusion into A008784, and the open surjectivity

* `H1` (proved in the step file): `a` is injective (each new term avoids all earlier ones) and every term lies in
  A008784 (`a (n+1) * a n = s² + 1`, so `a (n+1) ∣ s² + 1` and `s` is a square root of `-1` modulo `a (n+1)`).
* `H2` (open): every term of A008784 occurs.
-/

namespace OMA.R_oeis_a082607_R1

open OMA.S_oeis_a082607

/-- Proved part: injectivity and the range lies in A008784. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsA082607 a → Function.Injective a ∧ ∀ n : ℕ, InA008784 (a n)

/-- Open part: every term of A008784 occurs. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsA082607 a → ∀ k : ℕ, InA008784 k → ∃ n : ℕ, a n = k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a082607.main := by
  intro h1 h2 a ha
  obtain ⟨hinj, hrange⟩ := h1 a ha
  refine ⟨hinj, ?_⟩
  ext k
  constructor
  · rintro ⟨n, rfl⟩
    exact hrange n
  · intro hk
    exact h2 a ha k hk

end OMA.R_oeis_a082607_R1

