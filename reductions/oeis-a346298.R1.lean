import OMAStatements.S_oeis_a346298
import Mathlib

/-!
# Reduction R1 for `oeis-a346298`

`OMA.S_oeis_a346298.main` states that the greedy XOR-triangle row `a` of A346298 is a
bijection `ℕ → ℕ`, i.e. `Function.Injective a ∧ Function.Surjective a`.

* `H1`: the injective half. It is elementary, because the greedy rule at step `n`
  explicitly forbids every earlier value `a 0, …, a (n-1)`. It is proved as a separate
  step (`oeis-a346298.R1.H1`).
* `H2`: the open core. Surjectivity: every nonnegative integer eventually occurs. This is
  the genuinely open content of the OEIS conjecture (the problem notes even suggest it may
  be false).

The theorem `main` assembles the two halves.
-/

namespace OMA.R_oeis_a346298_R1

open OMA.S_oeis_a346298

/-- The injective half of the conjecture: any sequence satisfying the greedy rule has
pairwise distinct values. -/
def H1 : Prop := ∀ a : ℕ → ℕ, IsA346298 a → Function.Injective a

/-- The surjective half of the conjecture: every nonnegative integer occurs in any
sequence satisfying the greedy rule. -/
def H2 : Prop := ∀ a : ℕ → ℕ, IsA346298 a → Function.Surjective a

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a346298.main := by
  intro h1 h2 a ha
  exact ⟨h1 a ha, h2 a ha⟩

end OMA.R_oeis_a346298_R1
