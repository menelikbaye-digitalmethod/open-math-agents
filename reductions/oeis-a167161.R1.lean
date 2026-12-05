import OMAStatements.S_oeis_a167161

-- Reduction oeis-a167161.R1 of A167161: The Catapult Sequence.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Split bijectivity into its two halves.

* `H1` (injectivity) is the provable half. Step `n` rearranges positions by a bijection (a cyclic
  shift of the window `n+1, ..., n+1+a(n)`), so every arrangement `arr n` is injective. Positions
  `≤ n` never change after step `n`, so `a(n) = arr m n` for all `m ≥ n`, and two values
  `a(n), a(m)` are distinct entries of the single arrangement `arr (max n m)`.
* `H2` (surjectivity) is the open core: every number is eventually frozen in place rather than
  catapulted forever.
-/

namespace OMA.R_oeis_a167161_R1

open OMA.S_oeis_a167161

/-- The catapult sequence never repeats a value. -/
def H1 : Prop := Function.Injective a

/-- Every nonnegative integer occurs in the catapult sequence. -/
def H2 : Prop := Function.Surjective a

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a167161.main := fun h1 h2 => ⟨h1, h2⟩

end OMA.R_oeis_a167161_R1
