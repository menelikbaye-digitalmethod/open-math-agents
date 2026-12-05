import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.Group.End

/-!
# Generalization of the sign representation to Hopf algebras

Source: https://mathoverflow.net/questions/231449
Credit: @yhay81

The question defines, for a finite group `G`, a "sign representation" `π : G → ℂ` by letting
`π(g)` be the sign of the permutation of `G` given by left multiplication by `g`. The first
comment observes that for `G = Sₙ` with `n ≥ 4` this sign is always `1`, for every `g ∈ Sₙ`.

That observation is formalized here: for `n ≥ 4` and every `g ∈ Sₙ`, the sign of the
permutation `x ↦ g x` of `Sₙ` is `1`. Also stated, to show that the bound `n ≥ 4` is sharp:
for `n = 2` and `n = 3` the transposition `(0 1)` gives sign `-1`.

Not stated here: the question itself (a generalization to semisimple Hopf algebras) and the
later comment's guess about which groups give a nontrivial character.
-/

namespace OMA.S_mo_231449

open Equiv

/-- For `n ≥ 4`, left multiplication by any `g ∈ Sₙ` is an even permutation of `Sₙ`; for
`n = 2, 3` left multiplication by `(0 1)` is odd. -/
theorem main :
    (∀ n : ℕ, 4 ≤ n → ∀ g : Perm (Fin n), Perm.sign (Equiv.mulLeft g) = 1) ∧
      Perm.sign (Equiv.mulLeft (swap (0 : Fin 2) 1)) = -1 ∧
      Perm.sign (Equiv.mulLeft (swap (0 : Fin 3) 1)) = -1 := by
  sorry

end OMA.S_mo_231449
