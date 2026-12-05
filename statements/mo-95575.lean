import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Set.NAry

/-!
# Is the class of inverse semigroups globally determined?

Source: https://mathoverflow.net/questions/95575 (2012).
Credit: @yhay81

For a semigroup `S`, the question uses the power semigroup `𝒫(S) = 2^S ∖ {∅}` with product
`AB = {ab | a ∈ A, b ∈ B}`, and the asker wonders why the empty set is removed. An answer gives
the reason with an example: if `S` is a rectangular band (`xyz = xz` for all `x y z`), then
`2^S ∖ {∅}` is again a rectangular band, while `2^S` is not (take `y = ∅` and `x, z` nonempty).

That example is stated here for an arbitrary semigroup `S`, with the subset product written
`Set.image2 (· * ·)`:

* if `S` is a rectangular band, then `XYZ = XZ` for all nonempty subsets `X Y Z` of `S`;
* if `S` is nonempty, then `2^S` is not a rectangular band: some subsets `X Y Z` (possibly
  empty) have `XYZ ≠ XZ`.

Not stated here: the actual question (whether inverse semigroups with isomorphic power
semigroups are isomorphic), and the answer's general remarks on linear and balanced equations.
-/

namespace OMA.S_mo_95575

/-- The subset product `AB = {ab | a ∈ A, b ∈ B}`. -/
def setMul {S : Type} [Semigroup S] (A B : Set S) : Set S :=
  Set.image2 (· * ·) A B

/-- Nonempty subsets of a rectangular band form a rectangular band, all subsets do not. -/
theorem main :
    ∀ (S : Type) [Semigroup S],
      ((∀ x y z : S, x * y * z = x * z) →
        ∀ X Y Z : Set S, X.Nonempty → Y.Nonempty → Z.Nonempty →
          setMul (setMul X Y) Z = setMul X Z) ∧
      (Nonempty S → ∃ X Y Z : Set S, setMul (setMul X Y) Z ≠ setMul X Z) := by
  sorry

end OMA.S_mo_95575
