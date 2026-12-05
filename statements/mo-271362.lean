import Mathlib

/-!
# MathOverflow 271362

Source: https://mathoverflow.net/questions/271362

A quasi-compact scheme `X` has property `P_n` if it admits an open cover
by `n` affine opens whose pairwise intersections are distinguished
(standard/principal) affine opens in both of the two opens. The ample
and locally `ℚ`-factorial Noetherian cases are known. The post asks
whether every quasi-compact semi-separated scheme has property `P_n`
for some `n`. Comments settle some side remarks (the converse of
stability under affine morphisms is false; some non-projective examples
still have `P_3`) but not this main question.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace OMA.S_mo_271362

universe u

/-- `X` has property `P_n` if it can be covered by `n` affine opens
such that each pairwise intersection is a basic open in both opens. -/
def HasPropertyP (X : Scheme.{u}) (n : ℕ) : Prop :=
  ∃ (U : Fin n → X.Opens),
    (∀ i, IsAffineOpen (U i)) ∧
      (iSup U = ⊤) ∧
        ∀ i j, ∃ (f : Γ(X, U i)), X.basicOpen f = U i ⊓ U j

/-- Does every quasi-compact semi-separated scheme (affine diagonal)
have property `P_n` for some `n`? -/
theorem main :
    ∀ (X : Scheme.{u}) [CompactSpace X]
      [IsAffineHom (pullback.diagonal (terminal.from X))],
      ∃ n, HasPropertyP X n := by
  sorry

end OMA.S_mo_271362
