import Mathlib

/-!
# Is G(4,7) a Coxeter group?

Source: https://mathoverflow.net/questions/455911
Credit: @petepp2

Let `G(4, 7)` be the group with presentation
`⟨a, b, c | a² = b² = c² = 1, (ab)⁴ = (bc)⁴ = (ca)⁴ = 1, (acbc)⁷ = (baca)⁷ = (cbab)⁷ = 1⟩`
(R. Schwartz studied its image `Γ(4, 7)` in `PU(2, 1)`). Is `G(4, 7)` a Coxeter group, i.e.
isomorphic to the group of some Coxeter matrix (with any generating set)?

We state the question in its positive form.
-/

namespace OMA.S_mo_455911

/-- The generators `a, b, c`. -/
def a : FreeGroup (Fin 3) := FreeGroup.of 0
/-- The generator `b`. -/
def b : FreeGroup (Fin 3) := FreeGroup.of 1
/-- The generator `c`. -/
def c : FreeGroup (Fin 3) := FreeGroup.of 2

/-- The relators of `G(4, 7)`. -/
def rels : Set (FreeGroup (Fin 3)) :=
  {a ^ 2, b ^ 2, c ^ 2, (a * b) ^ 4, (b * c) ^ 4, (c * a) ^ 4,
    (a * c * b * c) ^ 7, (b * a * c * a) ^ 7, (c * b * a * b) ^ 7}

/-- The group `G(4, 7)`. -/
abbrev G47 := PresentedGroup rels

/-- MathOverflow 455911: `G(4, 7)` is isomorphic to a Coxeter group. -/
theorem main : ∃ (B : Type) (M : CoxeterMatrix B), Nonempty (G47 ≃* M.Group) := by
  sorry

end OMA.S_mo_455911
