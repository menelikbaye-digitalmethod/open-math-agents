import Mathlib

/-!
# SQ-universality and short exact sequences

Source: https://mathoverflow.net/questions/324346
Credit: @ijohanne

Anthony Genevois asks whether SQ-universality passes to a finitely generated
extension with free abelian quotient. We state his proposed negative answer.
-/

namespace OMA.S_mo_324346

/-- Every countable group embeds in some quotient of the given group. -/
def SQUniversal (G : Type) [Group G] : Prop :=
  ∀ (Q : Type) [Group Q] [Countable Q], ∃ (M : Subgroup G) (_ : M.Normal),
    ∃ f : Q →* G ⧸ M, Function.Injective f

/-- A surjection onto a free abelian group specifies the short exact sequence
with its kernel. Only the middle group is assumed finitely generated. -/
theorem main :
    ∃ (G : Type) (_ : Group G), Group.FG G ∧
      ∃ (ι : Type) (p : G →* Multiplicative (FreeAbelianGroup ι)),
        Function.Surjective p ∧ SQUniversal p.ker ∧ ¬ SQUniversal G := by
  sorry

end OMA.S_mo_324346
