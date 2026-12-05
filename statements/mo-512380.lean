import Mathlib

namespace OMA.S_mo_512380

inductive GroupSymbol : ℕ → Type
  | one : GroupSymbol 0
  | inv : GroupSymbol 1
  | mul : GroupSymbol 2

def groupLanguage : FirstOrder.Language where
  Functions := GroupSymbol
  Relations := fun _ => Empty

instance groupStructure (G : Type) [Group G] : groupLanguage.Structure G where
  funMap {_} symbol :=
    match symbol with
    | .one => fun _ => 1
    | .inv => fun x => (x 0)⁻¹
    | .mul => fun x => x 0 * x 1
  RelMap := fun _ _ => False

/-- MathOverflow 512380. Is the diagonal inclusion elementary for a
nontrivial finitely generated group isomorphic to its direct square? -/
theorem main :
    ∀ (G : Type) [Group G] [Nontrivial G] [Group.FG G],
      Nonempty (G ≃* G × G) →
        ∃ e : groupLanguage.ElementaryEmbedding G (G × G), ∀ g : G, e.toFun g = (g, g) := by
  sorry

end OMA.S_mo_512380
