import Mathlib

/-!
# Computing the pro-solvable closure in a finitely generated free group

Source: https://mathoverflow.net/questions/156761
Credit: @lozeio

Fix a basis of the ambient free group. Both the input and output consist of
finite lists of words in signed basis letters. The question explicitly allows
a generating set of the closure as the output.
-/

namespace OMA.S_mo_156761

abbrev Word (n : ℕ) := List (Fin n × Bool)

def generated {n : ℕ} (words : List (Word n)) : Subgroup (FreeGroup (Fin n)) :=
  Subgroup.closure (FreeGroup.mk '' {w | w ∈ words})

/-- Each finite solvable quotient has the same image of `g` as some element
of `H`. The kernels of these quotients form a neighborhood basis at one.
Testing homomorphisms into finite solvable groups gives the same condition,
since each such homomorphism factors through its image. -/
def InProsolvableClosure {n : ℕ} (H : Subgroup (FreeGroup (Fin n)))
    (g : FreeGroup (Fin n)) : Prop :=
  ∀ (Q : Type) [Group Q] [Finite Q] [Group.IsSolvable Q] (φ : FreeGroup (Fin n) →* Q),
    φ g ∈ H.map φ

theorem main : ∀ n : ℕ, ∃ algorithm : List (Word n) → List (Word n),
    Computable algorithm ∧ ∀ (input : List (Word n)) (g : FreeGroup (Fin n)),
      g ∈ generated (algorithm input) ↔ InProsolvableClosure (generated input) g := by
  sorry

end OMA.S_mo_156761
