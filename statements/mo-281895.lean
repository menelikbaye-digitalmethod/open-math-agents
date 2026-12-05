import Mathlib
/-! # The idempotent monad of μ-accessible functors
https://mathoverflow.net/questions/281895

Necessary thin-category specialization at μ = ℵ₀: functors are monotone maps,
transformations are pointwise inequalities, and filtered colimits are nonempty
directed suprema. A reflection must supply a least preserving majorant.
-/
namespace OMA.S_mo_281895

def Pres {C D : Type} [PartialOrder C] [PartialOrder D] (f : C →o D) : Prop :=
  ∀ (s : Set C), s.Nonempty → DirectedOn (· ≤ ·) s → ∀ a, IsLUB s a → IsLUB (f '' s) (f a)

theorem main : ∀ (C D : Type) [PartialOrder C] [PartialOrder D] (f : C →o D),
    ∃ r : C →o D, Pres r ∧ f ≤ r ∧ ∀ g : C →o D, Pres g → f ≤ g → r ≤ g := by sorry
end OMA.S_mo_281895
