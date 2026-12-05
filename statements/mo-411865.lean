import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Order.PFilter
import Mathlib.Order.BooleanAlgebra.Set

/-!
# Countably complete Boolean algebras at the cardinal two to the less than κ

Source: Ioannis Souldatos, https://mathoverflow.net/questions/411865
(CC BY-SA 4.0). Credit: @shalunov.

Given a singular cardinal κ below the first measurable cardinal, suppose
κ < 2^{<κ} < 2^κ. At this prescribed cardinality, the question asks for a
countably complete Boolean algebra on which every countably complete
ultrafilter is principal. We take “Given a κ” in the motivation to fix any
κ satisfying the displayed assumptions.

Here countable completeness of an algebra means existence of countable joins
(equivalently, countable meets by complementation). For a proper lattice
filter the complement dichotomy expresses maximality, and having a least
member expresses principality. We use the equivalent Ulam characterization
of lying below the first measurable cardinal. On every set of size at most κ,
each countably complete
ultrafilter on the full powerset is principal.
-/

namespace OMA.S_mo_411865

open Cardinal Set

universe u

/-- Existence of joins of countable sequences in the Boolean algebra. -/
def SigmaComplete (B : Type u) [BooleanAlgebra B] : Prop :=
  ∀ f : ℕ → B, ∃ b, IsLUB (Set.range f) b

/-- Every proper ultrafilter closed under countable meets is principal. -/
def HasOnlyPrincipalCCUltrafilters (B : Type u) [BooleanAlgebra B] : Prop :=
  ∀ F : Order.PFilter B, (⊥ : B) ∉ F →
    (∀ b : B, b ∈ F ∨ bᶜ ∈ F) →
    (∀ (f : ℕ → B) (a : B), (∀ n, f n ∈ F) → IsGLB (Set.range f) a → a ∈ F) →
    ∃ p : B, ∀ b : B, b ∈ F ↔ p ≤ b

/-- The least cardinal supporting a nonprincipal countably complete ultrafilter,
if one exists, is the first measurable cardinal. -/
def BelowFirstMeasurable (κ : Cardinal.{u}) : Prop :=
  ∀ X : Type u, #X ≤ κ → HasOnlyPrincipalCCUltrafilters (Set X)

theorem main : ∀ κ : Cardinal.{0}, κ.IsSingular →
    BelowFirstMeasurable κ →
    κ < 2 ^< κ → 2 ^< κ < 2 ^ κ →
    ∃ (B : Type) (_ : BooleanAlgebra B),
      #B = 2 ^< κ ∧ SigmaComplete B ∧ HasOnlyPrincipalCCUltrafilters B := by
  sorry

end OMA.S_mo_411865
