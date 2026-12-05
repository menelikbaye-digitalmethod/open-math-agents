import Mathlib.Data.Set.Card
import Mathlib.Logic.Equiv.Set

/-!
# The monochromatic principle and the axiom of choice

Source: https://mathoverflow.net/questions/451943
Credit: @yhay81

For a set `A`, let `[A]^A` be the collection of subsets `B ⊆ A` that admit a bijection
`B → A`. For `𝒮 ⊆ [A]^A`, a set `B ∈ [A]^A` is monochromatic with respect to `𝒮` if either
`𝒫(B) ∩ 𝒮 = ∅` or `𝒫(B) ∩ [A]^A ⊆ 𝒮`. The question body states, without proof, that the
principle (Non-Mono) is a theorem of ZF + AC:

  if `A` is an infinite set, then there is `𝒮 ⊆ [A]^A` such that no `B ∈ [A]^A` is
  monochromatic with respect to `𝒮`.

That statement is formalized here. Lean's ambient logic includes the axiom of choice, so this
is the ZF + AC version. Not stated here: the question actually asked, namely whether
(Non-Mono) implies the axiom of choice, the partition principle or the dual Cantor-Bernstein
theorem over ZF alone; that is a question about choiceless set theory and cannot be stated in
this classical setting.
-/

namespace OMA.S_mo_451943

/-- `Big A` is `[A]^A`: the subsets `B ⊆ A` for which there is a bijection `B → A`. -/
def Big {α : Type} (A : Set α) : Set (Set α) :=
  {B | B ⊆ A ∧ Nonempty (B ≃ A)}

/-- `B` is monochromatic with respect to `S`: either no subset of `B` lies in `S`, or every
subset of `B` that lies in `[A]^A` lies in `S`. -/
def Mono {α : Type} (A : Set α) (S : Set (Set α)) (B : Set α) : Prop :=
  (∀ C, C ⊆ B → C ∉ S) ∨ (∀ C, C ⊆ B → C ∈ Big A → C ∈ S)

/-- (Non-Mono): for every infinite `A` there is `S ⊆ [A]^A` such that no `B ∈ [A]^A` is
monochromatic with respect to `S`. -/
theorem main :
    ∀ (α : Type) (A : Set α), A.Infinite →
      ∃ S : Set (Set α), S ⊆ Big A ∧ ∀ B ∈ Big A, ¬ Mono A S B := by
  sorry

end OMA.S_mo_451943
