import Mathlib

/-!
# Hall's theorem for systems of distinct representatives

The question asks for a system of representative edges for a family of graphs, a variant of a system
of distinct representatives. Formalized here: Hall's theorem for the classical case: a family of finite
sets over a finite index type in which every `s` indices cover at least `s` elements has an injective
choice function.

Source: https://mathoverflow.net/questions/91373
-/

namespace OMA.S_mo_91373

theorem main : ∀ (ι α : Type) [Fintype ι] [DecidableEq α] (t : ι → Finset α),
    (∀ s : Finset ι, s.card ≤ (s.biUnion t).card) → ∃ f : ι → α, Function.Injective f ∧ ∀ x, f x ∈ t x := by
  sorry

end OMA.S_mo_91373
