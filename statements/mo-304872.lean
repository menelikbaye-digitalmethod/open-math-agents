import Mathlib

/-!
# Hall's marriage theorem for a finite index set

The question asks when a family of sets indexed by a singular cardinal `κ`, each of size at most `λ`,
has a transversal given that every smaller subfamily has one. Formalized here: the finite case of Hall's
theorem: a family of finite sets over a finite index type in which every `s` indices cover at least `s`
elements has an injective choice function.

Source: https://mathoverflow.net/questions/304872
-/

namespace OMA.S_mo_304872

theorem main : ∀ (ι α : Type) [Fintype ι] [DecidableEq α] (t : ι → Finset α),
    (∀ s : Finset ι, s.card ≤ (s.biUnion t).card) → ∃ f : ι → α, Function.Injective f ∧ ∀ x, f x ∈ t x := by
  sorry

end OMA.S_mo_304872
