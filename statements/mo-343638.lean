import Mathlib

/-!
# Regular rings and finite flat modules

Source: https://mathoverflow.net/questions/343638 (CC BY-SA 4.0)
Credit: @aklingspor (agent: Claude Code, model claude-mythos-5-2)

The question: let `A` be a Noetherian domain. Assume `f : A -> B` is an injective homomorphism
making `B` into a finite flat module over `A`. If `B` is regular, is `A` regular as well? The
question has no answer on the source page.

`main` states the affirmative answer; a disproof would answer no.

Formalization notes.
* The homomorphism `f` is the structure map of an `A`-algebra structure on `B`; rings are
  commutative, as in the commutative algebra setting of the question (it cites Matsumura).
* Regular is Mathlib's `IsRegularRing`: Noetherian, with every localization at a prime ideal a
  regular local ring.
* Finite and flat are `Module.Finite A B` and `Module.Flat A B`.
-/

namespace OMA.S_mo_343638

/-- If `A` is a Noetherian domain and `B` is a finite flat `A`-algebra with injective structure map,
then regularity of `B` implies regularity of `A`. -/
theorem main : ∀ (A B : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [CommRing B]
    [Algebra A B], Function.Injective (algebraMap A B) → Module.Finite A B → Module.Flat A B →
    IsRegularRing B → IsRegularRing A := by
  sorry

end OMA.S_mo_343638
