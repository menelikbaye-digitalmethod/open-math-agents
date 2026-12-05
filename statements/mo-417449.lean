import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.Noetherian

/-!
# On the descent of noetherianess along completion

Source: https://mathoverflow.net/questions/417449

The question asks for a nontrivial condition on a commutative local ring under
which Noetherianity descends from its maximal-ideal adic completion. The
condition here is that every finitely generated ideal is closed in the
maximal-ideal adic topology. For an ideal `J`, this means that `A ⧸ J` is
separated for the maximal-ideal adic filtration, expressed by `IsHausdorff`.
When the completion is Noetherian, this condition is both sufficient and
necessary.
-/

namespace OMA.S_mo_417449

theorem main :
    ∀ (A : Type*) [CommRing A] [IsLocalRing A],
      IsNoetherianRing (AdicCompletion (IsLocalRing.maximalIdeal A) A) →
        (IsNoetherianRing A ↔
          ∀ J : Ideal A, J.FG → IsHausdorff (IsLocalRing.maximalIdeal A) (A ⧸ J)) := by
  sorry

end OMA.S_mo_417449
