import Mathlib

/-!
# essential self-adjointess for operators that can be factorized as $TT^*$

Source: https://mathoverflow.net/questions/256621
Credit: @marcusbuffett

Take the initial domain to be the whole source Hilbert space. The
counterexample has (T^*T=1), so its semigroup is scalar multiplication
and preserves the domain. The inclusion of (T^*(T(D))) in (D) also
holds. The target for (TT^*) is the original Hilbert space (Y).
-/

namespace OMA.S_mo_256621

abbrev Target := WithLp 2 (ℝ × ℝ)

/-- Essential self-adjointness means the graph closure is self-adjoint. -/
def EssentiallySelfAdjoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (A : E →ₗ.[ℝ] E) : Prop :=
  A.IsClosable ∧ IsSelfAdjoint A.closure

theorem main :
    ∃ T : ℝ →L[ℝ] Target, Function.Injective T ∧
      T.adjoint.comp T = ContinuousLinearMap.id ℝ ℝ ∧
      EssentiallySelfAdjoint ((T.adjoint.comp T).toPMap ⊤) ∧
      ¬ EssentiallySelfAdjoint ((T.comp T.adjoint).toPMap T.toLinearMap.range) := by
  sorry

end OMA.S_mo_256621
