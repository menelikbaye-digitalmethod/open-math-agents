import Mathlib

/-!
# Almost invariant half space for a dual of a restricted operator

Source: https://mathoverflow.net/questions/241747
Credit: @Aryan-Poonacha

The source: let `X` be an infinite-dimensional Banach space and `T` a bounded operator on `X`.
A closed subspace `Y` is an almost-invariant halfspace (AIHS) for `T` when `T Y ⊆ Y + E` for some
finite-dimensional subspace `E`, and `Y` has infinite dimension and infinite codimension. Let `W`
be a finite-codimensional `T`-invariant subspace and `S = T|_W`. The question: if the dual
operator `S*` on `W*` admits an AIHS, does `T*` on `X*` admit an AIHS?

Conventions taken here (the standard reading):
* the scalars are `ℝ` or `ℂ` (any `RCLike` field); the source notes that the real case is the
  interesting one, and the statement covers both;
* `W` is a closed subspace (subspaces of Banach spaces are closed in this literature), so `W` is a
  normed space and `S` a bounded operator on it;
* `X*`, `W*` are the norm duals (continuous linear functionals), `T* f = f ∘ T`, and the AIHS in
  `X*` and `W*` are norm-closed subspaces;
* codimension of `Y` in `E` is the dimension of the quotient `E / Y`.
-/

namespace OMA.S_mo_241747

/-- `Y` is an almost-invariant halfspace for the operator `A` on the normed space `E`. -/
def IsAIHS {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (A : E →ₗ[𝕜] E) (Y : Submodule 𝕜 E) : Prop :=
  IsClosed (Y : Set E) ∧
    (∃ F : Submodule 𝕜 E, FiniteDimensional 𝕜 F ∧ Y.map A ≤ Y ⊔ F) ∧
    ¬ FiniteDimensional 𝕜 Y ∧ ¬ FiniteDimensional 𝕜 (E ⧸ Y)

/-- The dual operator `A* f = f ∘ A` on the dual space `E*`. -/
def dualOp {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (A : E →L[𝕜] E) : StrongDual 𝕜 E →ₗ[𝕜] StrongDual 𝕜 E where
  toFun f := f.comp A
  map_add' f g := ContinuousLinearMap.add_comp f g A
  map_smul' c f := ContinuousLinearMap.smul_comp c f A

/-- The restriction `S = T|_W` of `T` to a `T`-invariant subspace `W`. -/
def restrictOp {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (T : X →L[𝕜] X) (W : Submodule 𝕜 X) (hW : ∀ w ∈ W, T w ∈ W) : W →L[𝕜] W :=
  (T.comp W.subtypeL).codRestrict W fun w => hW w w.2

/-- If `S*` admits an almost-invariant halfspace, so does `T*`. -/
theorem main :
    ∀ (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X],
      ¬ FiniteDimensional 𝕜 X →
      ∀ (T : X →L[𝕜] X) (W : Submodule 𝕜 X), IsClosed (W : Set X) →
        FiniteDimensional 𝕜 (X ⧸ W) → ∀ hW : (∀ w ∈ W, T w ∈ W),
          (∃ H : Submodule 𝕜 (StrongDual 𝕜 W), IsAIHS (dualOp (restrictOp T W hW)) H) →
          ∃ G : Submodule 𝕜 (StrongDual 𝕜 X), IsAIHS (dualOp T) G := by
  sorry

end OMA.S_mo_241747
