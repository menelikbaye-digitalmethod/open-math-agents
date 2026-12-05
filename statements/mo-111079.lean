import Mathlib

/-!
# MathOverflow 111079: Density of adjoint operators

Source: https://mathoverflow.net/questions/111079
Credit: @YevhenDiachenko0

For a non-reflexive Banach space `X`, embed `L(X)` into `L(X**)` by `Φ(T) = T**`. The question asks
whether the image `Φ(L(X))` is dense in `L(X**)` for the classical operator topologies, naming the
weak operator topology (WOT) and the strong operator topology (SOT). `main` asserts that for some
non-reflexive Banach space (over `ℝ` or `ℂ`, i.e. an `RCLike` field) the image is dense in at least
one of these two topologies; its refutation says that for every non-reflexive Banach space the
image is dense in neither. Conventions: non-reflexive means the canonical map `X → X**`
(`NormedSpace.inclusionInDoubleDual`) is not surjective; `T* f = f ∘ T`, `T** φ = φ ∘ T*`;
SOT on `L(X**)` is Mathlib's topology of pointwise convergence (`→Lₚₜ`, norm topology on the
target `X**`), WOT is Mathlib's `→WOT` (pointwise convergence against all of `(X**)*`).
Other topologies (the unspecified ones in the question) are not addressed.
-/

namespace OMA.S_mo_111079

open NormedSpace

/-- The Banach-space adjoint `T* : X* → X*`, `T* f = f ∘ T`. -/
noncomputable def dualMap {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (T : X →L[𝕜] X) : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X :=
  (ContinuousLinearMap.compL 𝕜 X X 𝕜).flip T

/-- The second adjoint `Φ(T) = T** : X** → X**`. -/
noncomputable def Phi {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (T : X →L[𝕜] X) :
    StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X) :=
  (ContinuousLinearMap.compL 𝕜 (StrongDual 𝕜 X) (StrongDual 𝕜 X) 𝕜).flip (dualMap T)

theorem main :
    ∃ (𝕜 X : Type) (_ : RCLike 𝕜) (_ : NormedAddCommGroup X) (_ : NormedSpace 𝕜 X)
      (_ : CompleteSpace X),
      ¬ Function.Surjective (inclusionInDoubleDual 𝕜 X) ∧
      (Dense (Set.range fun T : X →L[𝕜] X =>
          ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜)
            (StrongDual 𝕜 (StrongDual 𝕜 X)) (StrongDual 𝕜 (StrongDual 𝕜 X)) (Phi T)) ∨
       Dense (Set.range fun T : X →L[𝕜] X =>
          (ContinuousLinearMapWOT.ofCLM (Phi T) :
            StrongDual 𝕜 (StrongDual 𝕜 X) →WOT[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X)))) := by
  sorry

end OMA.S_mo_111079
