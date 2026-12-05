import Mathlib

/-! # The significant role of dual frames in the progress of Frame theory
Source: https://mathoverflow.net/questions/325011

The Bessel condition is expressed in operator form: the inner-product coefficients
form a bounded analysis map into ℓ². For the frame this map is also bounded below.
If dual coefficients synthesize the signal with the original frame, then the
original frame coefficients likewise decode with the dual sequence.
-/
namespace OMA.S_mo_325011

abbrev Coeff (𝕜 : Type*) [RCLike 𝕜] := lp (fun _ : ℕ => 𝕜) 2

theorem main : ∀ {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [Nontrivial H]
    (ζ η : ℕ → H) (Z E : H →L[𝕜] Coeff 𝕜),
    (∀ x i, (Z x) i = inner 𝕜 (ζ i) x) →
    (∀ x i, (E x) i = inner 𝕜 (η i) x) →
    (∃ a : ℝ, 0 < a ∧ ∀ x : H, a * ‖x‖ ≤ ‖Z x‖) →
    (∀ x : H, HasSum (fun i => inner 𝕜 (η i) x • ζ i) x) →
    (ContinuousLinearMap.adjoint E).comp Z = ContinuousLinearMap.id 𝕜 H ∧
    ∀ x : H, HasSum (fun i => inner 𝕜 (ζ i) x • η i) x := by sorry

end OMA.S_mo_325011
