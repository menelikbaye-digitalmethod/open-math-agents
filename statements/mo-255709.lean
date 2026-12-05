import Mathlib

namespace OMA.S_mo_255709

/-- The trace in the Itō–Stratonovich correction.
Source: https://mathoverflow.net/questions/255709

At a fixed point, `σ` and `D` are the diffusion and its derivative on the
unweighted noise space. For a nonnegative summable covariance spectrum,
the contraction uses the covariance square root in *both* noise slots.
It is an absolutely convergent vector trace, with the stated norm bound,
whose pairings are the corresponding scalar diagonal traces. -/
theorem main :
    ∀ {ι U H : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (e : HilbertBasis ι ℝ U) (Q : U →L[ℝ] U) (q : ι → ℝ)
      (σ : U →L[ℝ] H) (D : H →L[ℝ] U →L[ℝ] H),
      (∀ j, Q (e j) = q j • e j) → (∀ j, 0 ≤ q j) → Summable q →
      let f := fun j => Real.sqrt (q j) • e j
      let a := fun j => D (σ (f j)) (f j)
      Summable (fun j => ‖a j‖) ∧
      (1 / 2 : ℝ) • (∑' j, a j) =
        (1 / 2 : ℝ) • (∑' j, D (σ (Q (e j))) (e j)) ∧
      ‖(1 / 2 : ℝ) • (∑' j, a j)‖ ≤ (1 / 2 : ℝ) * (‖D‖ * ‖σ‖) * (∑' j, q j) ∧
      ∀ ℓ : H →L[ℝ] ℝ,
        ℓ ((1 / 2 : ℝ) • (∑' j, a j)) = (1 / 2 : ℝ) * (∑' j, q j * ℓ (D (σ (e j)) (e j))) := by
  sorry

end OMA.S_mo_255709
