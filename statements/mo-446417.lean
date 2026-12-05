import Mathlib
/-! PCA-like method for filtering known variances. https://mathoverflow.net/questions/446417 -/
namespace OMA.S_mo_446417
open InnerProductSpace
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
theorem main : ∀ {m n k : ℕ} [NeZero m] [NeZero n] [NeZero k]
    (X : E n →L[ℝ] E m) (Y : E k →L[ℝ] E m),
    let P := (LinearMap.range Y.toLinearMap).starProjection
    let F := P.comp X
    let A := F.adjoint.comp F
    ∃ (b : OrthonormalBasis (Fin n) ℝ (E n)) (L : Fin n → ℝ), Antitone L ∧
      (∀ i, A (b i) = L i • b i) ∧
      (∀ v, ‖F v‖ ^ 2 = ∑ i, L i * (b.repr v i)^2) ∧
      ∀ i v, ‖v‖ = 1 → (∀ j < i, b.repr v j = 0) → ‖F v‖ ^ 2 ≤ L i := by sorry
end OMA.S_mo_446417
