import Mathlib

/-!
# Injectivity of a rectangular logistic network

Source: https://mathoverflow.net/questions/164034
Credit: @marcusbuffett

A sufficient condition is that the input matrix have full column rank and that the output matrix be its transpose. Dimensions follow the displayed composition in the question.
-/

namespace OMA.S_mo_164034

theorem main : ∀ (n p : ℕ), n < p →
    ∀ (A : Matrix (Fin p) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ),
    Function.Injective A.mulVec → B = A.transpose → ∀ b : Fin p → ℝ,
    Function.Injective (fun x : Fin n → ℝ =>
      B.mulVec (fun i => Real.sigmoid (A.mulVec x i + b i))) := by sorry

end OMA.S_mo_164034
