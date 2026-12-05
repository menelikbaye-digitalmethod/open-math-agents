import Mathlib
/-! # Decomposition of tensors
https://mathoverflow.net/questions/421224

We test the proposed trace-free symmetrized-gradient plus Codazzi decomposition
on the standard flat three-torus `ℝ³/(2πℤ)³`. We use the Fourier model: smooth
real sections are represented by rapidly decreasing coefficients with conjugate
symmetry. Each coefficient is a diagonal polynomial in the tangent variables
`X = v₁`, `Y = v₂ + i v₃`, `Z = v₂ - i v₃`. The metric is `X²+YZ`.
-/
namespace OMA.S_mo_421224
open MvPolynomial
abbrev P := MvPolynomial (Fin 3) ℂ
abbrev Freq := Fin 3 → ℤ
abbrev Field := Freq → P
noncomputable def metric : P := X 0 ^ 2 + X 1 * X 2
/-- The linear polynomial `n · v`. -/
noncomputable def symbol (n : Freq) : P := C (n 0 : ℂ) * X 0 + C (((n 1 : ℂ) - Complex.I * (n 2 : ℂ))/2) * X 1 + C (((n 1 : ℂ) + Complex.I * (n 2 : ℂ))/2) * X 2
/-- The tangent-variable Laplacian; its kernel represents trace-free tensors. -/
noncomputable def lap (p : P) : P := pderiv 0 (pderiv 0 p) + C 4 * pderiv 1 (pderiv 2 p)
noncomputable def conjP (p : P) : P := rename (Equiv.swap (1 : Fin 3) 2) (map (starRingEnd ℂ) p)
def Tensor (k : ℕ) (t : Field) : Prop := (∀ n, (t n).IsHomogeneous k) ∧ (∀ n, t (-n) = conjP (t n)) ∧ ∀ (d : Fin 3 →₀ ℕ) (r : ℕ), ∃ B : ℝ, ∀ n, (1 + ∑ j, |(n j : ℝ)|)^r * ‖coeff d (t n)‖ ≤ B
/-- The Fourier form of the Codazzi equation: the frequency covector wedged with
    the tangent-variable gradient vanishes. -/
def Codazzi (c : Field) : Prop := ∀ n i j, pderiv i (symbol n) * pderiv j (c n) = pderiv j (symbol n) * pderiv i (c n)
/-- Existence of the proposed decomposition in every higher rank. The gradient
term is taken modulo metric multiples, i.e. with trace-free projection. -/
theorem main : ∀ k ≥ 3, ∀ t : Field, Tensor k t → (∀ n, lap (t n) = 0) → ∃ a c : Field, Tensor (k-1) a ∧ Tensor k c ∧ (∀ n, lap (c n) = 0) ∧ Codazzi c ∧ ∀ n, ∃ q : P, t n = C Complex.I * symbol n * a n + metric * q + c n := by sorry
end OMA.S_mo_421224
