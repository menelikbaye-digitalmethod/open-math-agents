import Mathlib

/-! # Optimal/Stable/...? discretization of second (higher) order ODEs
Source: https://mathoverflow.net/questions/397531
-/
namespace OMA.S_mo_397531

/-- Equality of the one-step relations, even for implicit tableaux: for any acceleration stages `K` and any candidate output `(X,V)`, the first-order RK equations admit velocity stages `U` iff the direct second-order equations hold. -/
theorem main :
  ∀ (n : ℕ) (a : Fin n → Fin n → ℝ) (b c : Fin n → ℝ)
    (t h x v : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (K : Fin n → ℝ) (X V : ℝ),
    (∃ U : Fin n → ℝ,
      (∀ i, U i = v + h * ∑ j, a i j * K j) ∧
      (∀ i, K i = f (t + h * c i) (x + h * ∑ j, a i j * U j) (U i)) ∧
      X = x + h * ∑ i, b i * U i ∧ V = v + h * ∑ i, b i * K i) ↔
    (∀ i, K i = f (t + h * c i)
      (x + h * (∑ j, a i j) * v + h^2 * ∑ j, (∑ l, a i l * a l j) * K j)
      (v + h * ∑ j, a i j * K j)) ∧
    X = x + h * (∑ i, b i) * v + h^2 * ∑ j, (∑ i, b i * a i j) * K j ∧
    V = v + h * ∑ i, b i * K i := by sorry
end OMA.S_mo_397531
