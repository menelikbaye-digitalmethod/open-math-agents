import Mathlib
/-! # An ODE argument of Hitchin
https://mathoverflow.net/questions/344237 -/
namespace OMA.S_mo_344237
open Set Filter Topology Matrix
open scoped Matrix.Norms.Frobenius
abbrev V (n : ℕ) := Fin n → ℂ
abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
theorem main : ∀ (n : ℕ) (ε : ℝ), 0 < ε → ∀ (A : M n) (S : ℝ → M n),
 A.conjTranspose = -A → (∀ t ∈ Ioo (-ε) ε, (S t).conjTranspose = -S t) →
 AnalyticOnNhd ℝ S (Ioo (-ε) ε) → ∀ (lam : Fin n → ℂ) (v : Module.Basis (Fin n) ℂ (V n)),
 Function.Injective lam → (∀ j, A.mulVec (v j) = lam j • v j) →
 ∃ x : Fin n → ℝ → V n, (∀ t ∈ Ioo 0 ε, LinearIndependent ℂ (fun j => x j t)) ∧
 (∀ j t, t ∈ Ioo 0 ε → HasDerivAt (x j) ((Complex.I / (t : ℂ)) • A.mulVec (x j t) + Complex.I • (S t).mulVec (x j t)) t) ∧
 ∀ j, Tendsto (fun t : ℝ => (t : ℂ) ^ (-lam j) • x j t) (𝓝[>] 0) (𝓝 (v j)) := by sorry
end OMA.S_mo_344237
