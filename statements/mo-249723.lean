import Mathlib
/-! # Asymptotic rate of multivariate normal sample mean
https://mathoverflow.net/questions/249723

A uniform tail bound giving stochastic order p/n. Only coordinate second moments and independence across observations are needed: Gaussianity guarantees square integrability and the eigenvalue bound implies the coordinate variance bounds.
-/
namespace OMA.S_mo_249723
open MeasureTheory ProbabilityTheory
open scoped BigOperators
theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (X : Fin n → Ω → Fin p → ℝ)
    (μ : Fin p → ℝ) (C : ℝ) (hC : 0 < C) (hi : iIndepFun X P)
    (h₂ : ∀ i j, MemLp (fun ω => X i ω j) 2 P)
    (hm : ∀ i j, ∫ ω, X i ω j ∂P = μ j)
    (hv : ∀ i j, Var[fun ω => X i ω j; P] ≤ C)
    (ε : ℝ) (hε : 0 < ε),
    P.real {ω | ε ≤ ∑ j, ((∑ i, X i ω j) / n - μ j)^2} ≤ C * p / (n * ε) := by sorry
end OMA.S_mo_249723
