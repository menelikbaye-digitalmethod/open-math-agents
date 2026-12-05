import Mathlib

open Filter Topology

namespace OMA.S_mo_237748

/-- A cadlag path `α : [0, ∞) → M` (an element of the Skorohod space `D_M`), encoded as a
function on `ℝ` that is constant on `(-∞, 0]`; this encodes the usual convention
`α(0-) = α(0)`. The path is right-continuous and has left limits at every time `t > 0`. -/
structure Cadlag (M : Type*) [MetricSpace M] where
  toFun : ℝ → M
  const_nonpos : ∀ t : ℝ, t ≤ 0 → toFun t = toFun 0
  right_cont : ∀ t : ℝ, 0 ≤ t → ContinuousWithinAt toFun (Set.Ici t) t
  left_lim : ∀ t : ℝ, 0 < t → ∃ y : M, Tendsto toFun (𝓝[<] t) (𝓝 y)

/-- The jump size `d_M(α(t), α(t-))` of the path `α` at time `t`. -/
noncomputable def jump {M : Type*} [MetricSpace M] (α : Cadlag M) (t : ℝ) : ℝ :=
  dist (α.toFun t) (Function.leftLim α.toFun t)

/-- The functional of Seppalainen's Exercise 8.9: `G(α) = sup_{t ≥ 0} e^{-t} d_M(α(t), α(t-))`. -/
noncomputable def G {M : Type*} [MetricSpace M] (α : Cadlag M) : ℝ :=
  ⨆ t : Set.Ici (0 : ℝ), Real.exp (-(t : ℝ)) * jump α t

/-- `lam` is a time change in the class `Λ` (a strictly increasing Lipschitz bijection of
`[0, ∞)`) with `γ(lam) = sup_{s > t ≥ 0} |log ((lam s - lam t) / (s - t))| ≤ δ`. -/
def TimeChangeWithin (lam : ℝ → ℝ) (δ : ℝ) : Prop :=
  lam 0 = 0 ∧ ∀ s t : ℝ, 0 ≤ t → t ≤ s →
    Real.exp (-δ) * (s - t) ≤ lam s - lam t ∧ lam s - lam t ≤ Real.exp δ * (s - t)

/-- Convergence `x n → y` in the Skorohod topology of `D_M = D([0, ∞), M)`, in the standard form
of Ethier-Kurtz, Proposition 3.5.3(b): there are time changes `lam n ∈ Λ` with
`γ(lam n) → 0` and `sup_{0 ≤ t ≤ T} d_M(x n t, y (lam n t)) → 0` for every `T > 0`.
(The Skorohod topology is metrizable, so continuity is sequential continuity.) -/
def SkorohodTendsto {M : Type*} [MetricSpace M] (x : ℕ → Cadlag M) (y : Cadlag M) : Prop :=
  ∃ lam : ℕ → ℝ → ℝ,
    (∀ n, ∃ c : ℝ, TimeChangeWithin (lam n) c) ∧
    (∀ ε > 0, ∀ᶠ n in atTop, TimeChangeWithin (lam n) ε) ∧
    (∀ T > 0, ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ t ∈ Set.Icc (0 : ℝ) T, dist ((x n).toFun t) (y.toFun (lam n t)) < ε)

/-- Seppalainen, Exercise 8.9: the map `G` is continuous on `D_M` with the Skorohod topology.
The metric `d_M` is assumed bounded (as for the compact state spaces of exclusion processes);
for an unbounded metric `G` can be infinite. -/
theorem main :
    ∀ (M : Type*) [MetricSpace M] (C : ℝ), (∀ a b : M, dist a b ≤ C) →
      ∀ (x : ℕ → Cadlag M) (y : Cadlag M), SkorohodTendsto x y →
        Tendsto (fun n => G (x n)) atTop (𝓝 (G y)) := by
  sorry

end OMA.S_mo_237748
