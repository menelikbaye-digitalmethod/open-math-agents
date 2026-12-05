import Mathlib

/-!
# Continuity of stable and unstable subbundles for hyperbolic sets of flows
Source: https://mathoverflow.net/questions/299381
Credit: @pankajarm
What is stated: Let `Φ : ℝ × E → E` be a `C^1` flow on a finite-dimensional real normed space `E`,
and let `Λ ⊆ E` be a compact `Φ`-invariant set without fixed points (i.e. the flow velocity
`flowVec Φ x ≠ 0` on `Λ`). Suppose that at each `x ∈ Λ` there is a `DΦ_t`-invariant direct-sum
splitting `E = ℝ · flowVec Φ x ⊕ Es x ⊕ Eu x` satisfying the uniform exponential growth conditions
`‖DΦ_t(x) v‖ ≤ C exp(-lam t) ‖v‖` for `v ∈ Es x, t ≥ 0` and
`‖DΦ_{-t}(x) v‖ ≤ C exp(-lam t) ‖v‖` for `v ∈ Eu x, t ≥ 0` (with `C > 0, lam > 0`), with no prior
continuity assumption on `Es` or `Eu`. Then the splitting projections `π0, πs, πu : Λ → E →L[ℝ] E`
onto `ℝ · flowVec Φ x`, `Es x`, and `Eu x` are continuous on `Λ`, and the dimensions
`finrank ℝ (Es x)` and `finrank ℝ (Eu x)` are locally constant on `Λ`.
Reading choices: Continuity of subbundles is a local property on a smooth manifold, so working in a
trivialized tangent bundle on a finite-dimensional real normed space `E` captures the exact
phenomenon without requiring manifold bundle machinery. Continuity of the subbundles `Es` and `Eu`
is expressed by continuity of the associated splitting projections `Λ → E →L[ℝ] E` together with
local constancy of their fiber dimensions.
Asks left out: None; the question is a single yes/no question asking whether continuity of `Es` and
`Eu` follows from the growth conditions rather than having to be hypothesized.
How it is settled: Proved. The uniform exponential bounds on `Es` and `Eu` together with the bounded
norm ratio of the nonvanishing continuous velocity field on compact `Λ` characterize `Es x` (resp.
`Eu x`) as the set of vectors decaying at rate `C exp(-lam t)` in forward (resp. backward) time.
Hence `Es`, `Eu`, and `ℝ · flowVec Φ` all have closed graphs over `Λ`. By finite-dimensional sphere
compactness, the splitting projections are bounded and continuous on `Λ`, which in turn implies
lower semicontinuity of all three fiber dimensions and therefore local constancy of each dimension.
-/

namespace OMA.S_mo_299381

/-- The generating vector field `X(x) = d/dt|_{t=0} Φ(t, x)` of a flow `Φ`. -/
noncomputable def flowVec {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : ℝ × E → E) (x : E) : E :=
  deriv (fun t => Φ (t, x)) 0

/-- The spatial Fréchet derivative `D_x Φ_t(x)` of a flow `Φ` at time `t` and point `x`. -/
noncomputable def flowDeriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : ℝ × E → E) (t : ℝ) (x : E) : E →L[ℝ] E :=
  fderiv ℝ (fun y => Φ (t, y)) x

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (Φ : ℝ × E → E) (Λ : Set E)
      (Es Eu : E → Submodule ℝ E) (C lam : ℝ),
      ContDiff ℝ 1 Φ →
      (∀ x, Φ (0, x) = x) →
      (∀ s t x, Φ (s + t, x) = Φ (s, Φ (t, x))) →
      IsCompact Λ →
      (∀ t : ℝ, ∀ x ∈ Λ, Φ (t, x) ∈ Λ) →
      (∀ x ∈ Λ, flowVec Φ x ≠ 0) →
      (∀ x ∈ Λ, (Submodule.span ℝ {flowVec Φ x} ⊔ Es x) ⊔ Eu x = ⊤) →
      (∀ x ∈ Λ, Disjoint (Submodule.span ℝ {flowVec Φ x}) (Es x ⊔ Eu x)) →
      (∀ x ∈ Λ, Disjoint (Es x) (Eu x)) →
      (∀ (t : ℝ), ∀ x ∈ Λ, ∀ v ∈ Es x, flowDeriv Φ t x v ∈ Es (Φ (t, x))) →
      (∀ (t : ℝ), ∀ x ∈ Λ, ∀ v ∈ Eu x, flowDeriv Φ t x v ∈ Eu (Φ (t, x))) →
      0 < C →
      0 < lam →
      (∀ x ∈ Λ, ∀ t : ℝ, 0 ≤ t → ∀ v ∈ Es x,
        ‖flowDeriv Φ t x v‖ ≤ C * Real.exp (-lam * t) * ‖v‖) →
      (∀ x ∈ Λ, ∀ t : ℝ, 0 ≤ t → ∀ v ∈ Eu x,
        ‖flowDeriv Φ (-t) x v‖ ≤ C * Real.exp (-lam * t) * ‖v‖) →
      (∃ (π0 πs πu : Λ → E →L[ℝ] E),
        Continuous π0 ∧ Continuous πs ∧ Continuous πu ∧
        ∀ (x : Λ) (v : E),
          π0 x v ∈ Submodule.span ℝ {flowVec Φ x.1} ∧
          πs x v ∈ Es x.1 ∧
          πu x v ∈ Eu x.1 ∧
          π0 x v + πs x v + πu x v = v) ∧
      IsLocallyConstant (fun x : Λ => Module.finrank ℝ (Es x.1)) ∧
      IsLocallyConstant (fun x : Λ => Module.finrank ℝ (Eu x.1)) := by
  sorry

end OMA.S_mo_299381
