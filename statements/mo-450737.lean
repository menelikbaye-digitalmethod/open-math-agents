import Mathlib

open scoped BigOperators ContDiff Classical
open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace

namespace OMA.S_mo_450737

/-!
MathOverflow 450737 asks whether Schanuel's asymptotic count for the *standard* height
`H(x) = ∏_v max_i |x_i|_v` on `ℙⁿ(K)` (whose archimedean factors are not smooth) can be
deduced from the version for *smooth* heights, such as the ones handled by the Fourier /
Poisson-summation method of Chambert-Loir and Tschinkel.

Answer: yes. If, for every choice of smooth archimedean metrics, the number of points of height
at most `B` is asymptotic to `C · (∏_v vol{N_v ≤ 1}) · B^{n+1}` (this is the form of Schanuel's
count for smooth metrics, with `C` the usual arithmetic constant of `K` and `n`), then the
same asymptotic holds for the standard height, whose local volumes are `2^{n+1}` at real places
and `π^{n+1}` at complex places. The proof squeezes the max-norm between `L^{2k}`-norms, which
are smooth away from the origin, and lets `k → ∞`.
-/

/-- A smooth archimedean metric on `O(1)` written in coordinates on `𝕜^{n+1}` (`𝕜 = ℝ` or `ℂ`):
a continuous function, absolutely homogeneous of degree one, positive away from the origin, and
`C^∞` (as a function of the underlying real coordinates) away from the origin.
The max-norm `y ↦ max_i |y_i|` defining the standard height has every property except smoothness. -/
def IsSmoothMetric (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (N : (Fin (n + 1) → 𝕜) → ℝ) : Prop :=
  Continuous N ∧ (∀ (c : 𝕜) (y : Fin (n + 1) → 𝕜), N (c • y) = ‖c‖ * N y) ∧
    (∀ y : Fin (n + 1) → 𝕜, y ≠ 0 → 0 < N y) ∧ ContDiffOn ℝ ∞ N {y | y ≠ 0}

/-- The height of `x ∈ K^{n+1}` attached to archimedean metrics `NR w` (real places `w`) and
`NC w` (complex places `w`), with the standard metrics at the finite places:
`∏_{w real} NR_w(σ_w x) · ∏_{w complex} NC_w(σ_w x)^2 · ∏_{v finite} max_i |x_i|_v`.
With `NR w = NC w = ‖·‖` (the sup norm) this is the standard height `Height.mulHeight`. -/
noncomputable def metricHeight {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (NR : {w : InfinitePlace K // w.IsReal} → (Fin (n + 1) → ℝ) → ℝ)
    (NC : {w : InfinitePlace K // w.IsComplex} → (Fin (n + 1) → ℂ) → ℝ)
    (x : Fin (n + 1) → K) : ℝ :=
  (∏ w, NR w (fun i => embedding_of_isReal w.2 (x i))) *
    (∏ w, NC w (fun i => w.1.embedding (x i)) ^ 2) *
    ∏ᶠ v : FinitePlace K, ⨆ i, v (x i)

/-- The number of points `P ∈ ℙⁿ(K)` whose height (for the metrics `NR`, `NC`) is at most `B`;
the height of `P` is computed on a representative (it does not depend on the choice when the
metrics are homogeneous, by the product formula). -/
noncomputable def metricCount (K : Type*) [Field K] [NumberField K] (n : ℕ)
    (NR : {w : InfinitePlace K // w.IsReal} → (Fin (n + 1) → ℝ) → ℝ)
    (NC : {w : InfinitePlace K // w.IsComplex} → (Fin (n + 1) → ℂ) → ℝ) (B : ℝ) : ℕ :=
  {P : Projectivization K (Fin (n + 1) → K) | metricHeight NR NC P.rep ≤ B}.ncard

/-- The product of the local volumes `vol{y ∈ K_w^{n+1} : N_w(y) ≤ 1}` over the archimedean
places (Lebesgue measure on `ℝ^{n+1}`, resp. on `ℂ^{n+1} ≅ ℝ^{2n+2}`). -/
noncomputable def metricVolume {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (NR : {w : InfinitePlace K // w.IsReal} → (Fin (n + 1) → ℝ) → ℝ)
    (NC : {w : InfinitePlace K // w.IsComplex} → (Fin (n + 1) → ℂ) → ℝ) : ℝ :=
  (∏ w, (volume {y : Fin (n + 1) → ℝ | NR w y ≤ 1}).toReal) *
    ∏ w, (volume {z : Fin (n + 1) → ℂ | NC w z ≤ 1}).toReal

/-- The number of points of `ℙⁿ(K)` of standard height `H(P) = ∏_v max_i |x_i|_v` at most `B`. -/
noncomputable def standardCount (K : Type*) [Field K] [NumberField K] (n : ℕ) (B : ℝ) : ℕ :=
  {P : Projectivization K (Fin (n + 1) → K) | Projectivization.mulHeight P ≤ B}.ncard

/-- Schanuel's asymptotic for all smooth heights (hypothesis `hsmooth`, with constant
`C · ∏ local volumes`) implies Schanuel's asymptotic for the standard (non-smooth) height:
`#{P ∈ ℙⁿ(K) : H(P) ≤ B} ~ C · 2^{(n+1) r₁} · π^{(n+1) r₂} · B^{n+1}`. -/
theorem main : ∀ (K : Type*) [Field K] [NumberField K] (n : ℕ) (C : ℝ), 0 < C →
    (∀ (NR : {w : InfinitePlace K // w.IsReal} → (Fin (n + 1) → ℝ) → ℝ)
      (NC : {w : InfinitePlace K // w.IsComplex} → (Fin (n + 1) → ℂ) → ℝ),
      (∀ w, IsSmoothMetric ℝ n (NR w)) → (∀ w, IsSmoothMetric ℂ n (NC w)) →
      Tendsto (fun B : ℝ => (metricCount K n NR NC B : ℝ) / B ^ (n + 1)) atTop
        (𝓝 (C * metricVolume NR NC))) →
    Tendsto (fun B : ℝ => (standardCount K n B : ℝ) / B ^ (n + 1)) atTop
      (𝓝 (C * 2 ^ ((n + 1) * nrRealPlaces K) * Real.pi ^ ((n + 1) * nrComplexPlaces K))) := by
  sorry

end OMA.S_mo_450737
