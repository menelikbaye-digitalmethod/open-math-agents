import Mathlib

/-!
# Strong convergence of zero-set indicators for convergent sequences in `H^1_0(Ω)`

Source: https://mathoverflow.net/questions/354257

Let `Ω` be a bounded and smooth domain. Suppose `u_n → u` in `H^1_0(Ω)`.
The question asks whether there must exist a subsequence `u_{n_k}` and a function `g`
such that `χ_{u_{n_k} = 0} → g` strongly in some `L^p(Ω)` space (`1 ≤ p < ∞`).

Translation choices:
* `Ω ⊆ Fin d → ℝ` (`1 ≤ d`) is a bounded, open, connected set with smooth (`C^∞`) boundary,
  defined as a regular sublevel set `{x | Φ x < 0}` with `Φ ∈ C^∞` and `DΦ ≠ 0` on `{Φ = 0}`.
* Elements of `H^1_0(Ω)` are represented by pairs `(v, Dv)` in the `L^2(Ω) × L^2(Ω)` closure of
  `{(φ, Dφ) | φ ∈ C^∞_c(Ω)}`, and `u_n → u` in `H^1_0(Ω)` means `u_n → u` in `L^2(Ω)` and
  `Du_n → Du` in `L^2(Ω)`.
* Strong convergence of `χ_{u_{n_k} = 0}` in `L^p(Ω)` (`1 ≤ p < ∞`) means
  `eLpNorm (χ_{u_{n_k} = 0} - g) (ENNReal.ofReal p) (volume.restrict Ω) → 0` for a
  measurable `g` on `Ω`.
-/

namespace OMA.S_mo_354257

open MeasureTheory Filter
open scoped Topology

/-- A bounded open connected set `Ω ⊆ Fin d → ℝ` with smooth (`C^∞`) boundary given as a
regular sublevel set `{x | Φ x < 0}` where `DΦ ≠ 0` on `{Φ = 0}`. -/
def IsSmoothBoundedDomain {d : ℕ} (Ω : Set (Fin d → ℝ)) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω ∧
    ∃ Φ : (Fin d → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) Φ ∧ Ω = {x | Φ x < 0} ∧
      ∀ x, Φ x = 0 → fderiv ℝ Φ x ≠ 0

/-- Membership of `(v, Dv)` in `H^1_0(Ω)`, defined as the `L^2(Ω) × L^2(Ω)` closure of
smooth compactly supported functions `φ ∈ C^∞_c(Ω)` and their derivatives `Dφ`. -/
def InH1Zero {d : ℕ} (Ω : Set (Fin d → ℝ))
    (v : (Fin d → ℝ) → ℝ) (Dv : (Fin d → ℝ) → ((Fin d → ℝ) →L[ℝ] ℝ)) : Prop :=
  AEStronglyMeasurable v (volume.restrict Ω) ∧
  AEStronglyMeasurable Dv (volume.restrict Ω) ∧
  ∃ φ : ℕ → ((Fin d → ℝ) → ℝ),
    (∀ k, ContDiff ℝ (⊤ : ℕ∞) (φ k) ∧ HasCompactSupport (φ k) ∧ tsupport (φ k) ⊆ Ω) ∧
    Tendsto (fun k => eLpNorm (fun x => φ k x - v x) 2 (volume.restrict Ω))
      atTop (𝓝 0) ∧
    Tendsto (fun k => eLpNorm (fun x => fderiv ℝ (φ k) x - Dv x) 2 (volume.restrict Ω))
      atTop (𝓝 0)

/-- Convergence `(u_n, Du_n) → (u₀, Du₀)` in `H^1_0(Ω)`. -/
def TendstoH1Zero {d : ℕ} (Ω : Set (Fin d → ℝ))
    (u : ℕ → (Fin d → ℝ) → ℝ) (Du : ℕ → (Fin d → ℝ) → ((Fin d → ℝ) →L[ℝ] ℝ))
    (u₀ : (Fin d → ℝ) → ℝ) (Du₀ : (Fin d → ℝ) → ((Fin d → ℝ) →L[ℝ] ℝ)) : Prop :=
  (∀ n, InH1Zero Ω (u n) (Du n)) ∧
  InH1Zero Ω u₀ Du₀ ∧
  Tendsto (fun n => eLpNorm (fun x => u n x - u₀ x) 2 (volume.restrict Ω)) atTop (𝓝 0) ∧
  Tendsto (fun n => eLpNorm (fun x => Du n x - Du₀ x) 2 (volume.restrict Ω)) atTop (𝓝 0)

/-- The indicator function `χ_{v = 0}` of the zero set of `v`. -/
noncomputable def zeroIndicator {d : ℕ} (v : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  if v x = 0 then 1 else 0

theorem main :
    ∀ (d : ℕ), 1 ≤ d → ∀ (Ω : Set (Fin d → ℝ)), IsSmoothBoundedDomain Ω →
      ∀ (u : ℕ → (Fin d → ℝ) → ℝ) (Du : ℕ → (Fin d → ℝ) → ((Fin d → ℝ) →L[ℝ] ℝ))
        (u₀ : (Fin d → ℝ) → ℝ) (Du₀ : (Fin d → ℝ) → ((Fin d → ℝ) →L[ℝ] ℝ)),
        TendstoH1Zero Ω u Du u₀ Du₀ →
        ∃ (p : ℝ), 1 ≤ p ∧
          ∃ (g : (Fin d → ℝ) → ℝ) (φ : ℕ → ℕ),
            StrictMono φ ∧
            AEStronglyMeasurable g (volume.restrict Ω) ∧
            Tendsto
              (fun k => eLpNorm
                (fun x => zeroIndicator (u (φ k)) x - g x)
                (ENNReal.ofReal p) (volume.restrict Ω))
              atTop (𝓝 0) := by
  sorry

end OMA.S_mo_354257
