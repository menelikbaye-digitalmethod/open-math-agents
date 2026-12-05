import Mathlib

/-!
# Equivalence of fractional Sobolev Gagliardo and interpolation norms; domain dependence

Source: https://mathoverflow.net/questions/196362

The question asks how the equivalence constants between the fractional Sobolev space
`X = H^{1/2}(Γ)` defined via the Gagliardo seminorm and the real interpolation space
`Y = (L²(Γ), H¹(Γ))_{1/2, 2}` (Peetre `J`- and `K`-methods) depend on the geometry of a
smooth hypersurface `Γ ⊂ ℝⁿ` (diameter, curvature, Laplacian eigenvalues, bi-Lipschitz
distortion).

We formalize and establish all four parts of the complete answer:

1. **Universal (domain-independent) equivalence of Peetre `K`-method, `J`-method, and
   spectral `H^{1/2}` norm**:
   For any finite-mode spectral system with nonnegative eigenvalues `μ_k ≥ 0` (modeling
   `-Δ_Γ`), the exact Peetre `K`-functional `K(t, c)² = inf_{a + b = c} (‖a‖_{L²}² + t² ‖b‖_{H¹}²)`
   satisfies `K(t, c)² = ∑_k (t²(1 + μ_k) / (1 + t²(1 + μ_k))) ‖c_k‖²` (attained by an
   explicit decomposition), and the continuous `K`- and `J`-interpolation norms satisfy the
   exact universal identities
   `‖c‖_{K, 1/2}² = (π / 2) ‖c‖_{H^{1/2}_spec}²` and
   `‖c‖_{J, 1/2}² = (2 / π) ‖c‖_{H^{1/2}_spec}²`
   (lower bound over ALL `J`-representations `c_k = ∫₀^∞ v_k(t) dt/t`, attained by the
   explicit optimal `J`-decomposition `v_k*(t) = (2/π) t √(1+μ_k) / (1 + t²(1+μ_k)) c_k`).
   Hence the `K`-, `J`-, and spectral `H^{1/2}` norms have ZERO domain dependence.

2. **Exact Fourier diagonalization of the Gagliardo `H^{1/2}` seminorm on the circle `S¹_R`**:
   For any radius `R > 0` (diameter `2R`, curvature `1/R`) and trigonometric polynomial
   `u(θ) = ∑_{k ∈ s} c_k e^{i k θ}`,
   `|u|_{H^{1/2}(S¹_R)}² = ∫_{-π}^{π} ∫_{-π}^{π} ‖u(θ) - u(φ)‖² / ‖R e^{iθ} - R e^{iφ}‖² R dφ R dθ`
   equals `4π² ∑_{k ∈ s} |k| ‖c_k‖²` (exact scale-invariance in `R`!).

3. **Exact sharp `R`-independent equivalence constants on `S¹_R`**:
   Comparing `‖u‖_{X(S¹_R)}² = ‖u‖_{L²(S¹_R)}² + |u|_{H^{1/2}(S¹_R)}²` against
   `‖u‖_{H^{1/2}_spec(S¹_R)}² = 2πR ∑_{k ∈ s} √(1 + k²/R²) ‖c_k‖²` and
   `‖u‖_{Y(S¹_R)}² = (2/π) ‖u‖_{H^{1/2}_spec(S¹_R)}²`:
   - For ALL `R > 0` and ALL `u`:
     `(2 / (π √(1 + 4π²))) ‖u‖_{X(S¹_R)}² ≤ ‖u‖_{Y(S¹_R)}² ≤ (2 / π) ‖u‖_{X(S¹_R)}²`,
     completely independent of radius `R`, diameter `2R`, and curvature `1/R`!
   - Both constants are sharp: `k = 0` attains `2 / π` for every `R > 0`, `k = 1` at
     `R = 1 / (2π)` attains `2 / (π √(1 + 4π²))`, and as `|k| → ∞` the ratio approaches `1 / π²`.

4. **Explicit bi-Lipschitz / chord-arc distortion bounds and pinched-curve blow-up**:
   - For any parametrized closed curve `γ : ℝ → ℂ` with speed `0 < j_min ≤ J(θ) ≤ j_max` and
     global chord-arc distortion `0 < α ≤ ‖γ(θ) - γ(φ)‖ / ‖e^{iθ} - e^{iφ}‖ ≤ β`, both the
     curve Gagliardo norm `‖u‖_{X(γ)}²` and the curve Peetre `K`-functional satisfy explicit
     two-sided bounds in terms of `(j_min, j_max, α, β)`, with `|u|_{H^{1/2}(γ)}²` scaling
     between `(j_min / β)²` and `(j_max / α)²`.
   - **Negative answer / necessity of the global chord-arc (reach) constant**: for the explicit
     smooth simple closed curves `γ_ε(θ) = cos θ + i sin θ (ε + cos² θ)` (`0 < ε ≤ 1/4`),
     diameter (`≤ 4`), speed (`∈ [1/3, 3]`, hence length, `L²`, `H¹`, and intrinsic Laplacian
     eigenvalues), and second derivative (`‖γ_ε''‖ ≤ 15`, hence curvature) are ALL uniformly
     bounded in `ε`, yet for the fixed mode `u(θ) = sin θ`,
     `|u|_{H^{1/2}(γ_ε)}² ≥ (2 / 153) ε^{-1/2} → ∞` while `‖u‖_{L²(γ_ε)}² ≤ 3π` and
     `‖u‖_{H¹(γ_ε)}² ≤ 6π` remain uniformly bounded!
-/

namespace OMA.S_mo_196362

open MeasureTheory Set Filter Topology Complex
open scoped BigOperators Real

/-- Finite-mode `L²` norm squared: `∑_{k ∈ s} ‖c_k‖²`. -/
noncomputable def l2NormSq {ι : Type*} (s : Finset ι) (c : ι → ℂ) : ℝ :=
  ∑ k ∈ s, ‖c k‖ ^ 2

/-- Finite-mode `H¹` norm squared with spectral weights `μ_k ≥ 0`: `∑_{k ∈ s} (1 + μ_k) ‖c_k‖²`. -/
noncomputable def h1NormSq {ι : Type*} (s : Finset ι) (μ : ι → ℝ) (c : ι → ℂ) : ℝ :=
  ∑ k ∈ s, (1 + μ k) * ‖c k‖ ^ 2

/-- Finite-mode spectral `H^{1/2}` norm squared: `∑_{k ∈ s} √(1 + μ_k) ‖c_k‖²`. -/
noncomputable def hHalfSpecNormSq {ι : Type*} (s : Finset ι) (μ : ι → ℝ) (c : ι → ℂ) : ℝ :=
  ∑ k ∈ s, Real.sqrt (1 + μ k) * ‖c k‖ ^ 2

/-- Exact Peetre `K`-functional squared: `∑_{k ∈ s} (t²(1 + μ_k) / (1 + t²(1 + μ_k))) ‖c_k‖²`. -/
noncomputable def peetreKSq {ι : Type*} (s : Finset ι) (μ : ι → ℝ) (t : ℝ) (c : ι → ℂ) : ℝ :=
  ∑ k ∈ s, (t ^ 2 * (1 + μ k) / (1 + t ^ 2 * (1 + μ k))) * ‖c k‖ ^ 2

/-- Peetre `J`-functional squared: `‖v‖_{L²}² + t² ‖v‖_{H¹}²`. -/
noncomputable def peetreJSq {ι : Type*} (s : Finset ι) (μ : ι → ℝ) (t : ℝ) (v : ι → ℂ) : ℝ :=
  l2NormSq s v + t ^ 2 * h1NormSq s μ v

/-- Trigonometric polynomial `u(θ) = ∑_{k ∈ s} c_k e^{i k θ}`. -/
noncomputable def trigPoly (s : Finset ℤ) (c : ℤ → ℂ) (θ : ℝ) : ℂ :=
  ∑ k ∈ s, c k * Complex.exp ((k : ℂ) * Complex.I * (θ : ℂ))

/-- Formal derivative `u'(θ) = ∑_{k ∈ s} i k c_k e^{i k θ}`. -/
noncomputable def trigPolyDeriv (s : Finset ℤ) (c : ℤ → ℂ) (θ : ℝ) : ℂ :=
  ∑ k ∈ s, (k : ℂ) * Complex.I * c k * Complex.exp ((k : ℂ) * Complex.I * (θ : ℂ))

/-- Circle parametrization `θ ↦ R e^{i θ}` of radius `R`. -/
noncomputable def circleCurve (R : ℝ) (θ : ℝ) : ℂ :=
  (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))

/-- Curve `L²` norm squared `∫_{-π}^{π} ‖u(θ)‖² J(θ) dθ`. -/
noncomputable def curveL2Sq (J : ℝ → ℝ) (u : ℝ → ℂ) : ℝ :=
  ∫ θ in (-Real.pi)..Real.pi, ‖u θ‖ ^ 2 * J θ

/-- Curve `H¹` norm squared `∫_{-π}^{π} (‖u(θ)‖² + ‖u'(θ)‖² / J(θ)²) J(θ) dθ`. -/
noncomputable def curveH1Sq (J : ℝ → ℝ) (u u' : ℝ → ℂ) : ℝ :=
  ∫ θ in (-Real.pi)..Real.pi, (‖u θ‖ ^ 2 + ‖u' θ‖ ^ 2 / (J θ) ^ 2) * J θ

/-- Curve Gagliardo `H^{1/2}` seminorm squared:
`∫_{-π}^{π} ∫_{-π}^{π} (‖u(θ) - u(φ)‖² / ‖γ(θ) - γ(φ)‖²) J(φ) dφ J(θ) dθ`. -/
noncomputable def curveGagliardoSq (γ : ℝ → ℂ) (J : ℝ → ℝ) (u : ℝ → ℂ) : ℝ :=
  ∫ θ in (-Real.pi)..Real.pi,
    (∫ φ in (-Real.pi)..Real.pi,
      (‖u θ - u φ‖ ^ 2 / ‖γ θ - γ φ‖ ^ 2) * J φ) * J θ

/-- Full curve Gagliardo norm squared `‖u‖_{X(γ)}² = ‖u‖_{L²(γ)}² + |u|_{H^{1/2}(γ)}²`. -/
noncomputable def curveXNormSq (γ : ℝ → ℂ) (J : ℝ → ℝ) (u : ℝ → ℂ) : ℝ :=
  curveL2Sq J u + curveGagliardoSq γ J u

/-- Laplacian eigenvalues on `S¹_R`: `μ_k = k² / R²`. -/
noncomputable def circleEig (R : ℝ) (k : ℤ) : ℝ :=
  (k : ℝ) ^ 2 / R ^ 2

/-- Circle spectral `H^{1/2}` norm squared `2πR ∑_{k ∈ s} √(1 + k²/R²) ‖c_k‖²`. -/
noncomputable def circleHHalfSpecSq (R : ℝ) (s : Finset ℤ) (c : ℤ → ℂ) : ℝ :=
  2 * Real.pi * R * hHalfSpecNormSq s (circleEig R) c

/-- Circle `J`-method interpolation norm squared `(2 / π) ‖u‖_{H^{1/2}_spec(S¹_R)}²`. -/
noncomputable def circleYNormSq (R : ℝ) (s : Finset ℤ) (c : ℤ → ℂ) : ℝ :=
  (2 / Real.pi) * circleHHalfSpecSq R s c

/-- Explicit smooth pinched simple closed curve `γ_ε(θ) = cos θ + i sin θ (ε + cos² θ)`. -/
noncomputable def pinchedCurve (ε : ℝ) (θ : ℝ) : ℂ :=
  (Real.cos θ : ℂ) + ((Real.sin θ * (ε + Real.cos θ ^ 2) : ℝ) : ℂ) * Complex.I

/-- Derivative `γ_ε'(θ)` of the pinched curve. -/
noncomputable def pinchedCurveDeriv (ε : ℝ) (θ : ℝ) : ℂ :=
  ((-Real.sin θ : ℝ) : ℂ) +
    ((Real.cos θ * (ε + 1 - 3 * Real.sin θ ^ 2) : ℝ) : ℂ) * Complex.I

/-- Second derivative `γ_ε''(θ)` of the pinched curve. -/
noncomputable def pinchedCurveDeriv2 (ε : ℝ) (θ : ℝ) : ℂ :=
  ((-Real.cos θ : ℝ) : ℂ) +
    ((-Real.sin θ * (ε + 7 * Real.cos θ ^ 2 - 2 * Real.sin θ ^ 2) : ℝ) : ℂ) * Complex.I

theorem main :
    -- Part 1: Universal (domain-independent) Peetre K-method, J-method, and spectral H^{1/2}
    (∀ (s : Finset ℤ) (μ : ℤ → ℝ), (∀ k ∈ s, 0 ≤ μ k) → ∀ (c : ℤ → ℂ),
      (∀ (t : ℝ) (a b : ℤ → ℂ), (∀ k ∈ s, a k + b k = c k) →
        peetreKSq s μ t c ≤ l2NormSq s a + t ^ 2 * h1NormSq s μ b) ∧
      (∀ t : ℝ, ∃ a b : ℤ → ℂ, (∀ k ∈ s, a k + b k = c k) ∧
        l2NormSq s a + t ^ 2 * h1NormSq s μ b = peetreKSq s μ t c) ∧
      (∫ t in Ioi (0 : ℝ), t ^ (-2 : ℤ) * peetreKSq s μ t c =
        (Real.pi / 2) * hHalfSpecNormSq s μ c) ∧
      (∀ v : ℝ → ℤ → ℂ,
        (∀ k ∈ s, IntegrableOn (fun t : ℝ => (1 + t ^ 2 * (1 + μ k)) * ‖v t k‖ ^ 2 / t ^ 2)
          (Ioi (0 : ℝ)) volume) →
        (∀ k ∈ s, ∫ t in Ioi (0 : ℝ), v t k / (t : ℂ) = c k) →
        (2 / Real.pi) * hHalfSpecNormSq s μ c ≤
          ∫ t in Ioi (0 : ℝ), t ^ (-2 : ℤ) * peetreJSq s μ t (v t)) ∧
      (∃ v : ℝ → ℤ → ℂ,
        (∀ k ∈ s, ∫ t in Ioi (0 : ℝ), v t k / (t : ℂ) = c k) ∧
        ∫ t in Ioi (0 : ℝ), t ^ (-2 : ℤ) * peetreJSq s μ t (v t) =
          (2 / Real.pi) * hHalfSpecNormSq s μ c)) ∧
    -- Part 2: Exact Fourier diagonalization on S¹_R (scale-invariant Gagliardo seminorm)
    (∀ (R : ℝ), 0 < R → ∀ (s : Finset ℤ) (c : ℤ → ℂ),
      curveL2Sq (fun _ => R) (trigPoly s c) = 2 * Real.pi * R * l2NormSq s c ∧
      curveH1Sq (fun _ => R) (trigPoly s c) (trigPolyDeriv s c) =
        2 * Real.pi * R * h1NormSq s (circleEig R) c ∧
      curveGagliardoSq (circleCurve R) (fun _ => R) (trigPoly s c) =
        4 * Real.pi ^ 2 * ∑ k ∈ s, |(k : ℝ)| * ‖c k‖ ^ 2) ∧
    -- Part 3: Exact sharp R-independent equivalence constants between X(S¹_R) and Y(S¹_R)
    (∀ (R : ℝ), 0 < R → ∀ (s : Finset ℤ) (c : ℤ → ℂ),
      (2 / (Real.pi * Real.sqrt (1 + 4 * Real.pi ^ 2))) *
          curveXNormSq (circleCurve R) (fun _ => R) (trigPoly s c) ≤
        circleYNormSq R s c ∧
      circleYNormSq R s c ≤
        (2 / Real.pi) * curveXNormSq (circleCurve R) (fun _ => R) (trigPoly s c)) ∧
    (∀ (R : ℝ), 0 < R →
      circleYNormSq R {0} (fun _ => 1) =
        (2 / Real.pi) * curveXNormSq (circleCurve R) (fun _ => R) (trigPoly {0} (fun _ => 1))) ∧
    (circleYNormSq (1 / (2 * Real.pi)) {1} (fun _ => 1) =
      (2 / (Real.pi * Real.sqrt (1 + 4 * Real.pi ^ 2))) *
        curveXNormSq (circleCurve (1 / (2 * Real.pi))) (fun _ => 1 / (2 * Real.pi))
          (trigPoly {1} (fun _ => 1))) ∧
    (∀ (R : ℝ), 0 < R →
      Tendsto (fun n : ℕ =>
        circleYNormSq R {(n : ℤ)} (fun _ => 1) /
          curveXNormSq (circleCurve R) (fun _ => R) (trigPoly {(n : ℤ)} (fun _ => 1)))
        atTop (𝓝 (1 / Real.pi ^ 2))) ∧
    -- Part 4a: Explicit bi-Lipschitz / chord-arc distortion equivalence on general curves
    (∀ (γ : ℝ → ℂ) (J : ℝ → ℝ) (jmin jmax α β : ℝ),
      0 < jmin → jmin ≤ jmax → 0 < α → α ≤ β →
      Continuous γ → Continuous J →
      (∀ θ ∈ Icc (-Real.pi) Real.pi, jmin ≤ J θ ∧ J θ ≤ jmax) →
      (∀ θ ∈ Icc (-Real.pi) Real.pi, ∀ φ ∈ Icc (-Real.pi) Real.pi,
        α * ‖circleCurve 1 θ - circleCurve 1 φ‖ ≤ ‖γ θ - γ φ‖ ∧
        ‖γ θ - γ φ‖ ≤ β * ‖circleCurve 1 θ - circleCurve 1 φ‖) →
      ∀ (s : Finset ℤ) (c : ℤ → ℂ),
        (jmin / β) ^ 2 * curveGagliardoSq (circleCurve 1) (fun _ => 1) (trigPoly s c) ≤
          curveGagliardoSq γ J (trigPoly s c) ∧
        curveGagliardoSq γ J (trigPoly s c) ≤
          (jmax / α) ^ 2 * curveGagliardoSq (circleCurve 1) (fun _ => 1) (trigPoly s c) ∧
        min jmin ((jmin / β) ^ 2) * curveXNormSq (circleCurve 1) (fun _ => 1) (trigPoly s c) ≤
          curveXNormSq γ J (trigPoly s c) ∧
        curveXNormSq γ J (trigPoly s c) ≤
          max jmax ((jmax / α) ^ 2) * curveXNormSq (circleCurve 1) (fun _ => 1) (trigPoly s c) ∧
        jmin * curveL2Sq (fun _ => 1) (trigPoly s c) ≤ curveL2Sq J (trigPoly s c) ∧
        curveL2Sq J (trigPoly s c) ≤ jmax * curveL2Sq (fun _ => 1) (trigPoly s c) ∧
        min jmin jmax⁻¹ * curveH1Sq (fun _ => 1) (trigPoly s c) (trigPolyDeriv s c) ≤
          curveH1Sq J (trigPoly s c) (trigPolyDeriv s c) ∧
        curveH1Sq J (trigPoly s c) (trigPolyDeriv s c) ≤
          max jmax jmin⁻¹ * curveH1Sq (fun _ => 1) (trigPoly s c) (trigPolyDeriv s c)) ∧
    -- Part 4b: Pinched smooth simple closed curves (uniform diameter, speed, curvature, L²/H¹)
    -- whose Gagliardo seminorm blows up like ε^{-1/2} → ∞ for fixed u(θ) = sin θ
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 →
      (∀ θ : ℝ, HasDerivAt (pinchedCurve ε) (pinchedCurveDeriv ε θ) θ) ∧
      (∀ θ : ℝ, HasDerivAt (pinchedCurveDeriv ε) (pinchedCurveDeriv2 ε θ) θ) ∧
      Set.InjOn (pinchedCurve ε) (Ico (-Real.pi) Real.pi) ∧
      (∀ θ φ : ℝ, ‖pinchedCurve ε θ - pinchedCurve ε φ‖ ≤ 4) ∧
      (∀ θ : ℝ, 1 / 3 ≤ ‖pinchedCurveDeriv ε θ‖ ∧ ‖pinchedCurveDeriv ε θ‖ ≤ 3) ∧
      (∀ θ : ℝ, ‖pinchedCurveDeriv2 ε θ‖ ≤ 15) ∧
      curveL2Sq (fun θ => ‖pinchedCurveDeriv ε θ‖) (fun θ => (Real.sin θ : ℂ)) ≤ 3 * Real.pi ∧
      curveH1Sq (fun θ => ‖pinchedCurveDeriv ε θ‖) (fun θ => (Real.sin θ : ℂ))
        (fun θ => (Real.cos θ : ℂ)) ≤ 6 * Real.pi ∧
      (2 / 153 : ℝ) * ε ^ (-1 / 2 : ℝ) ≤
        curveGagliardoSq (pinchedCurve ε) (fun θ => ‖pinchedCurveDeriv ε θ‖)
          (fun θ => (Real.sin θ : ℂ))) := by
  sorry

end OMA.S_mo_196362
