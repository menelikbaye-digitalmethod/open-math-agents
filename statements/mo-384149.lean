import Mathlib

/-!
# Is $U(n)$ a Kahler manifold?

Source: https://mathoverflow.net/questions/384149 (Mo Behzad Kang, 16 February 2021)
Credit: @sobrien032

Question (MathOverflow 384149, Mo Behzad Kang, 2021):
"I am wondering if it is known whether the unitary group $U(n)$ is a Kahler manifold, and, if so,
what is a reference for this."

`main` states the affirmative answer to the standard differential-topological reading highlighted in
the MathOverflow discussion (Michael Albanese): that for some positive integer `n ≥ 1`, there
exists a Kähler manifold smoothly diffeomorphic to the unitary group `U(n)`.

Definitions and conventions:
* `U(n)` is `Matrix.unitaryGroup (Fin n) ℂ` viewed as an embedded smooth submanifold of the real
  vector space `Matrix (Fin n) (Fin n) ℂ` (equipped with the standard operator norm from
  `Matrix.Norms.L2Operator`, which induces the standard product topology and smooth structure).
* A smooth manifold `M` (modeled on `Fin m → ℂ`) is smoothly diffeomorphic to `U(n)` with its
  standard Lie-group smooth structure if and only if there is a `C^∞` smooth embedding
  `f : M → Matrix (Fin n) (Fin n) ℂ` (`Manifold.IsSmoothEmbedding ... ∞ f`) whose range equals
  `Matrix.unitaryGroup (Fin n) ℂ`.
* A `KahlerStructure m M` on a `C^∞` complex manifold `M` of complex dimension `m` (with
  `IsManifold 𝓘(ℂ, Fin m → ℂ) ∞ M` and its underlying real smooth manifold structure
  `IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ M`) consists of:
  1. a `C^∞` Riemannian metric `metric` (`Bundle.ContMDiffRiemannianMetric`) on the real tangent
     bundle of `M`;
  2. Hermitian compatibility (`hermitian`): multiplication by `Complex.I` in holomorphic tangent
     coordinates (`coordToTangent`) is an isometry of `metric.inner x` at every point `x : M`;
  3. closedness (`closed`): the fundamental (Kähler) 2-form `ω_x(v, w) = g_x(i • v, w)` has
     vanishing exterior derivative (`extDerivWithin ... = 0`) in every holomorphic coordinate chart
     `chartAt (Fin m → ℂ) p` at `chartAt (Fin m → ℂ) p p` (which, by invariance of `extDerivWithin`
     under pullback by smooth chart transitions, is equivalent to `dω = 0` everywhere on every
     chart).
* Quantifier and range on `n`: We require `1 ≤ n`, since `U(0)` is a 0-dimensional point (trivially
  Kähler) and Lie-theoretic usage of `U(n)` assumes positive `n` (as reflected in the MathOverflow
  comments noting `π₁(U(n)) ≅ ℤ` and `H²(U(n)) = 0`). Because `dim_ℝ U(n) = n²` is odd for odd `n`,
  the universal reading `∀ n ≥ 1` fails trivially by parity of dimension; stating `∃ n ≥ 1` matches
  Michael Albanese's formulation ("whether there is a Kähler manifold diffeomorphic to `U(n)` for
  any `n`") and ensures that a disproof must rule out *every* `n ≥ 1`, including all even `n ≥ 2`.
* What was dropped: The request for a literature reference ("and, if so, what is a reference for
  this") cannot be formalized as a mathematical proposition and is omitted.
-/

namespace OMA.S_mo_384149

open scoped Manifold ContDiff Matrix.Norms.L2Operator

/-- The canonical identification of `Fin m → ℂ` with `TangentSpace 𝓘(ℝ, Fin m → ℂ) x`,
corresponding to coordinate tangent vectors in the preferred holomorphic chart `chartAt (Fin m → ℂ) x`. -/
noncomputable def coordToTangent {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin m → ℂ) M]
    (x : M) : (Fin m → ℂ) ≃L[ℝ] TangentSpace 𝓘(ℝ, Fin m → ℂ) x :=
  ContinuousLinearEquiv.refl ℝ (Fin m → ℂ)

/-- The bilinear form `g.inner x` transferred to the normed space `Fin m → ℂ` via `coordToTangent`. -/
noncomputable def metricInCoord {m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin m → ℂ) M] [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ M]
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin m → ℂ) ∞ (Fin m → ℂ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, Fin m → ℂ) x))
    (x : M) : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦
        (g.inner x (coordToTangent x v)).comp (coordToTangent x).toContinuousLinearMap
      map_add' := fun u v ↦ by ext w; simp [map_add]
      map_smul' := fun c v ↦ by ext w; simp [map_smul] }

/-- The pointwise fundamental (Kähler) 2-form `ω_x(v, w) = g_x(i • v, w)` on `Fin m → ℂ`
(identified with `TangentSpace 𝓘(ℝ, Fin m → ℂ) x`) associated to a Hermitian Riemannian metric `g`. -/
noncomputable def kahlerFormAt {m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin m → ℂ) M] [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ M]
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin m → ℂ) ∞ (Fin m → ℂ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, Fin m → ℂ) x))
    (hherm : ∀ (x : M) (v w : Fin m → ℂ),
      metricInCoord g x (Complex.I • v) (Complex.I • w) = metricInCoord g x v w)
    (x : M) : (Fin m → ℂ) [⋀^Fin 2]→L[ℝ] ℝ :=
  AlternatingMap.mkContinuous
    { toFun := fun v ↦ metricInCoord g x (Complex.I • v 0) (v 1)
      map_update_add' := fun v i a b ↦ by
        fin_cases i
        · simp [smul_add, map_add]
        · simp [map_add]
      map_update_smul' := fun v i c a ↦ by
        fin_cases i
        · have hsmul : Complex.I • (c • a) = c • (Complex.I • a) := by
            ext k; simp [mul_comm, mul_left_comm]
          simp [hsmul, map_smul]
        · simp [map_smul]
      map_eq_zero_of_eq' := fun v i j hv hij ↦ by
        have h01 : v 0 = v 1 := by
          fin_cases i <;> fin_cases j <;> simp_all
        rw [h01]
        have h1 : metricInCoord g x (Complex.I • v 1) (v 1) =
            metricInCoord g x (Complex.I • (Complex.I • v 1)) (Complex.I • v 1) :=
          (hherm x (Complex.I • v 1) (v 1)).symm
        have h2 : Complex.I • (Complex.I • v 1) = -(v 1) := by
          ext k; simp [← mul_assoc]
        have hsymm : metricInCoord g x (v 1) (Complex.I • v 1) =
            metricInCoord g x (Complex.I • v 1) (v 1) :=
          g.symm x (coordToTangent x (v 1)) (coordToTangent x (Complex.I • v 1))
        rw [h2, map_neg, neg_apply, hsymm] at h1
        linarith }
    ‖metricInCoord g x‖
    (fun v ↦ by
      have h1 := ContinuousLinearMap.le_opNorm₂ (metricInCoord g x) (Complex.I • v 0) (v 1)
      have hI : ‖Complex.I • v 0‖ = ‖v 0‖ := by
        rw [norm_smul, Complex.norm_I, one_mul]
      rw [hI] at h1
      simpa [Fin.prod_univ_two, mul_assoc] using h1)

/-- The coordinate expression of the fundamental 2-form in a chart `e : OpenPartialHomeomorph M (Fin m → ℂ)`,
obtained by pulling back `kahlerFormAt` along `e.symm`. -/
noncomputable def kahlerFormInChart {m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin m → ℂ) M] [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ M]
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin m → ℂ) ∞ (Fin m → ℂ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, Fin m → ℂ) x))
    (hherm : ∀ (x : M) (v w : Fin m → ℂ),
      metricInCoord g x (Complex.I • v) (Complex.I • w) = metricInCoord g x v w)
    (e : OpenPartialHomeomorph M (Fin m → ℂ)) (z : Fin m → ℂ) :
    (Fin m → ℂ) [⋀^Fin 2]→L[ℝ] ℝ :=
  (kahlerFormAt g hherm (e.symm z)).compContinuousLinearMap
    (((coordToTangent (m := m) (e.symm z)).symm.toContinuousLinearMap).comp
      ((mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin m → ℂ) e.symm z).comp
        (coordToTangent (m := m) z).toContinuousLinearMap))

/-- A Kähler structure on a complex manifold `M` of complex dimension `m`: a smooth Hermitian
Riemannian metric whose fundamental 2-form is closed. -/
structure KahlerStructure (m : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (Fin m → ℂ) M] [IsManifold 𝓘(ℂ, Fin m → ℂ) ∞ M]
    [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ M] where
  metric : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin m → ℂ) ∞ (Fin m → ℂ)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, Fin m → ℂ) x)
  hermitian : ∀ (x : M) (v w : Fin m → ℂ),
    metricInCoord metric x (Complex.I • v) (Complex.I • w) = metricInCoord metric x v w
  closed : ∀ (p : M),
    extDerivWithin (kahlerFormInChart metric hermitian (chartAt (Fin m → ℂ) p))
      (chartAt (Fin m → ℂ) p).target (chartAt (Fin m → ℂ) p p) = 0

/-- For some positive integer `n`, there exists a Kähler manifold smoothly diffeomorphic to `U(n)`. -/
theorem main :
    ∃ (n : ℕ), 1 ≤ n ∧
    ∃ (m : ℕ) (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SecondCountableTopology M)
      (_ : ChartedSpace (Fin m → ℂ) M) (_ : IsManifold 𝓘(ℂ, Fin m → ℂ) ∞ M)
      (_ : IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ M),
      Nonempty (KahlerStructure m M) ∧
      ∃ f : M → Matrix (Fin n) (Fin n) ℂ,
        Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞ f ∧
        Set.range f = (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) := by
  sorry

end OMA.S_mo_384149
