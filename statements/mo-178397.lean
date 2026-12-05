import Mathlib

/-!
# Different connections on a Riemannian manifold with the same curvature tensor

Source: https://mathoverflow.net/questions/178397 (user37939, 19 August 2014).

On a Riemannian manifold `(M, g)`, is it possible to construct two different affine (or metric)
connections `∇₁` and `∇₂` for the same metric `g` that induce the exact same curvature tensor `R`?

The answer is yes, in both the metric-compatible sense and the torsion-free affine sense, as
demonstrated on flat two-dimensional Euclidean space `E = ℝ²` with its standard metric `g(u, v) =
⟪u, v⟫` by comparing the Levi-Civita connection `∇₁` against:
1. A distinct metric-compatible connection `∇₂` with identical curvature (`R₁ = R₂ = 0`), obtained
   by adding a `so(2)`-valued 1-form `X ↦ X₀ • J`.
2. A distinct torsion-free affine connection `∇₂` with identical curvature (`R₁ = R₂ = 0`),
   obtained by adding the symmetric bilinear form `(X, Y) ↦ (X₀ * Y₀) • e₀`.
-/

namespace OMA.S_mo_178397

noncomputable section

/-- Two-dimensional Euclidean space equipped with its standard inner product metric. -/
abbrev E : Type := EuclideanSpace ℝ (Fin 2)

/-- Smooth (`C^∞`) scalar functions on `E`. -/
abbrev SF : Type := {f : E → ℝ // ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f}

/-- Smooth (`C^∞`) vector fields on `E`. -/
abbrev VF : Type := {X : E → E // ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) X}

instance : Zero VF :=
  ⟨⟨0, contDiff_const⟩⟩

instance : Add VF :=
  ⟨fun X Y => ⟨X.1 + Y.1, X.2.add Y.2⟩⟩

instance : Neg VF :=
  ⟨fun X => ⟨-X.1, X.2.neg⟩⟩

instance : Sub VF :=
  ⟨fun X Y => ⟨X.1 - Y.1, X.2.sub Y.2⟩⟩

instance : SMul ℝ VF :=
  ⟨fun c X => ⟨c • X.1, contDiff_const.smul X.2⟩⟩

/-- Pointwise multiplication of a smooth vector field by a smooth scalar function. -/
def fSmul (f : SF) (X : VF) : VF :=
  ⟨fun p => f.1 p • X.1 p, f.2.smul X.2⟩

/-- Lie bracket `[X, Y]` of smooth vector fields on `E`. -/
def lieBracket (X Y : VF) : VF :=
  ⟨fun p => fderiv ℝ Y.1 p (X.1 p) - fderiv ℝ X.1 p (Y.1 p), by
    have htop : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 = ((⊤ : ℕ∞) : WithTop ℕ∞) := by simp
    have hY : ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) Y.1 := by simpa [htop] using Y.2
    have hX : ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) X.1 := by simpa [htop] using X.2
    exact ((hY.fderiv_right le_rfl).clm_apply X.2).sub
      ((hX.fderiv_right le_rfl).clm_apply Y.2)⟩

/-- Koszul affine connection on smooth vector fields of `E`. -/
structure AffineConnection where
  cov : VF → VF → VF
  add_left : ∀ X₁ X₂ Y, cov (X₁ + X₂) Y = cov X₁ Y + cov X₂ Y
  fSmul_left : ∀ (f : SF) X Y, cov (fSmul f X) Y = fSmul f (cov X Y)
  add_right : ∀ X Y₁ Y₂, cov X (Y₁ + Y₂) = cov X Y₁ + cov X Y₂
  smul_right : ∀ (c : ℝ) X Y, cov X (c • Y) = c • cov X Y
  leibniz : ∀ (f : SF) X Y p,
    (cov X (fSmul f Y)).1 p = fderiv ℝ f.1 p (X.1 p) • Y.1 p + f.1 p • (cov X Y).1 p

/-- Metric compatibility of an affine connection with the standard Euclidean inner product on `E`. -/
def IsMetricCompatible (conn : AffineConnection) : Prop :=
  ∀ (X Y Z : VF) (p : E),
    fderiv ℝ (fun q => inner ℝ (Y.1 q) (Z.1 q)) p (X.1 p) =
      inner ℝ ((conn.cov X Y).1 p) (Z.1 p) + inner ℝ (Y.1 p) ((conn.cov X Z).1 p)

/-- Torsion-freeness of an affine connection on `E`. -/
def IsTorsionFree (conn : AffineConnection) : Prop :=
  ∀ X Y : VF, conn.cov X Y - conn.cov Y X = lieBracket X Y

/-- Equality of the Riemann curvature tensors `R(X, Y) Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_{[X,Y]} Z`. -/
def SameCurvature (conn₁ conn₂ : AffineConnection) : Prop :=
  ∀ X Y Z : VF,
    conn₁.cov X (conn₁.cov Y Z) - conn₁.cov Y (conn₁.cov X Z) -
        conn₁.cov (lieBracket X Y) Z =
      conn₂.cov X (conn₂.cov Y Z) - conn₂.cov Y (conn₂.cov X Z) -
        conn₂.cov (lieBracket X Y) Z

/-- There exist distinct connections on `(E, ⟪·, ·⟫)` with identical curvature tensors, both
among metric-compatible connections and among torsion-free affine connections. -/
theorem main :
    (∃ conn₁ conn₂ : AffineConnection,
      IsMetricCompatible conn₁ ∧ IsTorsionFree conn₁ ∧
      IsMetricCompatible conn₂ ∧ conn₁ ≠ conn₂ ∧ SameCurvature conn₁ conn₂) ∧
    (∃ conn₁ conn₂ : AffineConnection,
      IsMetricCompatible conn₁ ∧ IsTorsionFree conn₁ ∧
      IsTorsionFree conn₂ ∧ conn₁ ≠ conn₂ ∧ SameCurvature conn₁ conn₂) := by
  sorry

end

end OMA.S_mo_178397
