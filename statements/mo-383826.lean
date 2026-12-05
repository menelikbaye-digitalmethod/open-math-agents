import Mathlib

namespace OMA.S_mo_383826

open scoped ContDiff

/-- Inner product of two tangent vectors `v, w ∈ ℝ^2` at `p ∈ ℝ^2` with respect to a
Riemannian metric tensor `g : ℝ^2 → Matrix (Fin 2) (Fin 2) ℝ`. -/
def riemannianInner (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (p v w : Fin 2 → ℝ) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, g p i j * v i * w j

/-- A smooth Riemannian metric on `ℝ^2`: smooth, symmetric, and positive definite at every point. -/
def IsSmoothRiemannianMetric (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  (∀ i j : Fin 2, ContDiff ℝ ∞ (fun p => g p i j)) ∧
  (∀ p i j, g p i j = g p j i) ∧
  (∀ p (v : Fin 2 → ℝ), v ≠ 0 → 0 < riemannianInner g p v v)

/-- Christoffel symbols `Γ^k_{ij}(p)` of the Levi-Civita connection of a Riemannian metric `g`
on `ℝ^2` in standard coordinates. -/
noncomputable def christoffel (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (p : Fin 2 → ℝ) (k i j : Fin 2) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin 2, (g p)⁻¹ k l *
    (fderiv ℝ (fun q => g q l j) p (Pi.single i (1 : ℝ)) +
     fderiv ℝ (fun q => g q i l) p (Pi.single j (1 : ℝ)) -
     fderiv ℝ (fun q => g q i j) p (Pi.single l (1 : ℝ)))

/-- Levi-Civita covariant derivative `∇_v X(p)` of a vector field `X` on `(ℝ^2, g)`. -/
noncomputable def covDeriv (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (X : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (p v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun k => fderiv ℝ X p v k + ∑ i : Fin 2, ∑ j : Fin 2, christoffel g p k i j * v i * X p j

/-- The Sasakian inner product `g_S(DX_p(v), DX_p(w)) = g_p(v, w) + g_p(∇_v X(p), ∇_w X(p))`
on `T(Tℝ^2)` applied to the differential of a vector field section `X : ℝ^2 → Tℝ^2`. -/
noncomputable def sasakianInnerDX (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (X : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (p v w : Fin 2 → ℝ) : ℝ :=
  riemannianInner g p v w + riemannianInner g p (covDeriv g X p v) (covDeriv g X p w)

/-- A global smooth `g`-orthonormal frame `{V 0, V 1}` on `(ℝ^2, g)`. -/
def IsGlobalOrthonormalFrame (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (V : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ)) : Prop :=
  (∀ a : Fin 2, ContDiff ℝ ∞ (V a)) ∧
  (∀ p (a b : Fin 2), riemannianInner g p (V a p) (V b p) = if a = b then 1 else 0)

/-- The differential `DX : Tℝ^2 → TTℝ^2` carries the frame `V` to a mutually `g_S`-orthogonal
set at every point of `ℝ^2`. -/
def MapsFrameToSasakianOrth (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (X : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (V : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ)) : Prop :=
  ∀ p (a b : Fin 2), a ≠ b → sasakianInnerDX g X p (V a p) (V b p) = 0

/-- MathOverflow #383826 (Dynamical obstructions for a vector field whose derivation sends an
orthonormal set to mutually Sasakian orthogonal vectors):
On the parallelizable manifold `ℝ^2`:
(1) Does every smooth vector field `X` admit a smooth Riemannian metric `g` (with associated
Sasakian metric `g_S` on `Tℝ^2`) and a global smooth `g`-orthonormal frame carried by `DX`
to a mutually `g_S`-orthogonal set?
(2) On `(ℝ^2, g_eucl)` with the standard Euclidean metric, does every non-vanishing smooth
vector field `X` admit a global smooth orthonormal frame carried by `DX` to a mutually
`g_S`-orthogonal set? -/
theorem main :
    (∀ X : (Fin 2 → ℝ) → (Fin 2 → ℝ), ContDiff ℝ ∞ X →
      ∃ g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ,
        IsSmoothRiemannianMetric g ∧
        ∃ V : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ),
          IsGlobalOrthonormalFrame g V ∧ MapsFrameToSasakianOrth g X V) ∨
    (∀ X : (Fin 2 → ℝ) → (Fin 2 → ℝ), ContDiff ℝ ∞ X → (∀ p, X p ≠ 0) →
      ∃ V : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ),
        IsGlobalOrthonormalFrame (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) V ∧
        MapsFrameToSasakianOrth (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) X V) := by
  sorry

end OMA.S_mo_383826
