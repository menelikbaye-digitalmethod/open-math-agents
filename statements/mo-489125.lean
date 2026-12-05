import Mathlib

/-!
# Smooth families of Morse-Smale pairs

Source: https://mathoverflow.net/questions/489125
Credit: @dzako

If `(f_t)_{t ∈ [0, 1]}` is a smooth family of Morse functions on a closed manifold `M`,
does there necessarily exist a smooth family of Riemannian metrics `(g_t)_{t ∈ [0, 1]}`
so that `(f_t, g_t)` is a Morse-Smale pair for each `t ∈ [0, 1]`?
-/

namespace OMA.S_mo_489125

open scoped Manifold

/-- A critical point of a real-valued function on a smooth `n`-manifold `M` is a point where
its differential vanishes. -/
def IsCritPoint (n : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (f : M → ℝ) (p : M) : Prop :=
  mfderiv (𝓡 n) (𝓘(ℝ, ℝ)) f p = 0

/-- A smooth function `f : M → ℝ` on a smooth `n`-manifold `M` is a Morse function if at every
critical point `p`, the coordinate Hessian of `f` in `chartAt` is non-degenerate. -/
def IsMorse (n : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (f : M → ℝ) : Prop :=
  ContMDiff (𝓡 n) (𝓘(ℝ, ℝ)) (⊤ : ℕ∞) f ∧
  ∀ p : M, IsCritPoint n f p →
    ∀ v : EuclideanSpace ℝ (Fin n),
      (∀ w : EuclideanSpace ℝ (Fin n),
        fderiv ℝ (fun x => fderiv ℝ (f ∘ (chartAt (EuclideanSpace ℝ (Fin n)) p).symm) x v)
          (chartAt (EuclideanSpace ℝ (Fin n)) p p) w = 0) →
      v = 0

/-- A Riemannian metric `g` on a smooth `n`-manifold `M` is a smooth assignment of symmetric
positive-definite bilinear forms on each tangent space `TangentSpace (𝓡 n) p`. -/
def IsRiemannianMetric (n : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) (⊤ : ℕ∞) M]
    (g : (p : M) → TangentSpace (𝓡 n) p →L[ℝ] TangentSpace (𝓡 n) p →L[ℝ] ℝ) : Prop :=
  (∀ p v w, g p v w = g p w v) ∧
  (∀ p v, v ≠ 0 → 0 < g p v v) ∧
  ∀ p : M, ∀ v w : EuclideanSpace ℝ (Fin n),
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : EuclideanSpace ℝ (Fin n) =>
        let z := (chartAt (EuclideanSpace ℝ (Fin n)) p).symm x
        let J := tangentCoordChange (𝓡 n) p z z
        g z (J v) (J w))
      (chartAt (EuclideanSpace ℝ (Fin n)) p).target

/-- A smooth family of Riemannian metrics `(g_t)_{t ∈ [0, 1]}` on a smooth `n`-manifold `M`. -/
def IsSmoothRiemannianMetricFamily (n : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) (⊤ : ℕ∞) M]
    (g : ℝ → (p : M) → TangentSpace (𝓡 n) p →L[ℝ] TangentSpace (𝓡 n) p →L[ℝ] ℝ) : Prop :=
  (∀ t ∈ Set.Icc (0 : ℝ) 1, IsRiemannianMetric n (g t)) ∧
  ∀ p : M, ∀ v w : EuclideanSpace ℝ (Fin n),
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
        let z := (chartAt (EuclideanSpace ℝ (Fin n)) p).symm q.2
        let J := tangentCoordChange (𝓡 n) p z z
        g q.1 z (J v) (J w))
      (Set.Icc (0 : ℝ) 1 ×ˢ (chartAt (EuclideanSpace ℝ (Fin n)) p).target)

/-- `V` is the Riemannian gradient vector of `f` at `p` with respect to `g` if
`g p V v = df_p(v)` for every tangent vector `v`. -/
def IsGradVector (n : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (g : (p : M) → TangentSpace (𝓡 n) p →L[ℝ] TangentSpace (𝓡 n) p →L[ℝ] ℝ)
    (f : M → ℝ) (p : M) (V : TangentSpace (𝓡 n) p) : Prop :=
  ∀ v : TangentSpace (𝓡 n) p,
    g p V v = mfderiv (𝓡 n) (𝓘(ℝ, ℝ)) f p v

/-- `Φ : ℝ → M → M` is the global negative gradient flow of `(f, g)`. -/
def IsNegGradFlow (n : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (g : (p : M) → TangentSpace (𝓡 n) p →L[ℝ] TangentSpace (𝓡 n) p →L[ℝ] ℝ)
    (f : M → ℝ) (Φ : ℝ → M → M) : Prop :=
  ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓡 n) (⊤ : ℕ∞) (fun q : ℝ × M => Φ q.1 q.2) ∧
  (∀ x : M, Φ 0 x = x) ∧
  (∀ s t : ℝ, ∀ x : M, Φ (s + t) x = Φ s (Φ t x)) ∧
  ∀ s : ℝ, ∀ x : M,
    IsGradVector n g f (Φ s x)
      (-(mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) (fun τ => Φ τ x) s 1))

/-- The unstable manifold `W^u(p)` of a critical point `p` for a flow `Φ`. -/
def unstableManifold {M : Type} [TopologicalSpace M] (Φ : ℝ → M → M) (p : M) : Set M :=
  {x : M | Filter.Tendsto (fun s => Φ s x) Filter.atBot (nhds p)}

/-- The stable manifold `W^s(q)` of a critical point `q` for a flow `Φ`. -/
def stableManifold {M : Type} [TopologicalSpace M] (Φ : ℝ → M → M) (q : M) : Set M :=
  {x : M | Filter.Tendsto (fun s => Φ s x) Filter.atTop (nhds q)}

/-- Tangent subspace of a subset `S ⊆ M` at `x`: the linear span of velocity vectors at `0` of
smooth curves staying in `S` on a neighborhood of `0` and passing through `x` at `0`. -/
noncomputable def tangentSubmodule (n : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (S : Set M) (x : M) : Submodule ℝ (TangentSpace (𝓡 n) x) :=
  Submodule.span ℝ
    {v : TangentSpace (𝓡 n) x |
      ∃ γ : ℝ → M,
        ContMDiff (𝓘(ℝ, ℝ)) (𝓡 n) (⊤ : ℕ∞) γ ∧
        (∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Set.Ioo (-ε) ε, γ s ∈ S) ∧
        γ 0 = x ∧
        mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ 0 1 = v}

/-- `(f, g)` is a Morse-Smale pair on `M` if `f` is Morse, `g` is a Riemannian metric, and for the
negative gradient flow `Φ`, every unstable manifold `W^u(p)` and stable manifold `W^s(q)`
intersect transversely. -/
def IsMorseSmale (n : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) (⊤ : ℕ∞) M]
    (f : M → ℝ)
    (g : (p : M) → TangentSpace (𝓡 n) p →L[ℝ] TangentSpace (𝓡 n) p →L[ℝ] ℝ) : Prop :=
  IsMorse n f ∧ IsRiemannianMetric n g ∧
  ∃ Φ : ℝ → M → M, IsNegGradFlow n g f Φ ∧
    ∀ p q : M, IsCritPoint n f p → IsCritPoint n f q →
      ∀ x ∈ unstableManifold Φ p ∩ stableManifold Φ q,
        tangentSubmodule n (unstableManifold Φ p) x ⊔
          tangentSubmodule n (stableManifold Φ q) x = ⊤

theorem main :
    ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [CompactSpace M] [T2Space M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) (⊤ : ℕ∞) M]
      (f : ℝ → M → ℝ),
      ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓘(ℝ, ℝ)) (⊤ : ℕ∞)
        (fun q : ℝ × M => f q.1 q.2) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, IsMorse n (f t)) →
      ∃ g : ℝ → (p : M) → TangentSpace (𝓡 n) p →L[ℝ] TangentSpace (𝓡 n) p →L[ℝ] ℝ,
        IsSmoothRiemannianMetricFamily n g ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, IsMorseSmale n (f t) (g t) := by
  sorry

end OMA.S_mo_489125
