import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Basic

/-!
# Flow on invariant Lagrangian tori

Source: https://mathoverflow.net/questions/219827
Credit: @dzako

Let $g$ be a smooth Riemannian metric on the two-torus $\mathbb{T}^2 = (\mathbb{R}/2\pi\mathbb{Z})^2$,
with geodesic Hamiltonian $H(q, p) = \frac{1}{2} \sum_{i,j} g^{ij}(q) p_i p_j$ on
$T^*\mathbb{T}^2$ and unit cotangent bundle $S^*_g\mathbb{T}^2 = \{2H = 1\}$.

The question asks whether, if an invariant Lagrangian torus $L \subset S^*_g\mathbb{T}^2$ carries a
periodic orbit of the geodesic flow of period $T > 0$, every orbit on $L$ must be periodic of
period $T$ — even under the stronger assumption that $L$ is a smooth graph
$L = \{(q, \alpha(q)) : q \in \mathbb{T}^2\}$ (where $\alpha$ is a smooth closed 1-form on
$\mathbb{T}^2$ with $g^{-1}(\alpha, \alpha) \equiv 1$).
-/

namespace OMA.S_mo_219827

open scoped BigOperators

/-- A function on $\mathbb{R}^2$ is $2\pi\mathbb{Z}^2$-periodic, i.e., descends to
$\mathbb{T}^2 = (\mathbb{R}/2\pi\mathbb{Z})^2$. -/
def IsPeriodic2Pi {α : Type*} (F : (Fin 2 → ℝ) → α) : Prop :=
  ∀ (q : Fin 2 → ℝ) (k : Fin 2 → ℤ),
    F (fun i => q i + (k i : ℝ) * (2 * Real.pi)) = F q

/-- Partial derivative along the `i`-th coordinate direction on $\mathbb{R}^2$. -/
noncomputable def partialDeriv (i : Fin 2) (f : (Fin 2 → ℝ) → ℝ)
    (q : Fin 2 → ℝ) : ℝ :=
  fderiv ℝ f q (Pi.single i (1 : ℝ))

/-- A smooth Riemannian metric `g` on $\mathbb{T}^2 = (\mathbb{R}/2\pi\mathbb{Z})^2$ together with
its smooth inverse metric `gInv`. -/
def IsRiemannianMetricT2
    (g gInv : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  IsPeriodic2Pi g ∧
  IsPeriodic2Pi gInv ∧
  (∀ i j : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (fun q => g q i j)) ∧
  (∀ i j : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (fun q => gInv q i j)) ∧
  (∀ q : Fin 2 → ℝ, ∀ i j : Fin 2, g q i j = g q j i ∧ gInv q i j = gInv q j i) ∧
  (∀ q : Fin 2 → ℝ, g q * gInv q = 1) ∧
  (∀ q : Fin 2 → ℝ, ∀ v : Fin 2 → ℝ, v ≠ 0 →
    0 < ∑ i : Fin 2, ∑ j : Fin 2, g q i j * v i * v j)

/-- A smooth graph Lagrangian torus $L = \{(q, \alpha(q))\} \subset S^*_g \mathbb{T}^2$, given by a
smooth $2\pi\mathbb{Z}^2$-periodic closed 1-form $\alpha$ of unit dual $g$-norm. -/
def IsGraphLagrangianTorusInUnitCotangent
    (gInv : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (α : (Fin 2 → ℝ) → (Fin 2 → ℝ)) : Prop :=
  IsPeriodic2Pi α ∧
  (∀ i : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (fun q => α q i)) ∧
  (∀ q : Fin 2 → ℝ,
    partialDeriv 0 (fun x => α x 1) q = partialDeriv 1 (fun x => α x 0) q) ∧
  (∀ q : Fin 2 → ℝ,
    ∑ i : Fin 2, ∑ j : Fin 2, gInv q i j * α q i * α q j = 1)

/-- A global orbit `(q, p)` of the geodesic Hamiltonian flow $H(q, p) = \frac{1}{2} g^{ij}(q) p_i p_j$
lying on the graph torus $L = \operatorname{graph}(\alpha)$. -/
def IsGeodesicFlowOrbitOnGraph
    (gInv : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (α : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (q p : ℝ → Fin 2 → ℝ) : Prop :=
  (∀ t : ℝ, p t = α (q t)) ∧
  (∀ t : ℝ, ∀ i : Fin 2,
    HasDerivAt (fun s => q s i) (∑ j : Fin 2, gInv (q t) i j * p t j) t) ∧
  (∀ t : ℝ, ∀ i : Fin 2,
    HasDerivAt (fun s => p s i)
      (-(1 / 2 : ℝ) * ∑ j : Fin 2, ∑ k : Fin 2,
        partialDeriv i (fun x => gInv x j k) (q t) * p t j * p t k) t)

/-- A lifted curve `q : ℝ → ℝ²` projects to a periodic curve of period `T` on
$\mathbb{T}^2 = (\mathbb{R}/2\pi\mathbb{Z})^2$. -/
def IsPeriodicOnT2 (q : ℝ → Fin 2 → ℝ) (T : ℝ) : Prop :=
  ∃ k : Fin 2 → ℤ, ∀ (t : ℝ) (i : Fin 2),
    q (t + T) i = q t i + (k i : ℝ) * (2 * Real.pi)

/-- If an invariant smooth graph Lagrangian torus $L \subset S^*_g \mathbb{T}^2$ carries a periodic
orbit of period $T > 0$ for the geodesic flow of a Riemannian metric $g$ on $\mathbb{T}^2$, must
every orbit on $L$ be periodic of period $T$? -/
theorem main :
    ∀ (g gInv : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
      (α : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (T : ℝ),
      IsRiemannianMetricT2 g gInv →
      IsGraphLagrangianTorusInUnitCotangent gInv α →
      0 < T →
      (∃ q₀ p₀ : ℝ → Fin 2 → ℝ,
        IsGeodesicFlowOrbitOnGraph gInv α q₀ p₀ ∧ IsPeriodicOnT2 q₀ T) →
      ∀ q p : ℝ → Fin 2 → ℝ,
        IsGeodesicFlowOrbitOnGraph gInv α q p → IsPeriodicOnT2 q T := by
  sorry

end OMA.S_mo_219827
