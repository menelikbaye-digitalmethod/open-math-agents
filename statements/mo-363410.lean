import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Weak limits of asymptotically conformal $W^{1,2}$ maps between Riemannian surfaces

MathOverflow 363410: https://mathoverflow.net/questions/363410

Let $\mathcal{M}, \mathcal{N}$ be two-dimensional smooth, compact, connected, oriented Riemannian
manifolds (with or without boundaries). Let $f_n \in W^{1,2}(\mathcal{M}, \mathcal{N})$ with
$J f_n \ge 0$ a.e. such that $f_n \rightharpoonup f$ weakly in $W^{1,2}$ and
$$\int_{\mathcal{M}} \operatorname{dist}^2(df_n, \mathrm{CO}_2)\,dV_g \longrightarrow 0,$$
where $\mathrm{CO}_2 = \{\lambda R : \lambda \ge 0,\, R \in \mathrm{SO}_2\}$ and
$2\operatorname{dist}^2(df, \mathrm{CO}_2) = |df|^2 - 2 J f$.
Must $df \in \mathrm{CO}_2$ almost everywhere?

Because weak conformality is a local property on $\mathcal{M}$, we work on an arbitrary open
coordinate chart $\Omega \subset \mathbb{R}^2$ equipped with an arbitrary smooth Riemannian
metric $g$, and an arbitrary compact smooth oriented Riemannian surface $\mathcal{N} \subset
\mathbb{R}^K$ specified by its smooth tangent-bundle orthogonal projection $P$ and oriented
almost-complex structure $J$ (with $P^\top = P$, $P^2 = P$, $J^\top = -J$, $JP = PJ = J$,
$J^2 = -P$ on $\mathcal{N}$).
-/

namespace OMA.S_mo_363410

open MeasureTheory Filter Topology
open scoped BigOperators Matrix

/-- Determinant of a $2 \times 2$ metric matrix field $g$ at $x$. -/
def metricDet (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) : ℝ :=
  g x 0 0 * g x 1 1 - g x 0 1 * g x 1 0

/-- Smooth Riemannian metric on an open set $\Omega \subset \mathbb{R}^2$. -/
def IsSmoothRiemannianMetricOn (Ω : Set (Fin 2 → ℝ))
    (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  (∀ i j : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x i j) Ω) ∧
  (∀ x ∈ Ω, ∀ i j : Fin 2, g x i j = g x j i) ∧
  (∀ x ∈ Ω, ∀ v : Fin 2 → ℝ, v ≠ 0 →
    0 < ∑ i : Fin 2, ∑ j : Fin 2, g x i j * v i * v j)

/-- Compact smooth oriented two-dimensional Riemannian target $\mathcal{N} \subset \mathbb{R}^K$
with smooth tangent-bundle orthogonal projection $P$ and oriented $+90^\circ$ rotation $J$. -/
def IsOrientedSurfaceTarget {K : ℕ} (𝒩 : Set (Fin K → ℝ))
    (P J : (Fin K → ℝ) → Matrix (Fin K) (Fin K) ℝ) : Prop :=
  IsCompact 𝒩 ∧
  (∀ a b : Fin K, ContDiff ℝ (⊤ : ℕ∞) (fun y => P y a b)) ∧
  (∀ a b : Fin K, ContDiff ℝ (⊤ : ℕ∞) (fun y => J y a b)) ∧
  (∀ y ∈ 𝒩,
    (P y)ᵀ = P y ∧
    P y * P y = P y ∧
    (J y)ᵀ = -J y ∧
    J y * P y = J y ∧
    P y * J y = J y ∧
    J y * J y = -P y ∧
    ∃ w : Fin K → ℝ, P y *ᵥ w = w ∧ ∑ k : Fin K, w k ^ 2 = 1)

/-- Positively oriented $g(x)$-orthonormal basis vector $e_1(x)$ on $\mathbb{R}^2$. -/
noncomputable def orthoBasis0 (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    Fin 2 → ℝ :=
  ![1 / Real.sqrt (g x 0 0), 0]

/-- Positively oriented $g(x)$-orthonormal basis vector $e_2(x)$ on $\mathbb{R}^2$. -/
noncomputable def orthoBasis1 (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    Fin 2 → ℝ :=
  ![-g x 0 1 / Real.sqrt (g x 0 0 * metricDet g x),
    Real.sqrt (g x 0 0) / Real.sqrt (metricDet g x)]

/-- Action of a differential $L = (\partial_0 f, \partial_1 f)$ on the positively oriented
$g(x)$-orthonormal frame $(e_1(x), e_2(x))$. -/
noncomputable def mapOrtho (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ)
    {K : ℕ} (L : Fin 2 → Fin K → ℝ) (a : Fin 2) : Fin K → ℝ :=
  match a with
  | 0 => fun k => orthoBasis0 g x 0 * L 0 k + orthoBasis0 g x 1 * L 1 k
  | 1 => fun k => orthoBasis1 g x 0 * L 0 k + orthoBasis1 g x 1 * L 1 k

/-- Hilbert–Schmidt norm squared $|L|_g^2 = \|L e_1\|^2 + \|L e_2\|^2$. -/
noncomputable def hsNormSq (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ)
    {K : ℕ} (L : Fin 2 → Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, mapOrtho g x L 0 k ^ 2 + ∑ k : Fin K, mapOrtho g x L 1 k ^ 2

/-- Oriented Jacobian $J_g(L) = \langle J_{\mathcal{N}}(y)(L e_1), L e_2 \rangle$. -/
noncomputable def jacMap (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    {K : ℕ} (J : (Fin K → ℝ) → Matrix (Fin K) (Fin K) ℝ)
    (x : Fin 2 → ℝ) (y : Fin K → ℝ) (L : Fin 2 → Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, (J y *ᵥ mapOrtho g x L 0) k * mapOrtho g x L 1 k

/-- Squared distance to the conformal cone $\mathrm{CO}_2$:
$\operatorname{dist}^2(L, \mathrm{CO}_2) = \frac{1}{2}(|L|_g^2 - 2 J_g(L))$. -/
noncomputable def distSqCO2 (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    {K : ℕ} (J : (Fin K → ℝ) → Matrix (Fin K) (Fin K) ℝ)
    (x : Fin 2 → ℝ) (y : Fin K → ℝ) (L : Fin 2 → Fin K → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (hsNormSq g x L - 2 * jacMap g J x y L)

/-- Membership $L \in \mathrm{CO}_2(T_x \mathcal{M}, T_y \mathcal{N}) = \{\lambda R :
\lambda \ge 0,\, R \in \mathrm{SO}_2(T_x \mathcal{M}, T_y \mathcal{N})\}$. -/
def IsInCO2 (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    {K : ℕ} (P J : (Fin K → ℝ) → Matrix (Fin K) (Fin K) ℝ)
    (x : Fin 2 → ℝ) (y : Fin K → ℝ) (L : Fin 2 → Fin K → ℝ) : Prop :=
  (∀ i : Fin 2, P y *ᵥ L i = L i) ∧
  ∃ (lam : ℝ) (w : Fin K → ℝ),
    0 ≤ lam ∧ P y *ᵥ w = w ∧ (∑ k : Fin K, w k ^ 2 = 1) ∧
    mapOrtho g x L 0 = lam • w ∧
    mapOrtho g x L 1 = lam • (J y *ᵥ w)

/-- Weak $i$-th partial derivative in $L^2(\Omega)$. -/
def IsWeakDerivOn (Ω : Set (Fin 2 → ℝ)) (u : (Fin 2 → ℝ) → ℝ) (i : Fin 2)
    (v : (Fin 2 → ℝ) → ℝ) : Prop :=
  MemLp u 2 (volume.restrict Ω) ∧
  MemLp v 2 (volume.restrict Ω) ∧
  ∀ φ : (Fin 2 → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∫ x in Ω, u x * fderiv ℝ φ x (Pi.single i 1) ∂volume =
      -(∫ x in Ω, v x * φ x ∂volume)

/-- Weak convergence in $L^2(\Omega)$. -/
def WeaklyConvergesL2On (Ω : Set (Fin 2 → ℝ)) (u : ℕ → (Fin 2 → ℝ) → ℝ)
    (u₀ : (Fin 2 → ℝ) → ℝ) : Prop :=
  (∀ n, MemLp (u n) 2 (volume.restrict Ω)) ∧
  MemLp u₀ 2 (volume.restrict Ω) ∧
  ∀ ψ : (Fin 2 → ℝ) → ℝ, MemLp ψ 2 (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, u n x * ψ x ∂volume) atTop
      (𝓝 (∫ x in Ω, u₀ x * ψ x ∂volume))

/-- If $f_n \in W^{1,2}(\Omega, \mathcal{N})$ satisfy $J_g f_n \ge 0$ a.e.,
$f_n \rightharpoonup f$ weakly in $W^{1,2}(\Omega, \mathbb{R}^K)$, and
$\int_\Omega \operatorname{dist}^2(df_n, \mathrm{CO}_2)\,dV_g \to 0$,
must $f(x) \in \mathcal{N}$ and $df(x) \in \mathrm{CO}_2(T_x \Omega, T_{f(x)}\mathcal{N})$
for almost every $x \in \Omega$? -/
theorem main :
    ∀ {K : ℕ} (Ω : Set (Fin 2 → ℝ))
      (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
      (𝒩 : Set (Fin K → ℝ))
      (P J : (Fin K → ℝ) → Matrix (Fin K) (Fin K) ℝ)
      (f : ℕ → (Fin 2 → ℝ) → (Fin K → ℝ))
      (df : ℕ → (Fin 2 → ℝ) → Fin 2 → (Fin K → ℝ))
      (f₀ : (Fin 2 → ℝ) → (Fin K → ℝ))
      (df₀ : (Fin 2 → ℝ) → Fin 2 → (Fin K → ℝ)),
      IsOpen Ω →
      IsSmoothRiemannianMetricOn Ω g →
      IsOrientedSurfaceTarget 𝒩 P J →
      (∀ n i k, IsWeakDerivOn Ω (fun x => f n x k) i (fun x => df n x i k)) →
      (∀ i k, IsWeakDerivOn Ω (fun x => f₀ x k) i (fun x => df₀ x i k)) →
      (∀ k, WeaklyConvergesL2On Ω (fun n x => f n x k) (fun x => f₀ x k)) →
      (∀ i k, WeaklyConvergesL2On Ω (fun n x => df n x i k) (fun x => df₀ x i k)) →
      (∀ n, ∀ᵐ x ∂(volume.restrict Ω),
        f n x ∈ 𝒩 ∧
        (∀ i : Fin 2, P (f n x) *ᵥ df n x i = df n x i) ∧
        0 ≤ jacMap g J x (f n x) (df n x)) →
      (∀ n, IntegrableOn
        (fun x => distSqCO2 g J x (f n x) (df n x) * Real.sqrt (metricDet g x)) Ω volume) →
      Tendsto (fun n =>
        ∫ x in Ω, distSqCO2 g J x (f n x) (df n x) * Real.sqrt (metricDet g x) ∂volume)
        atTop (𝓝 0) →
      ∀ᵐ x ∂(volume.restrict Ω),
        f₀ x ∈ 𝒩 ∧ IsInCO2 g P J x (f₀ x) (df₀ x) := by
  sorry

end OMA.S_mo_363410
