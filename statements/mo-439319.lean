import Mathlib

/-!
# Jacobi equation and conjugate points on solution curves of the Van der Pol vector field

Source: https://mathoverflow.net/questions/439319
Credit: @dzako

Let $X$ be a geodesible non-vanishing vector field on a manifold $M$, i.e. there exists a
Riemannian metric $g$ on $M$ such that all integral curves of $X$ are unparametrized geodesics
of $(M, g)$.

This problem asks:
1. Is the index (or number of conjugate points) of an orbit or closed orbit encoded in the
   vector field $X$ alone, independently of the compatible Riemannian metric $g$?
   - In general (already on $S^3$ with the Hopf vector field $X$), the answer is **no**: the
     1-parameter family of Berger sphere metrics $g_\varepsilon$ ($\varepsilon > 0$) all make
     every integral curve of $X$ a closed geodesic, yet along the same closed orbit $\gamma$,
     the number of interior conjugate points varies from $0$ (at $\varepsilon = 1/2$) to
     $2m^2 - 1$ (at $\varepsilon = m \in \mathbb{N}_{>0}$), and the closed-geodesic Morse index
     jumps from exact index $2$ (at $\varepsilon = 1$) to arbitrarily large values
     $\ge 2(2m^2 - 1)$ (at $\varepsilon = m \ge 2$).
   - By contrast, in dimension $2$ (on any open $U \subseteq \mathbb{R}^2$), for *every*
     non-vanishing smooth vector field $X$ and *every* compatible smooth metric $g$ making all
     integral curves of $X$ unparametrized geodesics, every orbit has **zero conjugate points**
     and every closed orbit has **Morse index $0$** (the periodic index form is always $\ge 0$).
2. Regardless of the sign of the curvature, is there a smooth Riemannian metric $g$ on the
   punctured plane $\mathbb{R}^2 \setminus \{0\}$ such that all solution curves of the Van der
   Pol vector field $V(x, y) = (y - (x^3 - x), -x)$ are unparametrized geodesics and have no
   conjugate points at all?
   - The answer is **yes**, witnessed by an explicit smooth Riemannian metric $g$ on
     $\mathbb{R}^2 \setminus \{0\}$.
-/

namespace OMA.S_mo_439319

open scoped BigOperators

/-! ### Part A: 3D Riemannian geometry on $S^3 \subset \mathbb{R}^4$ and the Hopf flow -/

/-- The unit 3-sphere $S^3 \subset \mathbb{R}^4$. -/
def S3 : Set (Fin 4 → ℝ) :=
  {p | ∑ i : Fin 4, p i ^ 2 = 1}

/-- Standard Euclidean inner product on $\mathbb{R}^4$. -/
def dot4 (u v : Fin 4 → ℝ) : ℝ :=
  ∑ i : Fin 4, u i * v i

/-- Tangency to $S^3$ at $p \in S^3$: $\langle p, v \rangle = 0$. -/
def IsTangentS3 (p v : Fin 4 → ℝ) : Prop :=
  dot4 p v = 0

/-- The non-vanishing Hopf vector field $X(p) = (-p_1, p_0, -p_3, p_2)$ on $S^3$. -/
def hopfField (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-(p 1), p 0, -(p 3), p 2]

/-- Standard ambient Lie bracket $[U, V](p) = DV(p)(U(p)) - DU(p)(V(p))$ on $\mathbb{R}^4$. -/
noncomputable def lieBracket4 (U V : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fderiv ℝ V p (U p) - fderiv ℝ U p (V p)

/-- A smooth Riemannian metric on $S^3 \subset \mathbb{R}^4$, given by a smooth ambient symmetric
bilinear form that is strictly positive definite on $T_p S^3$ for every $p \in S^3$. -/
structure MetricS3 where
  val : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ
  smooth : ∀ u v : Fin 4 → ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun p => val p u v)
  symm : ∀ p u v, val p u v = val p v u
  add_left : ∀ p u₁ u₂ v, val p (u₁ + u₂) v = val p u₁ v + val p u₂ v
  smul_left : ∀ p (c : ℝ) u v, val p (c • u) v = c * val p u v
  pos_def : ∀ p ∈ S3, ∀ v, IsTangentS3 p v → v ≠ 0 → 0 < val p v v

/-- An affine connection $\nabla$ on smooth tangent vector fields to $S^3$ is the Levi-Civita
connection of $g$ if it preserves tangency, is $C^\infty$-linear in the first argument, satisfies
the Leibniz rule in the second argument, is torsion-free, and is compatible with $g$. -/
def IsLeviCivitaS3 (g : MetricS3)
    (nabla : ((Fin 4 → ℝ) → (Fin 4 → ℝ)) → ((Fin 4 → ℝ) → (Fin 4 → ℝ)) →
      (Fin 4 → ℝ) → (Fin 4 → ℝ)) : Prop :=
  (∀ U V, ContDiff ℝ (⊤ : ℕ∞) U → ContDiff ℝ (⊤ : ℕ∞) V →
    (∀ p ∈ S3, IsTangentS3 p (U p)) → (∀ p ∈ S3, IsTangentS3 p (V p)) →
    ContDiff ℝ (⊤ : ℕ∞) (nabla U V) ∧ ∀ p ∈ S3, IsTangentS3 p (nabla U V p)) ∧
  (∀ U₁ U₂ V p, p ∈ S3 → nabla (fun q => U₁ q + U₂ q) V p = nabla U₁ V p + nabla U₂ V p) ∧
  (∀ (f : (Fin 4 → ℝ) → ℝ) U V p, p ∈ S3 →
    nabla (fun q => f q • U q) V p = f p • nabla U V p) ∧
  (∀ U V₁ V₂, ContDiff ℝ (⊤ : ℕ∞) V₁ → ContDiff ℝ (⊤ : ℕ∞) V₂ →
    ∀ p ∈ S3, nabla U (fun q => V₁ q + V₂ q) p = nabla U V₁ p + nabla U V₂ p) ∧
  (∀ (f : (Fin 4 → ℝ) → ℝ) U V, ContDiff ℝ (⊤ : ℕ∞) f → ContDiff ℝ (⊤ : ℕ∞) V →
    (∀ q ∈ S3, IsTangentS3 q (V q)) →
    ∀ p ∈ S3, nabla U (fun q => f q • V q) p =
      (fderiv ℝ f p (U p)) • V p + f p • nabla U V p) ∧
  (∀ U V, ContDiff ℝ (⊤ : ℕ∞) U → ContDiff ℝ (⊤ : ℕ∞) V →
    (∀ p ∈ S3, IsTangentS3 p (U p)) → (∀ p ∈ S3, IsTangentS3 p (V p)) →
    ∀ p ∈ S3, nabla U V p - nabla V U p = lieBracket4 U V p) ∧
  (∀ U V W, ContDiff ℝ (⊤ : ℕ∞) U → ContDiff ℝ (⊤ : ℕ∞) V → ContDiff ℝ (⊤ : ℕ∞) W →
    (∀ p ∈ S3, IsTangentS3 p (U p)) → (∀ p ∈ S3, IsTangentS3 p (V p)) →
    (∀ p ∈ S3, IsTangentS3 p (W p)) →
    ∀ p ∈ S3, fderiv ℝ (fun q => g.val q (V q) (W q)) p (U p) =
      g.val p (nabla U V p) (W p) + g.val p (V p) (nabla U W p))

/-- Riemann curvature operator $R(U, V) W = \nabla_U \nabla_V W - \nabla_V \nabla_U W - \nabla_{[U, V]} W$. -/
noncomputable def riemannS3
    (nabla : ((Fin 4 → ℝ) → (Fin 4 → ℝ)) → ((Fin 4 → ℝ) → (Fin 4 → ℝ)) →
      (Fin 4 → ℝ) → (Fin 4 → ℝ))
    (U V W : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  nabla U (nabla V W) p - nabla V (nabla U W) p - nabla (lieBracket4 U V) W p

/-- Standard global horizontal orthonormal frame fields $E_1, E_2$ on $S^3$ complementary to `hopfField`. -/
def hopfE1 (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-(p 2), p 3, p 0, -(p 1)]

def hopfE2 (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-(p 3), -(p 2), p 1, p 0]

/-- Covariant derivative $D_s W$ of a tangent vector field $W(s)$ along a smooth curve
$\gamma : \mathbb{R} \to S^3$, expressed via the global frame $\{X, E_1, E_2\}$ of $S^3$. -/
noncomputable def covDerivAlongS3
    (nabla : ((Fin 4 → ℝ) → (Fin 4 → ℝ)) → ((Fin 4 → ℝ) → (Fin 4 → ℝ)) →
      (Fin 4 → ℝ) → (Fin 4 → ℝ))
    (Tfield : (Fin 4 → ℝ) → (Fin 4 → ℝ))
    (γ W : ℝ → Fin 4 → ℝ) (s : ℝ) : Fin 4 → ℝ :=
  let w0 : ℝ → ℝ := fun τ => dot4 (W τ) (hopfField (γ τ))
  let w1 : ℝ → ℝ := fun τ => dot4 (W τ) (hopfE1 (γ τ))
  let w2 : ℝ → ℝ := fun τ => dot4 (W τ) (hopfE2 (γ τ))
  deriv w0 s • hopfField (γ s) + deriv w1 s • hopfE1 (γ s) + deriv w2 s • hopfE2 (γ s) +
    w0 s • nabla Tfield hopfField (γ s) +
    w1 s • nabla Tfield hopfE1 (γ s) +
    w2 s • nabla Tfield hopfE2 (γ s)

/-- Normal curvature operator $R(W(s), T(\gamma(s))) T(\gamma(s))$ along an integral curve $\gamma$
of a unit-speed geodesic vector field $T$ on $S^3$. -/
noncomputable def curvOpAlongS3
    (nabla : ((Fin 4 → ℝ) → (Fin 4 → ℝ)) → ((Fin 4 → ℝ) → (Fin 4 → ℝ)) →
      (Fin 4 → ℝ) → (Fin 4 → ℝ))
    (Tfield : (Fin 4 → ℝ) → (Fin 4 → ℝ))
    (γ W : ℝ → Fin 4 → ℝ) (s : ℝ) : Fin 4 → ℝ :=
  dot4 (W s) (hopfField (γ s)) • riemannS3 nabla hopfField Tfield Tfield (γ s) +
    dot4 (W s) (hopfE1 (γ s)) • riemannS3 nabla hopfE1 Tfield Tfield (γ s) +
    dot4 (W s) (hopfE2 (γ s)) • riemannS3 nabla hopfE2 Tfield Tfield (γ s)

/-- A smooth normal vector field $J$ along a unit-speed integral curve $\gamma$ of $T$ on $(S^3, g)$
is a normal Jacobi field if $J(s) \in T_{\gamma(s)} S^3$, $g(J(s), T(\gamma(s))) = 0$, and
$D_s^2 J(s) + R(J(s), T(\gamma(s))) T(\gamma(s)) = 0$ for all $s$. -/
def IsNormalJacobiS3 (g : MetricS3)
    (nabla : ((Fin 4 → ℝ) → (Fin 4 → ℝ)) → ((Fin 4 → ℝ) → (Fin 4 → ℝ)) →
      (Fin 4 → ℝ) → (Fin 4 → ℝ))
    (Tfield : (Fin 4 → ℝ) → (Fin 4 → ℝ))
    (γ J : ℝ → Fin 4 → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) J ∧
  (∀ s, IsTangentS3 (γ s) (J s)) ∧
  (∀ s, g.val (γ s) (J s) (Tfield (γ s)) = 0) ∧
  (∀ s, covDerivAlongS3 nabla Tfield γ (covDerivAlongS3 nabla Tfield γ J) s +
    curvOpAlongS3 nabla Tfield γ J s = 0)

/-- The index form $I(W) = \int_0^L \bigl(g(D_s W, D_s W) - g(R(W, T) T, W)\bigr)\,ds$
along a closed unit-speed geodesic $\gamma$ of length $L > 0$ on $(S^3, g)$. -/
noncomputable def indexFormS3 (g : MetricS3)
    (nabla : ((Fin 4 → ℝ) → (Fin 4 → ℝ)) → ((Fin 4 → ℝ) → (Fin 4 → ℝ)) →
      (Fin 4 → ℝ) → (Fin 4 → ℝ))
    (Tfield : (Fin 4 → ℝ) → (Fin 4 → ℝ))
    (γ W : ℝ → Fin 4 → ℝ) (L : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..L,
    (g.val (γ s) (covDerivAlongS3 nabla Tfield γ W s) (covDerivAlongS3 nabla Tfield γ W s) -
      g.val (γ s) (curvOpAlongS3 nabla Tfield γ W s) (W s))

/-- The closed Hopf circle $\gamma_0(t) = (\cos t, \sin t, 0, 0)$ through $(1, 0, 0, 0) \in S^3$. -/
noncomputable def hopfOrbit0 (t : ℝ) : Fin 4 → ℝ :=
  ![Real.cos t, Real.sin t, 0, 0]

/-! ### Part B: 2D Riemannian geometry, Jacobi equation, and Van der Pol vector field -/

/-- The punctured plane $\mathbb{R}^2 \setminus \{(0, 0)\}$. -/
def puncturedPlane : Set (ℝ × ℝ) :=
  {p | p ≠ (0, 0)}

/-- Partial derivative with respect to the first coordinate $x$. -/
noncomputable def partialX (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ f p (1, 0)

/-- Partial derivative with respect to the second coordinate $y$. -/
noncomputable def partialY (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ f p (0, 1)

/-- Directional derivative $X \cdot f = X_1 \partial_x f + X_2 \partial_y f$. -/
noncomputable def vecDeriv (X : ℝ × ℝ → ℝ × ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (X p).1 * partialX f p + (X p).2 * partialY f p

/-- A smooth Riemannian metric on an open set $U \subseteq \mathbb{R}^2$. -/
structure Metric2D (U : Set (ℝ × ℝ)) where
  g00 : ℝ × ℝ → ℝ
  g01 : ℝ × ℝ → ℝ
  g11 : ℝ × ℝ → ℝ
  smooth00 : ContDiffOn ℝ (⊤ : ℕ∞) g00 U
  smooth01 : ContDiffOn ℝ (⊤ : ℕ∞) g01 U
  smooth11 : ContDiffOn ℝ (⊤ : ℕ∞) g11 U
  pos00 : ∀ p ∈ U, 0 < g00 p
  posDet : ∀ p ∈ U, 0 < g00 p * g11 p - g01 p ^ 2

/-- Metric component $g_{ij}(p)$ for $i, j \in \operatorname{Fin} 2$. -/
def metricComp {U : Set (ℝ × ℝ)} (g : Metric2D U) (i j : Fin 2) (p : ℝ × ℝ) : ℝ :=
  match i, j with
  | 0, 0 => g.g00 p
  | 0, 1 => g.g01 p
  | 1, 0 => g.g01 p
  | 1, 1 => g.g11 p

/-- Inverse metric component $g^{ij}(p)$ for $i, j \in \operatorname{Fin} 2$. -/
noncomputable def invMetricComp {U : Set (ℝ × ℝ)} (g : Metric2D U) (i j : Fin 2) (p : ℝ × ℝ) : ℝ :=
  let det := g.g00 p * g.g11 p - g.g01 p ^ 2
  match i, j with
  | 0, 0 => g.g11 p / det
  | 0, 1 => -(g.g01 p) / det
  | 1, 0 => -(g.g01 p) / det
  | 1, 1 => g.g00 p / det

/-- Coordinate partial derivative $\partial_k f(p)$ for $k \in \operatorname{Fin} 2$. -/
noncomputable def partialCoord (k : Fin 2) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  match k with
  | 0 => partialX f p
  | 1 => partialY f p

/-- Christoffel symbols of the second kind $\Gamma^k_{ij}(p)$. -/
noncomputable def christoffel {U : Set (ℝ × ℝ)} (g : Metric2D U) (k i j : Fin 2) (p : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin 2,
    invMetricComp g k l p *
      (partialCoord i (metricComp g j l) p +
        partialCoord j (metricComp g i l) p -
        partialCoord l (metricComp g i j) p)

/-- Riemann curvature tensor component $R^l_{kij}(p)$. -/
noncomputable def riemann2D {U : Set (ℝ × ℝ)} (g : Metric2D U) (l k i j : Fin 2) (p : ℝ × ℝ) : ℝ :=
  partialCoord i (christoffel g l j k) p -
  partialCoord j (christoffel g l i k) p +
  ∑ m : Fin 2, (christoffel g l i m p * christoffel g m j k p -
                christoffel g l j m p * christoffel g m i k p)

/-- Gaussian curvature $K_g(p) = (g_{00} R^0_{101} + g_{01} R^1_{101}) / \det g$. -/
noncomputable def gaussianCurvature {U : Set (ℝ × ℝ)} (g : Metric2D U) (p : ℝ × ℝ) : ℝ :=
  (g.g00 p * riemann2D g 0 1 0 1 p + g.g01 p * riemann2D g 1 1 0 1 p) /
    (g.g00 p * g.g11 p - g.g01 p ^ 2)

/-- Riemannian inner product $g_p(u, v)$. -/
def metricInner {U : Set (ℝ × ℝ)} (g : Metric2D U) (p u v : ℝ × ℝ) : ℝ :=
  g.g00 p * u.1 * v.1 + g.g01 p * (u.1 * v.2 + u.2 * v.1) + g.g11 p * u.2 * v.2

/-- Unit tangent field $E_1 = X / |X|_g$ associated to a non-vanishing vector field $X$. -/
noncomputable def unitTangent {U : Set (ℝ × ℝ)} (g : Metric2D U) (X : ℝ × ℝ → ℝ × ℝ)
    (p : ℝ × ℝ) : ℝ × ℝ :=
  let spd := Real.sqrt (metricInner g p (X p) (X p))
  ((X p).1 / spd, (X p).2 / spd)

/-- Levi-Civita covariant derivative $(\nabla_A B)(p)$ in coordinates on $U \subseteq \mathbb{R}^2$. -/
noncomputable def covDeriv2D {U : Set (ℝ × ℝ)} (g : Metric2D U)
    (A B : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let a0 := (A p).1
  let a1 := (A p).2
  let b0 := (B p).1
  let b1 := (B p).2
  (vecDeriv A (fun q => (B q).1) p +
      christoffel g 0 0 0 p * a0 * b0 + christoffel g 0 0 1 p * a0 * b1 +
      christoffel g 0 1 0 p * a1 * b0 + christoffel g 0 1 1 p * a1 * b1,
   vecDeriv A (fun q => (B q).2) p +
      christoffel g 1 0 0 p * a0 * b0 + christoffel g 1 0 1 p * a0 * b1 +
      christoffel g 1 1 0 p * a1 * b0 + christoffel g 1 1 1 p * a1 * b1)

/-- All integral curves of $X$ are unparametrized geodesics of $g$ on $U$:
$\nabla_{E_1} E_1 = 0$ everywhere on $U$ (equivalently geodesic curvature $\kappa_g \equiv 0$). -/
def IsGeodesicField {U : Set (ℝ × ℝ)} (g : Metric2D U) (X : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ∀ p ∈ U, covDeriv2D g (unitTangent g X) (unitTangent g X) p = (0, 0)

/-- The Van der Pol vector field $V(x, y) = (y - (x^3 - x), -x)$. -/
def vanDerPol (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2 - (p.1 ^ 3 - p.1), -p.1)

/-- Complete resolution of MathOverflow #439319:
1. **(Question 1 — Negative in dimension $\ge 3$):** For the non-vanishing Hopf vector field $X$
   on $S^3$, there is a family of smooth Riemannian metrics $g_\varepsilon$ ($\varepsilon > 0$)
   with Levi-Civita connections $\nabla^\varepsilon$ making every integral curve of $X$ a
   constant-speed closed geodesic (specifically, the unit-speed reparametrization
   $\gamma_\varepsilon(s) = \gamma_0(s / \varepsilon)$ of the same closed orbit $\gamma_0$ has
   period $L_\varepsilon = 2\pi\varepsilon$), such that:
   - at $\varepsilon = 1/2$, $\gamma_{1/2}$ has **no interior conjugate points** on $(0, \pi]$;
   - at $\varepsilon = 1$, $\gamma_1$ has an interior conjugate point at $s = \pi$ and exact
     closed-geodesic **Morse index $2$** (negative definite on a 2D subspace of $2\pi$-periodic
     normal variations, and nonnegative on its $L^2$-orthogonal complement);
   - for every $m \in \mathbb{N}$ with $m \ge 1$, $\gamma_m$ has at least $2m^2 - 1$ distinct
     interior conjugate points in $(0, 2\pi m)$ and a $2(2m^2 - 1)$-dimensional subspace of
     $2\pi m$-periodic normal variations on which the closed-geodesic index form is strictly
     negative definite (so the number of conjugate points and both indices vary unboundedly with
     the compatible metric and are not determined by $X$ alone).
2. **(Question 1 — Dimension-2 obstruction for the Van der Pol motivation):** On any open
   $U \subseteq \mathbb{R}^2$, for *every* smooth non-vanishing vector field $X$ and *every*
   compatible smooth Riemannian metric $g$ on $U$ making all integral curves of $X$
   unparametrized geodesics, every unit-speed integral curve $\gamma$ of $X$ has **no conjugate
   points** ($y'' + K_g(\gamma(s)) y = 0$ with $y(a) = y(b) = 0 \implies y \equiv 0$ on $[a, b]$),
   and every closed unit-speed integral curve $\gamma$ of period $L > 0$ has **Morse index $0$**
   (the periodic index form $\int_0^L (y'(s)^2 - K_g(\gamma(s)) y(s)^2)\,ds \ge 0$ for every
   $L$-periodic $C^1$ function $y$).
3. **(Question 2 — Affirmative for Van der Pol on $\mathbb{R}^2 \setminus \{0\}$):** There exists
   a smooth Riemannian metric $g$ on $\mathbb{R}^2 \setminus \{0\}$ such that all solution curves
   of the Van der Pol vector field are unparametrized geodesics of $g$ and have no conjugate
   points at all (and zero closed-geodesic Morse index on any closed orbit). -/
theorem main :
    -- (1) Negative answer to Q1 on S³ via the Berger sphere family for the Hopf flow:
    (∃ (g : ℝ → MetricS3)
       (nabla : ℝ → ((Fin 4 → ℝ) → (Fin 4 → ℝ)) → ((Fin 4 → ℝ) → (Fin 4 → ℝ)) →
         (Fin 4 → ℝ) → (Fin 4 → ℝ)),
      -- Every g ε (ε > 0) has Levi-Civita connection nabla ε making all Hopf orbits geodesics
      (∀ ε : ℝ, 0 < ε →
        IsLeviCivitaS3 (g ε) (nabla ε) ∧
        (∀ p ∈ S3, (g ε).val p (ε⁻¹ • hopfField p) (ε⁻¹ • hopfField p) = 1) ∧
        (∀ p ∈ S3, nabla ε (fun q => ε⁻¹ • hopfField q) (fun q => ε⁻¹ • hopfField q) p = 0)) ∧
      -- (1a) At ε = 1/2: ZERO interior conjugate points on (0, π] along γ_{1/2}
      (∀ s0 : ℝ, 0 < s0 → s0 ≤ Real.pi →
        ∀ J : ℝ → Fin 4 → ℝ,
          IsNormalJacobiS3 (g (1 / 2)) (nabla (1 / 2)) (fun q => (1 / 2 : ℝ)⁻¹ • hopfField q)
            (fun s => hopfOrbit0 (s / (1 / 2))) J →
          J 0 = 0 → J s0 = 0 → ∀ s ∈ Set.Icc (0 : ℝ) s0, J s = 0) ∧
      -- (1b) At ε = 1: interior conjugate point at s = π AND exact closed-geodesic Morse index 2
      ((∃ J : ℝ → Fin 4 → ℝ,
          IsNormalJacobiS3 (g 1) (nabla 1) (fun q => (1 : ℝ)⁻¹ • hopfField q)
            (fun s => hopfOrbit0 (s / 1)) J ∧
          J 0 = 0 ∧ J Real.pi = 0 ∧ J (Real.pi / 2) ≠ 0) ∧
       (∃ P1 P2 : ℝ → Fin 4 → ℝ,
          (∀ c1 c2 : ℝ, (c1 ≠ 0 ∨ c2 ≠ 0) →
            let W : ℝ → Fin 4 → ℝ := fun s => c1 • P1 s + c2 • P2 s
            ContDiff ℝ (⊤ : ℕ∞) W ∧
            (∀ s, W (s + 2 * Real.pi) = W s) ∧
            (∀ s, IsTangentS3 (hopfOrbit0 s) (W s)) ∧
            (∀ s, (g 1).val (hopfOrbit0 s) (W s) (hopfField (hopfOrbit0 s)) = 0) ∧
            indexFormS3 (g 1) (nabla 1) (fun q => (1 : ℝ)⁻¹ • hopfField q)
              (fun s => hopfOrbit0 (s / 1)) W (2 * Real.pi) < 0) ∧
          (∀ W : ℝ → Fin 4 → ℝ,
            ContDiff ℝ (⊤ : ℕ∞) W →
            (∀ s, W (s + 2 * Real.pi) = W s) →
            (∀ s, IsTangentS3 (hopfOrbit0 s) (W s)) →
            (∀ s, (g 1).val (hopfOrbit0 s) (W s) (hopfField (hopfOrbit0 s)) = 0) →
            (∫ s in (0 : ℝ)..(2 * Real.pi), (g 1).val (hopfOrbit0 s) (W s) (P1 s)) = 0 →
            (∫ s in (0 : ℝ)..(2 * Real.pi), (g 1).val (hopfOrbit0 s) (W s) (P2 s)) = 0 →
            0 ≤ indexFormS3 (g 1) (nabla 1) (fun q => (1 : ℝ)⁻¹ • hopfField q)
              (fun s => hopfOrbit0 (s / 1)) W (2 * Real.pi)))) ∧
      -- (1c) For every m ≥ 1: at least 2m² - 1 interior conjugate points AND a 2(2m² - 1)-dim
      -- subspace of 2πm-periodic normal variations with strictly negative index form
      (∀ m : ℕ, 1 ≤ m →
        let L : ℝ := 2 * Real.pi * (m : ℝ)
        let γm : ℝ → Fin 4 → ℝ := fun s => hopfOrbit0 (s / (m : ℝ))
        let Tm : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun q => ((m : ℝ)⁻¹) • hopfField q
        (∃ S : Finset ℝ, S.card = 2 * m ^ 2 - 1 ∧
          ∀ s0 ∈ S, 0 < s0 ∧ s0 < L ∧
            ∃ J : ℝ → Fin 4 → ℝ,
              IsNormalJacobiS3 (g m) (nabla m) Tm γm J ∧
              J 0 = 0 ∧ J s0 = 0 ∧ ∃ s1, J s1 ≠ 0) ∧
        (∃ B : Fin (2 * (2 * m ^ 2 - 1)) → ℝ → Fin 4 → ℝ,
          ∀ c : Fin (2 * (2 * m ^ 2 - 1)) → ℝ, (∃ i, c i ≠ 0) →
            let W : ℝ → Fin 4 → ℝ := fun s => ∑ i, c i • B i s
            ContDiff ℝ (⊤ : ℕ∞) W ∧
            (∀ s, W (s + L) = W s) ∧
            (∀ s, IsTangentS3 (γm s) (W s)) ∧
            (∀ s, (g m).val (γm s) (W s) (Tm (γm s)) = 0) ∧
            indexFormS3 (g m) (nabla m) Tm γm W L < 0))) ∧
    -- (2) Universal 2D theorem: zero conjugate points & Morse index 0 for every geodesible planar flow
    (∀ (U : Set (ℝ × ℝ)), IsOpen U →
      ∀ (X : ℝ × ℝ → ℝ × ℝ), ContDiffOn ℝ (⊤ : ℕ∞) X U → (∀ p ∈ U, X p ≠ (0, 0)) →
      ∀ (g : Metric2D U), IsGeodesicField g X →
        (∀ (a b : ℝ) (γ : ℝ → ℝ × ℝ), a < b →
          (∀ s ∈ Set.Icc a b, γ s ∈ U) →
          (∀ s ∈ Set.Icc a b, HasDerivAt γ (unitTangent g X (γ s)) s) →
          ∀ (y y' : ℝ → ℝ),
            (∀ s ∈ Set.Icc a b, HasDerivAt y (y' s) s) →
            (∀ s ∈ Set.Icc a b, HasDerivAt y' (-(gaussianCurvature g (γ s) * y s)) s) →
            y a = 0 → y b = 0 → ∀ s ∈ Set.Icc a b, y s = 0) ∧
        (∀ (L : ℝ) (γ : ℝ → ℝ × ℝ), 0 < L →
          (∀ s, γ s ∈ U) →
          (∀ s, γ (s + L) = γ s) →
          (∀ s, HasDerivAt γ (unitTangent g X (γ s)) s) →
          ∀ (y y' : ℝ → ℝ),
            ContinuousOn y' (Set.Icc 0 L) →
            (∀ s ∈ Set.Icc 0 L, HasDerivAt y (y' s) s) →
            y L = y 0 →
            0 ≤ ∫ s in (0 : ℝ)..L, (y' s ^ 2 - gaussianCurvature g (γ s) * y s ^ 2))) ∧
    -- (3) Affirmative answer to Q2: explicit Van der Pol metric on ℝ² \ {0} with zero conjugate points
    (∃ g : Metric2D puncturedPlane,
      IsGeodesicField g vanDerPol ∧
      (∀ (a b : ℝ) (γ : ℝ → ℝ × ℝ), a < b →
        (∀ s ∈ Set.Icc a b, γ s ∈ puncturedPlane) →
        (∀ s ∈ Set.Icc a b, HasDerivAt γ (unitTangent g vanDerPol (γ s)) s) →
        ∀ (y y' : ℝ → ℝ),
          (∀ s ∈ Set.Icc a b, HasDerivAt y (y' s) s) →
          (∀ s ∈ Set.Icc a b, HasDerivAt y' (-(gaussianCurvature g (γ s) * y s)) s) →
          y a = 0 → y b = 0 → ∀ s ∈ Set.Icc a b, y s = 0)) := by
  sorry

end OMA.S_mo_439319
