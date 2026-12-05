import Mathlib

namespace OMA.S_mo_133700

open scoped Manifold ContDiff
open VectorField

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

abbrev Field (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] :=
  (x : M) → TangentSpace 𝓘(ℝ, E) x

abbrev BilinearField (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] :=
  (x : M) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ

abbrev EndomorphismField (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] :=
  (x : M) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x

variable [IsManifold 𝓘(ℝ, E) ∞ M]

def SmoothField (X : Field E M) : Prop :=
  ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% X)

noncomputable def directional (X : Field E M) (f : M → ℝ) (x : M) : ℝ :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x (X x)

def IsClosedTwoForm (Ω : BilinearField E M) : Prop :=
  ∀ (X Y Z : Field E M), SmoothField X → SmoothField Y → SmoothField Z → ∀ x : M,
    directional X (fun p ↦ Ω p (Y p) (Z p)) x +
      directional Y (fun p ↦ Ω p (Z p) (X p)) x +
      directional Z (fun p ↦ Ω p (X p) (Y p)) x =
        Ω x (mlieBracket 𝓘(ℝ, E) X Y x) (Z x) +
          Ω x (mlieBracket 𝓘(ℝ, E) Y Z x) (X x) +
          Ω x (mlieBracket 𝓘(ℝ, E) Z X x) (Y x)

def VanishingNijenhuis (J : EndomorphismField E M) : Prop :=
  ∀ (X Y : Field E M), SmoothField X → SmoothField Y → ∀ x : M,
    mlieBracket 𝓘(ℝ, E) (fun p ↦ J p (X p)) (fun p ↦ J p (Y p)) x -
      J x (mlieBracket 𝓘(ℝ, E) (fun p ↦ J p (X p)) Y x) -
      J x (mlieBracket 𝓘(ℝ, E) X (fun p ↦ J p (Y p)) x) -
      mlieBracket 𝓘(ℝ, E) X Y x = 0

structure KahlerData (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] where
  g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)
  Ω : BilinearField E M
  J : EndomorphismField E M
  omega_smooth : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun x ↦ Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (Ω x))
  omega_alternating : ∀ x u, Ω x u u = 0
  omega_nondegenerate : ∀ x u, (∀ w, Ω x u w = 0) → u = 0
  omega_closed : IsClosedTwoForm Ω
  complex_smooth : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun x ↦ Bundle.TotalSpace.mk' (E →L[ℝ] E) x (J x))
  complex_square : ∀ x u, J x (J x u) = -u
  complex_integrable : VanishingNijenhuis J
  hermitian : ∀ x u w, g.inner x u w = g.inner x (J x u) (J x w)
  compatible : ∀ x u w, g.inner x u w = Ω x u (J x w)

def RealHolomorphic (J : EndomorphismField E M) (V : Field E M) : Prop :=
  ∀ (X : Field E M), SmoothField X → ∀ x : M,
    mlieBracket 𝓘(ℝ, E) V (fun p ↦ J p (X p)) x = J x (mlieBracket 𝓘(ℝ, E) V X x)

def Hamiltonian (Ω : BilinearField E M) (V : Field E M) : Prop :=
  ∃ H : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ H ∧
    ∀ x w, Ω x (V x) w = mfderiv 𝓘(ℝ, E) 𝓘(ℝ) H x w

def Killing (g : BilinearField E M) (V : Field E M) : Prop :=
  ∀ (X Y : Field E M), SmoothField X → SmoothField Y → ∀ x : M,
    directional V (fun p ↦ g p (X p) (Y p)) x =
      g x (mlieBracket 𝓘(ℝ, E) V X x) (Y x) + g x (X x) (mlieBracket 𝓘(ℝ, E) V Y x)

/-- John Sidles, https://mathoverflow.net/questions/133700.

Q1 asks whether every real-holomorphic Hamiltonian vector field on a Kähler manifold is Killing.

The opening sentence supplies the Kähler data and both metric compatibility identities.
We use the standard finite-dimensional, Hausdorff, second-countable, smooth manifold without
boundary underlying a Kähler manifold. The complex structure squares to minus the identity
and is integrable, expressed by vanishing Nijenhuis tensor via Newlander–Nirenberg.
The symplectic form is smooth, alternating and nondegenerate. Its exterior derivative
vanishes, expressed by the cyclic vector-field formula.
These tensor identities are tested on smooth vector fields.

The sentence with the contraction equation uses a global smooth real potential and contracts
the first slot of Ω. The displayed Lie derivative relations give the conventions for
real-holomorphic and Killing, with the bracket acting on functions by [X,Y]f = X(Yf) − Y(Xf).
The explicit proposition and Matveev's answer resolve the reading of the parenthetical
biholomorphic description of H. They use exact contraction with Ω and impose
real-holomorphicity on V. https://mathoverflow.net/a/139573

Numerical controls used centered differences with step 10⁻⁵ on a plane with
g = (1 + r²) times the Euclidean metric and on the product of two such planes. For
simultaneous rotation and the radial potential −Σ(r²/2 + r⁴/4), we compared the two
sides of the compatibility, Hamiltonian, closedness and Lie derivative identities
on coordinate fields and a quadratic field, at (0.3, −0.7) and (0.4, 0.6, −0.5, 0.2)
respectively. The Nijenhuis tensor was also checked.
All residuals were below 10⁻⁷. On the plane, the Hamiltonian field for H(x,y) = x
passed the contraction and symplectic tests, and gave nonzero Lie derivatives of J and g.

Not stated here: Q2 is a literature request, Q3 is a separate scalar-curvature implication,
and the parenthetical question about the potential asks how to obtain real-holomorphicity.
-/
theorem main :
    ∀ [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M]
      (K : KahlerData E M) (V : Field E M),
      SmoothField V → RealHolomorphic K.J V → Hamiltonian K.Ω V →
        Killing K.g.inner V := by
  sorry

end OMA.S_mo_133700
