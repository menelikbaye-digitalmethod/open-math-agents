import Mathlib

/-!
Source: https://mathoverflow.net/questions/53248
Credit: @joaonevess

Question (quoted):
Take a trivial vector bundle $E \times M$ on a manifold $M$ with connection
$\nabla = d + \omega$ where $\omega$ is an $End(E)$-valued 1 form. Let
$g: GL(E) \to End(E)$ be the tautological map sending a linear map in $GL(E)$
to itself as an element of $End(E)$. The claim is that the connection 1-form
on the (trivial) frame bundle for $E \times M$ is given by
$g^{-1} \pi^* \omega g + g^{-1} d g$. In particular, if $\omega = 0$ then
we get that the trivial connection on the trivial bundle is the
Maurer-Cartan 1-form. Unfortunately, I don't see how to give a convincing
proof of this - can someone help?

The sole answer computes the covariant derivative in the moving frame.
The base is a real smooth manifold, and the fiber is finite-dimensional
over the reals or complexes. A real normed-space structure compatible with
the fiber scalars is used to differentiate its endomorphisms. Invertible
continuous linear endomorphisms are the units of the endomorphism algebra.
The frame bundle is the product with those units, π is the first projection,
and tautological evaluates the second projection as an endomorphism.
The field ωform is a fiberwise real-linear map on the tangent bundle
whose evaluation is smooth. IsFrameConnection characterizes the form
by the pullback covariant derivative of each moving section q ↦ g(q)e,
expressed in the frame at q. The final clause gives the Maurer-Cartan
form when ωform vanishes.
-/

namespace OMA.S_mo_53248

open scoped Manifold ContDiff

section

variable {𝕜 : Type*} [RCLike 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable [NormedSpace ℝ E] [SMulCommClass 𝕜 ℝ E]
variable {V H M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

noncomputable abbrev frameModel (I : ModelWithCorners ℝ V H) (𝕜 E : Type*) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] [SMulCommClass 𝕜 ℝ E] :=
  I.prod 𝓘(ℝ, E →L[𝕜] E)

def tautological (p : M × (E →L[𝕜] E)ˣ) : E →L[𝕜] E := p.2.val

variable [CompleteSpace E]

def IsFrameConnection (I : ModelWithCorners ℝ V H)
    (ωform : (x : M) → TangentSpace I x →L[ℝ] (E →L[𝕜] E))
    (p : M × (E →L[𝕜] E)ˣ) (w : TangentSpace (frameModel I 𝕜 E) p)
    (a : E →L[𝕜] E) : Prop :=
  ∀ e : E, (tautological p) (a e) =
      (show E from
        (mfderiv (frameModel I 𝕜 E) 𝓘(ℝ, E) (fun q => (tautological q) e) p) w) +
      (ωform p.1 ((mfderiv (frameModel I 𝕜 E) I Prod.fst p) w)) ((tautological p) e)

end

theorem main :
    ∀ {𝕜 E V H M : Type*} [RCLike 𝕜]
      [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] [FiniteDimensional 𝕜 E]
      [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [SMulCommClass 𝕜 ℝ E]
      [NormedAddCommGroup V] [NormedSpace ℝ V]
      [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
      (I : ModelWithCorners ℝ V H) [IsManifold I ∞ M]
      (ωform : (x : M) → TangentSpace I x →L[ℝ] (E →L[𝕜] E))
      (_hωform : ContMDiff (I.prod 𝓘(ℝ, V)) 𝓘(ℝ, E →L[𝕜] E) ∞
        (fun w : TangentBundle I M => ωform w.1 w.2))
      (p : M × (E →L[𝕜] E)ˣ) (w : TangentSpace (frameModel I 𝕜 E) p),
    let g := tautological p
    let ig : E →L[𝕜] E := (p.2⁻¹ : (E →L[𝕜] E)ˣ).val
    let dg : E →L[𝕜] E := (mfderiv (frameModel I 𝕜 E) 𝓘(ℝ, E →L[𝕜] E) tautological p) w
    let dπ := (mfderiv (frameModel I 𝕜 E) I Prod.fst p) w
    let a := ig * (ωform p.1 dπ * g) + ig * dg
    IsFrameConnection I ωform p w a ∧
      (∀ a' : E →L[𝕜] E, IsFrameConnection I ωform p w a' → a' = a) ∧
      (ωform = 0 → a = ig * dg) := by
  sorry

end OMA.S_mo_53248
