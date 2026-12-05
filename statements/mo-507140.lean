import Mathlib

/-!
# Equivariant embeddings of manifolds into representations

Source: https://mathoverflow.net/questions/507140

Question (quoted): "For a given compact Lie (or even finite or even $C_p$) group $G$ and a
$G$-equivariant compact smooth manifold $M$, one can find a smooth embedding of $M$ into a
representation of $G$. [...] More precisely, assuming $M$ has an equivariant stable framing,
i.e. an isomorphism of equivariant bundles $\underline V\cong T_M\oplus \underline W$ (here
$V,W\in Rep(G)$, and $\underline V,\underline W$ denote the corresponding equivariant bundles),
can one embed $M$ equivariantly into $V\oplus \mathbb R^n, n\gg 0$? (where the $G$-action on
$\mathbb R^n$ is trivial)"

Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

Model and reading choices:
* `G` is a finite group (the asker explicitly allows "or even finite"). Since this is a universal
  claim over a smaller class of groups than compact Lie groups, a refutation of `main` also
  refutes the claim for compact Lie groups.
* `M` is a compact Hausdorff smooth (`C^∞`) manifold of an arbitrary dimension `d`, modelled on
  `EuclideanSpace ℝ (Fin d)` (no boundary), with a `G`-action by smooth maps `x ↦ g • x`.
* `V` and `W` are finite-dimensional real normed spaces carrying representations
  `rhoV`, `rhoW : Representation ℝ G V / W`; `R^n` is `Fin n → ℝ` with the trivial action.
* An equivariant stable framing is an isomorphism of equivariant vector bundles
  `T M ⊕ W ≅ V` (trivial bundles). It is modelled as a family of fibrewise continuous linear
  equivalences `e x : T_x M × W ≃L[ℝ] V` which is smooth as a map of total spaces
  `TM × W → V`, and is equivariant: `e (g•x) (D(g•)_x v, rhoW g w) = rhoV g (e x (v, w))`.
  (The inverse of a smooth fibrewise-linear bundle isomorphism is automatically smooth, so
  only the forward map is required to be smooth.)
* "Embed equivariantly into `V ⊕ R^n, n ≫ 0`" is read as: for some `n` there is a smooth
  embedding (Mathlib's `Manifold.IsSmoothEmbedding`: an immersion that is a topological
  embedding) `f : M → V × (Fin n → ℝ)` with `f (g • x) = (rhoV g (f x).1, (f x).2)`.
  Existence for some `n` is equivalent to existence for all large `n` (compose with an inclusion).
* Only the asker's first question (does the stable framing alone suffice?) is formalized. The
  questions about the smallest representation and about sufficiency of the orbit-type and
  fixed-point tangent conditions are not formalized.
-/

open scoped ContDiff Manifold
open Manifold

namespace OMA.S_mo_507140

/-- The model space `ℝ^d`. -/
abbrev E (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- The `G`-action on `M` is by smooth maps. -/
def SmoothAction (G : Type) [Group G] (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (E d) M] [MulAction G M] : Prop :=
  ∀ g : G, ContMDiff 𝓘(ℝ, E d) 𝓘(ℝ, E d) ∞ (fun x : M => g • x)

/-- An equivariant stable framing `T M ⊕ W ≅ V` of the smooth `G`-manifold `M`: fibrewise
continuous linear equivalences `T_x M × W ≃ V`, smooth as a map of total spaces, intertwining
the derivative of the action (plus `rhoW`) with `rhoV`. -/
structure EquivStableFraming (G : Type) [Group G] (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (E d) M] [IsManifold 𝓘(ℝ, E d) ∞ M] [MulAction G M]
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    (rhoV : Representation ℝ G V) (rhoW : Representation ℝ G W) where
  /-- The fibrewise isomorphisms. -/
  e : ∀ x : M, (TangentSpace 𝓘(ℝ, E d) x × W) ≃L[ℝ] V
  /-- Smoothness as a map of total spaces `TM × W → V`. -/
  smooth : ContMDiff ((𝓘(ℝ, E d)).tangent.prod 𝓘(ℝ, W)) 𝓘(ℝ, V) ∞
    (fun p : TangentBundle 𝓘(ℝ, E d) M × W => e p.1.proj (p.1.snd, p.2))
  /-- Equivariance. -/
  equivariant : ∀ (g : G) (x : M) (v : TangentSpace 𝓘(ℝ, E d) x) (w : W),
    e (g • x) (mfderiv 𝓘(ℝ, E d) 𝓘(ℝ, E d) (fun y : M => g • y) x v, rhoW g w) =
      rhoV g (e x (v, w))

/-- The asker's question: every compact smooth `G`-manifold with an equivariant stable framing
`T M ⊕ W ≅ V` embeds smoothly and equivariantly into `V ⊕ ℝ^n` for some `n`. -/
theorem main : ∀ (G : Type) [Group G] [Fintype G] (d : ℕ) (M : Type) [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [ChartedSpace (E d) M] [IsManifold 𝓘(ℝ, E d) ∞ M]
    [MulAction G M], SmoothAction G d M →
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
      (rhoV : Representation ℝ G V) (rhoW : Representation ℝ G W),
      Nonempty (EquivStableFraming G d M V W rhoV rhoW) →
      ∃ (n : ℕ) (f : M → V × (Fin n → ℝ)),
        IsSmoothEmbedding 𝓘(ℝ, E d) 𝓘(ℝ, V × (Fin n → ℝ)) ∞ f ∧
          ∀ (g : G) (x : M), f (g • x) = (rhoV g (f x).1, (f x).2) := by
  sorry

end OMA.S_mo_507140
