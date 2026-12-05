import Mathlib

/-!
# Separator-based derivations lie in the derivation module of a graphic arrangement

Source: https://arxiv.org/abs/2504.19893 (Leonie Mühlherr, Separator-based derivations of graphic
arrangements, Lemma 3.4, with Definition 1.2 of the derivation θ_C^T)

> Definition. Let G be a graph and T a separator of G and let C be a connected component of
> G∖T. We define a derivation of D(A(G)) by θ_C^T = ∑_{i ∈ C} ∏_{t ∈ T} (x_i − x_t) · D_i,
> where D_i is the partial derivative ∂_{x_i}.
>
> Lemma. Let G be a simple graph. The separator based derivation θ_C^T is in the derivation
> module D(A(G)) for any separator T of G and C ∈ 𝒞(T).

What is stated: the lemma exactly as in the paper. For a field K, a simple graph G on the
vertex set {1, …, ℓ} (here `Fin ℓ`), a separator T of G and the vertex set C of a connected
component of G ∖ T, the derivation θ_C^T of S = K[x_1, …, x_ℓ] satisfies
θ_C^T(x_i − x_j) ∈ (x_i − x_j)·S for every edge {i, j} of G, i.e. θ_C^T ∈ D(A(G)), where
A(G) = {ker(x_i − x_j) : {i, j} ∈ E(G)} is the graphic arrangement (Definition 1.1) and
D(A) = {θ ∈ Der_K(S) : θ(α_H) ∈ α_H·S for all H ∈ A}.

Conventions:
* S = `MvPolynomial (Fin ℓ) K`, x_i = `X i`; derivations are `Derivation K S S`. The derivation
  ∑_{i ∈ C} f_i·D_i is the unique derivation sending x_i to f_i for i ∈ C and to 0 otherwise,
  built with `MvPolynomial.mkDerivation` (`sepDer K T C`).
* G ∖ T (remove the vertices of T and their edges) is modelled by `removeVerts G T`, the graph
  on `Fin ℓ` keeping exactly the edges of G with both ends outside T; the vertices of T are
  isolated in it, so its connected components through vertices outside T are exactly the
  connected components of G ∖ T.
* T separates G (the paper: T separates two vertices a, b ∉ T, i.e. every a–b path of G meets T)
  is `IsSeparator G T`: there are a, b ∉ T not joined by a walk in G ∖ T.
* C ∈ 𝒞(T) is `IsComponentOf G T C`: C is the set of vertices reachable in G ∖ T from some c ∉ T.
* Membership in D(A(G)) is `InDerivationModule G θ`: (x_i − x_j) ∣ θ(x_i − x_j) for every edge
  {i, j} of G (one hyperplane ker(x_i − x_j) per edge, α_H = x_i − x_j up to a nonzero scalar).
-/

namespace OMA.S_arxiv_2504_19893

open MvPolynomial

/-- `G ∖ T` on the same vertex type: keep the edges of `G` with both endpoints outside `T`. -/
def removeVerts {ℓ : ℕ} (G : SimpleGraph (Fin ℓ)) (T : Finset (Fin ℓ)) : SimpleGraph (Fin ℓ) where
  Adj u v := G.Adj u v ∧ u ∉ T ∧ v ∉ T
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- `T` separates `G`: some two vertices outside `T` are not joined by a path avoiding `T`. -/
def IsSeparator {ℓ : ℕ} (G : SimpleGraph (Fin ℓ)) (T : Finset (Fin ℓ)) : Prop :=
  ∃ a b, a ∉ T ∧ b ∉ T ∧ ¬ (removeVerts G T).Reachable a b

/-- `C` is (the vertex set of) a connected component of `G ∖ T`. -/
def IsComponentOf {ℓ : ℕ} (G : SimpleGraph (Fin ℓ)) (T C : Finset (Fin ℓ)) : Prop :=
  ∃ c, c ∉ T ∧ ∀ v, v ∈ C ↔ (removeVerts G T).Reachable c v

/-- The separator-based derivation `θ_C^T = ∑_{i ∈ C} ∏_{t ∈ T} (x_i − x_t) · D_i`. -/
noncomputable def sepDer (K : Type) [Field K] {ℓ : ℕ} (T C : Finset (Fin ℓ)) :
    Derivation K (MvPolynomial (Fin ℓ) K) (MvPolynomial (Fin ℓ) K) :=
  mkDerivation K (fun i => if i ∈ C then ∏ t ∈ T, (X i - X t) else 0)

/-- `θ ∈ D(A(G))`: `θ(x_i − x_j) ∈ (x_i − x_j)·S` for every edge `{i, j}` of `G`. -/
def InDerivationModule (K : Type) [Field K] {ℓ : ℕ} (G : SimpleGraph (Fin ℓ))
    (θ : Derivation K (MvPolynomial (Fin ℓ) K) (MvPolynomial (Fin ℓ) K)) : Prop :=
  ∀ i j, G.Adj i j → (X i - X j : MvPolynomial (Fin ℓ) K) ∣ θ (X i - X j)

theorem main : ∀ (K : Type) [Field K] (ℓ : ℕ) (G : SimpleGraph (Fin ℓ)) (T C : Finset (Fin ℓ)),
    IsSeparator G T → IsComponentOf G T C → InDerivationModule K G (sepDer K T C) := by
  sorry

end OMA.S_arxiv_2504_19893
