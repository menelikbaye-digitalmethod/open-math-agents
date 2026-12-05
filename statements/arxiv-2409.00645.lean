import Mathlib

/-!
# The normalizer of R(G) in the automorphism group of an m-Cayley digraph

Source: https://arxiv.org/abs/2409.00645
Credit: @JeremyDevs

The abstract states: "A digraph admitting a group G of automorphisms acting semiregularly on the
vertices with exactly m orbits is called an m-Cayley digraph of G. ... We first characterize the
normalizer of G in the full automorphism group of an m-Cayley digraph of a finite group G. This
generalizes a similar result for Cayley digraph achieved by Godsil in 1981."

This file formalizes that characterization in the form of Theorem 3.1 of the paper
(N_A(R(G)) is the set of maps L_1(g_1) ... L_m(g_m) α σ with S_{iσ,jσ} = (g_j⁻¹ S_{i,j} g_i)^α).
The CI-type definitions, the analogues of Babai's criterion and the classification of mDCI- and
mPDCI-groups are not part of this statement.

Conventions:
* As in the paper, the m-Cayley digraph Cay(G, S_{i,j} : 1 ≤ i, j ≤ m) has vertex set
  G_1 ∪ ... ∪ G_m, here `Fin m × G` (the vertex x_i is `(i, x)`), and arcs (x_i, (s x)_j) for
  s ∈ S_{i,j}; so `(i, x) → (j, y)` is an arc iff `y * x⁻¹ ∈ S i j`. The digraph has no loops:
  `1 ∉ S i i`.
* R(G) is the group of right multiplications R(g) : (i, x) ↦ (i, x g), the semiregular group with
  the m orbits G_i.
* An automorphism is a permutation n of the vertices with: u → v an arc iff n u → n v an arc.
  The normalizer condition is membership in the normalizer of R(G) in the symmetric group:
  p ∈ R(G) iff n p n⁻¹ ∈ R(G), for every permutation p.
* The maps L_1(g_1) ⋯ L_m(g_m) α σ of the paper send x_i to (α(g_i)⁻¹ α(x))_{iσ}; writing
  h_i = α(g_i)⁻¹ they are the maps (i, x) ↦ (σ i, h_i α(x)), and the paper's condition
  S_{iσ,jσ} = (g_j⁻¹ S_{i,j} g_i)^α reads S_{σ i, σ j} = h_j α(S_{i,j}) h_i⁻¹.
-/

namespace OMA.S_arxiv_2409_00645

/-- The right multiplication R(g) : (i, x) ↦ (i, x g). -/
def R {G : Type*} [Group G] (m : ℕ) (g : G) : Equiv.Perm (Fin m × G) :=
  (Equiv.refl (Fin m)).prodCongr (Equiv.mulRight g)

/-- `(i, x) → (j, y)` is an arc of Cay(G, S_{i,j}) iff `y x⁻¹ ∈ S i j`. -/
def Arc {G : Type*} [Group G] {m : ℕ} (S : Fin m → Fin m → Set G) (u v : Fin m × G) : Prop :=
  v.2 * u.2⁻¹ ∈ S u.1 v.1

/-- `n` is an automorphism of the m-Cayley digraph. -/
def IsAut {G : Type*} [Group G] {m : ℕ} (S : Fin m → Fin m → Set G)
    (n : Equiv.Perm (Fin m × G)) : Prop :=
  ∀ u v, Arc S u v ↔ Arc S (n u) (n v)

/-- `n` lies in the normalizer of R(G) in the symmetric group on the vertices. -/
def Normalizes {G : Type*} [Group G] (m : ℕ) (n : Equiv.Perm (Fin m × G)) : Prop :=
  ∀ p : Equiv.Perm (Fin m × G), p ∈ Set.range (R (G := G) m) ↔ n * p * n⁻¹ ∈ Set.range (R m)

/-- The normalizer of R(G) in Aut(Cay(G, S_{i,j})) consists exactly of the maps
(i, x) ↦ (σ i, h_i α(x)) with α ∈ Aut(G), σ ∈ S_m, h_i ∈ G and S_{σ i, σ j} = h_j α(S_{i,j}) h_i⁻¹. -/
theorem main : ∀ (G : Type) [Group G] [Fintype G] (m : ℕ) (S : Fin m → Fin m → Set G),
    (∀ i, (1 : G) ∉ S i i) → ∀ n : Equiv.Perm (Fin m × G),
    (IsAut S n ∧ Normalizes m n) ↔
      ∃ α : G ≃* G, ∃ σ : Equiv.Perm (Fin m), ∃ h : Fin m → G,
        (∀ i x, n (i, x) = (σ i, h i * α x)) ∧
        ∀ i j, S (σ i) (σ j) = {t | ∃ s ∈ S i j, t = h j * α s * (h i)⁻¹} := by
  sorry

end OMA.S_arxiv_2409_00645
