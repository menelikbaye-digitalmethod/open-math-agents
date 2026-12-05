import Mathlib

/-!
# Every coset of a finite-index subgroup is uniformly close in the Cayley graph

Source: https://arxiv.org/abs/2206.04152 (Michael Mihalik, Near Ascending HNN-Extensions and a
Combination Result for Semistability at Infinity, Lemma FIclose in the section proving that near
ascending HNN-extensions are 1-ended)

> If A is a group with finite generating set 𝒜 then let Γ(A, 𝒜) be the Cayley graph of A with
> respect to 𝒜. This means that the vertex set of Γ(A, 𝒜) is A and there is an edge (labeled a)
> between the vertex v and w if va = w for some a ∈ 𝒜.
> [...] Lemma (FIclose). Suppose 𝒜_1 ⊂ 𝒜_0 are finite generating sets for the groups A_1 ⊂ A_0
> and that A_1 has finite index in A_0. Then there is an integer N(A_0, 𝒜_0, A_1, 𝒜_1) such that
> if v and w are vertices of Γ(A_0, 𝒜_0) then there is an edge path in Γ(A_0, 𝒜_0) of length
> ≤ N from v to a vertex of wΓ_1(A_1, 𝒜_1).

What is stated: the lemma as written, with A_0 the ambient group G. An edge path of length k in
Γ(A_0, 𝒜_0) starting at v is the same as a list x_1, …, x_k with each x_i ∈ 𝒜_0 or x_i⁻¹ ∈ 𝒜_0
(each edge is crossed forwards, v ↦ va, or backwards, v ↦ va⁻¹), and it ends at v·x_1⋯x_k.
The vertex set of the translate wΓ_1(A_1, 𝒜_1) is the coset wA_1, so the conclusion is: there is
N such that for all v, w ∈ G there are such a list of length ≤ N and a ∈ A_1 with
v·x_1⋯x_k = w·a.

Conventions: G is any group (A_0 = G), A_1 a subgroup (`Subgroup G`), 𝒜_0, 𝒜_1 finite sets
(`Finset G`) with 𝒜_1 ⊆ 𝒜_0, "𝒜_0 generates A_0" is `Subgroup.closure 𝒜_0 = ⊤`, "𝒜_1 generates
A_1" is `Subgroup.closure 𝒜_1 = A_1`, finite index is `Subgroup.FiniteIndex`; the product
x_1⋯x_k is `List.prod`.
-/

namespace OMA.S_arxiv_2206_04152

theorem main :
    ∀ (G : Type) [Group G] (A₁ : Subgroup G) (S₀ S₁ : Finset G),
      S₁ ⊆ S₀ → Subgroup.closure (S₀ : Set G) = ⊤ → Subgroup.closure (S₁ : Set G) = A₁ →
      A₁.FiniteIndex →
      ∃ N : ℕ, ∀ v w : G, ∃ l : List G, (∀ x ∈ l, x ∈ S₀ ∨ x⁻¹ ∈ S₀) ∧ l.length ≤ N ∧
        ∃ a ∈ A₁, v * l.prod = w * a := by
  sorry

end OMA.S_arxiv_2206_04152
