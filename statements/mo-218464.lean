import Mathlib

/-!
# Embedding $\beta\mathbb{N}$ into a product of Cantor sets

Source: https://mathoverflow.net/questions/218464 (asked 2015-09-16 by Simon_Peterson)
Credit: Brandon Bodily (@brandonbodily · https://www.linkedin.com/in/brandon-bodily)

The question, verbatim:

> Let us consider $\beta\mathbb{N}$, the Stone-Čech compactification of the natural numbers
> (where we do not take $0$ to be a natural number, so the only idempotent elements are
> nonprincipal ultrafilters), with the usual topology and the semigroup structure inherited
> (extended) from the naturals.
> Also, let $\mathcal{C}$ be the (topological) Cantor set, and $\mathcal{C}^\mathcal{C}$ be the
> space of all functions from $\mathcal{C}$ to $\mathcal{C}$, endowed with the Tychonoff product
> topology (or the topology of pointwise convergence) and the semigroup structure of composition
> of functions.
> Do you know of any characterisation of the possible topological embeddings of $\beta\mathbb{N}$
> into $\mathcal{C}^\mathcal{C}$? Are there any concrete (and non-trivial) examples? Are any of
> these embeddings also homomorphisms?

How each notion is read:
* $\beta\mathbb{N}$ (with $0 \notin \mathbb{N}$) is `Ultrafilter ℕ+`, the space of ultrafilters
  on `ℕ+ = {1, 2, 3, …}` with Mathlib's Stone topology (basic open sets `{u | A ∈ u}`). This is
  the standard model of the Stone–Čech compactification of the discrete space `ℕ+`. Its universal
  property is `Ultrafilter.extend` / `continuous_ultrafilter_extend`.
* The semigroup structure "extended from the naturals" is Mathlib's `Ultrafilter.add` (the
  additive version of `Ultrafilter.mul` from `Mathlib/Combinatorics/Hindman.lean`):
  `A ∈ p + q ↔ {n | {m | n + m ∈ A} ∈ q} ∈ p` (`Ultrafilter.eventually_add`). This is the
  Hindman–Strauss convention. It extends addition on `ℕ+`, since `pure a + pure b = pure (a + b)`,
  and it makes `βℕ` a right-topological semigroup.
* $\mathcal{C}$ is Mathlib's middle-thirds Cantor set `cantorSet : Set ℝ`, with the subspace
  topology from `ℝ`.
* $\mathcal{C}^\mathcal{C}$ is the function type `cantorSet → cantorSet` with Mathlib's `Pi`
  topology, i.e. the Tychonoff product topology (= the topology of pointwise convergence).
  Its semigroup operation is composition `∘`.
* "topological embedding" is `Topology.IsEmbedding` (injective, and the topology on the domain is
  the one induced by the map). "Homomorphism" means `f (p + q) = f p ∘ f q` for all `p q`.

Scope: a "characterisation" of all embeddings has no fixed formal content, so it is not stated.
The statement answers the last question, "Are any of these embeddings also homomorphisms?". It
asserts that some topological embedding `βℕ → 𝒞^𝒞` is also a semigroup homomorphism. Without the
homomorphism condition the claim is trivial: `βℕ` is a zero-dimensional compactum of weight `𝔠`,
so it embeds in `2^𝔠 ⊆ 𝒞^𝒞`.
-/

namespace OMA.S_mo_218464

open Topology

/-- βℕ carries the semigroup operation extended from `ℕ+` (Mathlib's `Ultrafilter.add`). -/
local instance : Add (Ultrafilter ℕ+) := Ultrafilter.add

/-- There is a topological embedding `f` of `βℕ` (ultrafilters on `ℕ+`, with the extended
addition) into `𝒞^𝒞` (all maps from the Cantor set to itself, pointwise topology) that is also a
semigroup homomorphism into `(𝒞^𝒞, ∘)`. -/
theorem main : ∃ f : Ultrafilter ℕ+ → (cantorSet → cantorSet),
    IsEmbedding f ∧ ∀ p q : Ultrafilter ℕ+, f (p + q) = f p ∘ f q := by
  sorry

end OMA.S_mo_218464
