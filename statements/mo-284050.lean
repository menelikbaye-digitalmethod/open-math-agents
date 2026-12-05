import Mathlib

/-!
# Isomorphic quiver representations 'after adding some zeros'

Source: https://mathoverflow.net/questions/284050
Credit: @faddat

The question: Let `Q` be a quiver, with dimension vector `d` and let `e` be another dimension
vector, such that `d_v ≤ e_v` for every vertex `v` of `Q`. If `M` is a `K`-representation of `Q`
of dimension vector `d`, it induces a representation `M~` of dimension vector `e` in the
following way: for every vertex `v`, define the corresponding vector space `M~_v` to be
`M_v ⊕ K^(e_v - d_v)`. The linear maps of `M~` are given by extending those of `M` by `0` on the
new summand.

Question: let `M` and `N` be `d`-dimensional representations. Assume that `M~ ≅ N~`. Is it true
that `M ≅ N`?

The answer is yes (this is cancellation of the semisimple summand with zero arrows), and `main`
states exactly this.

Formalization choices.
* The quiver has an arbitrary type `V` of vertices and an arbitrary type `A` of arrows, with
  source and target maps `s t : A → V` (loops and multiple arrows are allowed; no finiteness is
  assumed, the statement is true in this generality).
* `K` is an arbitrary field.
* A representation of dimension vector `d` is given on the standard spaces `K^(d v)`
  (`Fin (d v) → K`) by a family of linear maps `M a : K^(d (s a)) → K^(d (t a))`.
* `M~_v` is literally `K^(d v) × K^(e v - d v)`, and the map of `M~` along the arrow `a` is
  `(m, z) ↦ (M a m, 0)`.
* An isomorphism of representations is a family of linear equivalences, one for each vertex,
  commuting with the maps along all arrows. So the hypothesis says
  `φ (t a) (M~_a p) = N~_a (φ (s a) p)` for all arrows `a` and all `p`, and the conclusion says
  `θ (t a) (M a m) = N a (θ (s a) m)`.
-/

namespace OMA.S_mo_284050

/-- If the representations `M` and `N` (dimension vector `d`) of a quiver become isomorphic after
adding zeros up to dimension vector `e`, then `M` and `N` are isomorphic. -/
theorem main : ∀ (K : Type) [Field K] (V A : Type) (s t : A → V) (d e : V → ℕ),
    (∀ v, d v ≤ e v) →
    ∀ (M N : ∀ a : A, (Fin (d (s a)) → K) →ₗ[K] (Fin (d (t a)) → K)),
    (∃ φ : ∀ v : V, ((Fin (d v) → K) × (Fin (e v - d v) → K)) ≃ₗ[K]
          ((Fin (d v) → K) × (Fin (e v - d v) → K)),
        ∀ (a : A) (p : (Fin (d (s a)) → K) × (Fin (e (s a) - d (s a)) → K)),
          φ (t a) (M a p.1, 0) = (N a (φ (s a) p).1, 0)) →
    ∃ θ : ∀ v : V, (Fin (d v) → K) ≃ₗ[K] (Fin (d v) → K),
      ∀ (a : A) (m : Fin (d (s a)) → K), θ (t a) (M a m) = N a (θ (s a) m) := by
  sorry

end OMA.S_mo_284050
