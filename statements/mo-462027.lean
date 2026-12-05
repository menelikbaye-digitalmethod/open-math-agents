import Mathlib

/-!
# Fundamental group of a quotient by a group action

Source: https://mathoverflow.net/questions/462027
Credit: @xor2k

The question (MathOverflow 462027) reads:
  Suppose I have a quotient X -> S by a finite abelian group G action (I have several cases,
  but in all of them the group G and the action could be written explicitly), where X,S are
  surfaces (smooth and path connected) over the complex numbers field. I also know pi_1(X),
  which is Z^4 in my case and that the covering X -> S is unramified. Is this data enough to
  compute pi_1(S)? As far as I understand, it is known from general theory of coverings, that
  there is an injection pi_1(X) -> pi_1(S), so I believe that pi_1(S) should be of the form
  pi_1(X) ⋊ G, but I do not know what can I use to prove it (if this is correct).

What is stated: the group theoretic content of the belief in the last sentence. For an
unramified (that is, free) quotient X -> S = X / G by a finite group, covering space theory
gives the short exact sequence 1 -> pi_1(X) -> pi_1(S) -> G -> 1, so pi_1(S) is a group with a
normal subgroup isomorphic to pi_1(X) = Z^4 whose quotient is isomorphic to G. The belief is
read as: every such group is isomorphic to a semidirect product Z^4 ⋊ G, for SOME action of G
on Z^4 (the weakest reading; no compatibility of the action with the given extension is
required). This is `main`.

Reading choices:
* The geometric setting (complex surfaces, fundamental groups of varieties) is replaced by the
  algebraic data it produces, the extension of G by Z^4; Mathlib has no fundamental groups of
  complex tori to compute with. The intended counterexample is geometric: X = C^2 / L' and
  S = C^2 / L for lattices L' of index 2 in L, with G = L / L' of order 2 acting on the abelian
  surface X by a translation, freely; then pi_1(S) = L is isomorphic to Z^4.
* Z^4 is `Multiplicative (Fin 4 → ℤ)`, a finite abelian group is a `CommGroup` with `Finite`,
  and N ⋊ G is Mathlib's `SemidirectProduct N G φ` for an action `φ : G →* MulAut N`.
* The first question of the post (is this data enough to compute pi_1(S)?) is not a precise
  claim and is not stated.
-/

namespace OMA.S_mo_462027

/-- Every group with a normal subgroup isomorphic to `ℤ^4` and finite abelian quotient `G` is
isomorphic to a semidirect product `ℤ^4 ⋊ G` for some action of `G`. -/
theorem main :
    ∀ (Γ : Type) [Group Γ] (N : Subgroup Γ) [N.Normal] (G : Type) [CommGroup G] [Finite G],
      Nonempty (N ≃* Multiplicative (Fin 4 → ℤ)) → Nonempty (Γ ⧸ N ≃* G) →
        ∃ φ : G →* MulAut N, Nonempty (Γ ≃* N ⋊[φ] G) := by
  sorry

end OMA.S_mo_462027
