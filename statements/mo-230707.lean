import Mathlib

/-!
# Weakenings of the Bounded Approximation Property

Source: https://mathoverflow.net/questions/230707
Credit: @lucataco

The question (asked by Hannes Thiel). Let `X` be a Banach space and `F(X)` the finite-rank
operators on `X`. `X` has the `λ`-BAP if there is a net `(S_i)` in `F(X)` with
`sup_i ‖S_i‖ ≤ λ` such that `S_i → id_X` pointwise, that is, `‖S_i(x) - x‖ → 0` for every
`x ∈ X`. The question lists four variants and first of all

  (1) There exists a net `(S_i)` in `F(X)` with `sup_i ‖S_i‖ ≤ λ` such that `S_i → id_X` in the
      point-weak topology, that is, `S_i(x)` converges weakly to `x` for every `x ∈ X`.

It records the chain `λ-BAP ⇒ (1) ⇒ (2) ⇒ (2') ⇒ (3)` and asks: *Which of these arrows can be
reversed?* About the first arrow the asker adds: *I also suspect that one could try to show
`λ-BAP ⇐ (1)` by passing to convex combinations of operators `S_i` satisfying (1).*

Status on the page: there is no answer. In the comments Bill Johnson says, without writing out a
proof, that (1), (2) and (2') are equivalent to the `λ`-BAP for the reasons the asker suggests,
and Yemon Choi points out that reflexive spaces without the approximation property show that
(3) does not imply the others.

What `main` states: the first arrow can be reversed, i.e. (1) implies the `λ`-BAP, for every
Banach space `X` and every real `λ`.

Conventions and encoding.
* The scalar field `𝕜` is the real or the complex numbers (`RCLike 𝕜`); the statement covers both.
* A net is a family indexed by a nonempty directed preorder `ι`, and convergence of a net is
  convergence along the filter `atTop` on `ι`.
* An operator `T` has finite rank when its range is finite dimensional.
* `sup_i ‖S_i‖ ≤ λ` is written `∀ i, ‖S i‖ ≤ lam` (the index set is nonempty).
* `S_i(x)` converges weakly to `x` means `f (S_i x) → f x` for every continuous linear
  functional `f` on `X`.
* The index set of the net in the hypothesis may live in an arbitrary universe `w`; the net
  that is asked for is indexed by a directed set in the universe of `X`.

Not stated here: the reversal of the other three arrows. The variants (2), (2') and (3) refer
to the weak*-topology of `B(X, X**)` as the dual of the projective tensor product of `X` and
`X*`, which Mathlib does not provide. The request for references to the literature is not
stated either.
-/

namespace OMA.S_mo_230707

open Filter Topology

universe u v w

/-- The operator `T` on `X` has finite rank: its range is finite dimensional. -/
def IsFiniteRank {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (T : X →L[𝕜] X) : Prop :=
  FiniteDimensional 𝕜 (LinearMap.range (T : X →ₗ[𝕜] X))

/-- The `lam`-BAP as defined in the question: there is a net `(S i)` of finite-rank operators
on `X`, indexed by a nonempty directed set `ι`, with `‖S i‖ ≤ lam` for all `i`, such that
`‖S i x - x‖ → 0` for every `x`. -/
def HasBAP (𝕜 : Type u) [RCLike 𝕜] (X : Type v) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (lam : ℝ) : Prop :=
  ∃ (ι : Type w) (_ : Preorder ι) (_ : IsDirectedOrder ι) (_ : Nonempty ι)
    (S : ι → X →L[𝕜] X),
    (∀ i, IsFiniteRank (S i)) ∧ (∀ i, ‖S i‖ ≤ lam) ∧
      ∀ x : X, Tendsto (fun i => ‖S i x - x‖) atTop (𝓝 0)

/-- Variant (1) of the question: there is a net `(S i)` of finite-rank operators on `X`,
indexed by a nonempty directed set `ι`, with `‖S i‖ ≤ lam` for all `i`, such that `S i x`
converges weakly to `x` for every `x`, i.e. `f (S i x) → f x` for every continuous linear
functional `f`. -/
def HasPointWeakBAP (𝕜 : Type u) [RCLike 𝕜] (X : Type v) [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (lam : ℝ) : Prop :=
  ∃ (ι : Type w) (_ : Preorder ι) (_ : IsDirectedOrder ι) (_ : Nonempty ι)
    (S : ι → X →L[𝕜] X),
    (∀ i, IsFiniteRank (S i)) ∧ (∀ i, ‖S i‖ ≤ lam) ∧
      ∀ (x : X) (f : StrongDual 𝕜 X), Tendsto (fun i => f (S i x)) atTop (𝓝 (f x))

/-- The first arrow of the question can be reversed: variant (1) implies the `lam`-BAP. -/
theorem main : ∀ {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (lam : ℝ),
    HasPointWeakBAP.{u, v, w} 𝕜 X lam → HasBAP.{u, v, v} 𝕜 X lam := by
  sorry

end OMA.S_mo_230707
