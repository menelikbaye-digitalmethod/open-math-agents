import Mathlib

/-!
# Studying finite groups with Euclidean geometry?

Source: https://mathoverflow.net/questions/362406 (user6671, 7 June 2020)
Credit: @sobrien032

Question (MathOverflow 362406, user6671, 2020). By Cayley's theorem every finite group `G` is a
subgroup of the symmetric group, so each element of `G` can be seen as a permutation `π`. For each
`π ∈ G` put `X(π) := {(π(i), π(j)) | 1 ≤ i < j ≤ |G|}`. The Jaccard similarity is
`J(π, π') := |X(π) ∩ X(π')| / |X(π) ∪ X(π')|`. The edit of the question asks:

> Here is a more concrete question:
> Is for all `g, h, x ∈ G`: `J(g,h) = J(gx,hx) = J(xg,xh)` ?

`main` states the affirmative answer. For every finite group `G`, every numbering of its elements,
and all `g, h, x ∈ G`, it claims `J(g,h) = J(gx,hx)` and `J(gx,hx) = J(xg,xh)`.

Definitions and conventions:
* Numbering. Reading `g ∈ G` as a permutation of `{1, …, |G|}` requires a numbering of the
  elements of `G`. The question fixes none: in its words, its matrix `M` is ordered somehow by an
  ordering of `G`, and its Sage code uses the order in which Sage lists the group. The numbering
  is therefore a universally quantified bijection `e : Fin (Nat.card G) ≃ G`. The labels are
  `0, …, |G| - 1` instead of `1, …, |G|`. Only the order `i < j` of the labels enters `X`, so the
  shift changes nothing.
* Cayley embedding. In Cayley's theorem `g` acts by left multiplication, and so does the question's
  Sage code: the permutation of `g` is row `g` of the operation table. The asker confirms in a
  comment that the construction is the Cayley embedding. Through the numbering, `g` becomes the
  permutation `cayleyPerm e g : i ↦ e⁻¹ (g * e i)` of `Fin (Nat.card G)`. Embedding by right
  multiplication instead gives an equivalent statement, because the numbering is arbitrary.
  Composing `e` with inversion turns right multiplication by `g` into left multiplication by
  `g⁻¹`, and the claim is unchanged when `g, h, x` are replaced by their inverses.
* `X π` is the finite set of ordered pairs `(π i, π j)` over all labels `i < j`. The pairs are
  ordered, as in the question and its Sage code. `J π π'` is the quotient of the two cardinalities,
  computed in `ℝ`. The question's similarities are real valued and its Sage code computes in `ℚ`;
  both give the same equalities. `J(g,h)` is `J (cayleyPerm e g) (cayleyPerm e h)`.
* Degenerate case. If `|G| ≥ 2`, each `X π` has `|G|(|G| - 1)/2 ≥ 1` elements, so no denominator is
  zero. For the one-element group every set is empty, and Lean evaluates `0 / 0` to `0`. The three
  values agree there under any convention, so the claim is not affected.
* The chain `J(g,h) = J(gx,hx) = J(xg,xh)` is the conjunction of its two equalities, for all `g`,
  `h`, `x` in `G`. `G` ranges over groups in `Type`. Every finite group is isomorphic to one of
  these.

Not stated:
* The main question asks whether one can gain any insight for finite groups from the Euclidean
  geometry of the embedded vectors `φ(g)`. It asks for insight and is not a precise claim.
* The surrounding assertions are background, asserted by the asker rather than asked: that `J` is a
  positive definite kernel and a similarity, the distance `d`, that `M` is the Gram matrix of
  linearly independent vectors, and the volume `vol(G)`.
-/

namespace OMA.S_mo_362406

/-- Cayley's embedding read through a numbering `e : Fin n ≃ G` of the elements of `G`: the
element `g` permutes the labels by left multiplication, `i ↦ e⁻¹ (g * e i)`. -/
def cayleyPerm {G : Type} [Group G] {n : ℕ} (e : Fin n ≃ G) (g : G) : Equiv.Perm (Fin n) where
  toFun i := e.symm (g * e i)
  invFun i := e.symm (g⁻¹ * e i)
  left_inv i := by simp
  right_inv i := by simp

/-- `X(π) = {(π(i), π(j)) | i < j}`, a finite set of ordered pairs of labels. -/
def X {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image (fun p => (π p.1, π p.2))

/-- The Jaccard similarity `J(π, π') = |X(π) ∩ X(π')| / |X(π) ∪ X(π')|`, a real number. -/
noncomputable def J {n : ℕ} (π π' : Equiv.Perm (Fin n)) : ℝ :=
  ((X π ∩ X π').card : ℝ) / ((X π ∪ X π').card : ℝ)

/-- For every finite group `G`, every numbering `e` of its elements and all `g h x : G`:
`J(g,h) = J(gx,hx) = J(xg,xh)`. -/
theorem main : ∀ (G : Type) [Group G] [Finite G] (e : Fin (Nat.card G) ≃ G) (g h x : G),
    J (cayleyPerm e g) (cayleyPerm e h) = J (cayleyPerm e (g * x)) (cayleyPerm e (h * x)) ∧
      J (cayleyPerm e (g * x)) (cayleyPerm e (h * x)) =
        J (cayleyPerm e (x * g)) (cayleyPerm e (x * h)) := by
  sorry

end OMA.S_mo_362406
