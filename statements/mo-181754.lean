import Mathlib

/-!
# Irreducible action of an algebraic group

Source: https://mathoverflow.net/questions/181754
Credit: @xor2k

The question (MathOverflow 181754, tags rt.representation-theory and algebraic-groups) reads in
full:
  Is the following claim true?:
  Let $G$ be an algebraic group such that $G^\circ$ is reductive. Suppose $G$ acts irreducibly on
  $V$. Is it true that $V$ is decomposed (written as direct sum) into $G^\circ$ components of equal
  dimension?

What is stated: the answer YES, in the form of Clifford's theorem for abstract groups. For a
field `k`, a group `G`, a normal subgroup `N` of `G` and an irreducible representation `ρ` of `G`
on a finite-dimensional `k`-vector space `V`, the space `V` is the internal direct sum of finitely
many `N`-stable subspaces `W 0, ..., W (n-1)`, each of which is an irreducible representation of
`N`, and all of which have the same dimension over `k`.

Change of setting (the main reading choice). Mathlib has no algebraic groups, so the claim is
stated for abstract groups, which is more general. In the classical language of the subject an
algebraic group `G` over an algebraically closed field `K` is a variety identified with its group
of `K`-points, a representation is a homomorphism of algebraic groups from `G` to `GL(V)` with `V`
finite-dimensional over `K`, and `G` acts irreducibly when no subspace other than `0` and `V` is
stable under `G`. The identity component `G^∘` is a normal subgroup of `G` (of finite index), and
the subrepresentations of `V` for `G^∘` are the subspaces stable under the group `G^∘`. Hence the
claim of the question is the case `k := K`, `G :=` the group of points of `G`, `N :=` the group of
points of `G^∘` of the statement below. Compared with the question the statement drops three
hypotheses that the proof does not need: that the group and the action are algebraic, that `N`
is reductive, and that `N` has finite index (only normality of `N` in `G` and the finite dimension
of `V` are used). The scheme-theoretic setting over a field that is not algebraically closed,
where irreducibility refers to subcomodules and not to subspaces stable under the rational points,
is not an instance of the statement and is not covered.

Other reading choices:
* `G^∘ components` is read as the irreducible summands of the restriction of `V` to `G^∘`. The
  other possible reading, the isotypic components of that restriction, is not stated (they also
  have equal dimension, because `G` permutes them transitively).
* `is decomposed into components of equal dimension` is stated as the existence of one such
  decomposition. The existence of a decomposition into irreducible summands is part of the
  statement (it is not assumed from reductivity). By the theorem of Jordan and Hoelder the
  dimensions of the summands do not depend on the decomposition; this is not formalized.
* The dimension is `Module.finrank k`, the dimension as a `k`-vector space. `V` is assumed
  finite-dimensional, as it is for a representation of an algebraic group; no assumption is made
  on the field (any characteristic, not necessarily algebraically closed).

Lean conventions:
* `ρ.IsIrreducible` is Mathlib's notion: the lattice of subrepresentations of `ρ` has exactly the
  two elements `⊥` and `⊤`, in particular `V` is not zero.
* `ρ.comp N.subtype` is the restriction of `ρ` to `N`, a representation of the group `N` on `V`;
  a `Subrepresentation` of it is a `k`-subspace of `V` stable under all elements of `N`, and
  `(W i).toRepresentation` is the representation of `N` on that subspace.
* `DirectSum.IsInternal` says that `V` is the internal direct sum of the subspaces `W i`: every
  vector is in a unique way a sum of vectors of the `W i`.

Where it is settled: the page (data dump of April 2024, later answers and edits were not seen) has
one answer, with score 0 and not accepted, which says that the answer is yes by Clifford's theorem
for a group acting irreducibly on a finite-dimensional space and a normal subgroup of finite
index, and points to the proof on Wikipedia and in the comments; it contains no proof itself.
-/

namespace OMA.S_mo_181754

universe u v w

/-- Clifford's theorem: the restriction of a finite-dimensional irreducible representation `ρ` of
a group `G` to a normal subgroup `N` is a direct sum of irreducible representations of `N` that
all have the same dimension. -/
theorem main :
    ∀ (k : Type u) [Field k] (G : Type v) [Group G] (N : Subgroup G) [N.Normal]
      (V : Type w) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (ρ : Representation k G V), ρ.IsIrreducible →
      ∃ (n : ℕ) (W : Fin n → Subrepresentation (ρ.comp N.subtype)),
        DirectSum.IsInternal (fun i => (W i).toSubmodule) ∧
        (∀ i, (W i).toRepresentation.IsIrreducible) ∧
        ∀ i j, Module.finrank k (W i).toSubmodule = Module.finrank k (W j).toSubmodule := by
  sorry

end OMA.S_mo_181754
