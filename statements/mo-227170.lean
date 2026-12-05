import Mathlib

/-!
# Construct a specific base for Fine uniformities in the diagonal (Entourages) case

Source: https://mathoverflow.net/questions/227170
Credit: @xor2k

The question (MathOverflow 227170) reads:
  To construct Fine uniformities, Let the family {V_i : i in I} of all compatible uniformities on
  X and generates the initial uniformity U w.r.t. id_i : X -> (X, V_i) on X.
  [...]
  Exercise 36H. from Willard, General Topology says that,
  The fine uniformity D_F on a uniformizable space is the uniformity having for a base beta, the
  open sets D ⊃ Δ such that for some sequence D_1, D_2, ... of open sets containing Δ,
  D_n ∘ D_n ⊂ D_{n-1} for all n and D_1 = D.
  Is U and D_F exactly the same uniformity on a uniformizable space X? If the answer is yes, then
  how we can construct a base beta for U ?

What is stated: the answer YES to the first question, in the form that Willard's family beta is a
base of the uniformity U: a set s of pairs is an entourage of U exactly when it contains some
member of beta. This also shows that beta is a base of a uniformity at all and answers the second
question (beta itself is a base of U); the second question is not stated separately.

Conventions and reading choices:
* A uniformizable space is a topological space `X` whose topology is induced by some uniform
  structure on `X` (hypothesis of `main`). A uniformity is compatible with the topology when its
  induced topology is the given one.
* `U` is the initial uniformity of the identity maps `id : X → (X, V_i)` over all compatible
  uniformities `V_i`; in Mathlib, where a smaller uniform structure is a finer one, this is the
  infimum of the uniform structures `UniformSpace.comap id V_i` (`fineUniformity`).
* `Δ` is the diagonal `SetRel.id`, `∘` is composition of relations `SetRel.comp`, `⊃` and `⊂` are
  read as non-strict inclusions, and open means open in the product topology of `X × X`.
* The sequence `D_1, D_2, ...` is indexed from `0` in Lean: `Ds 0 = D` and
  `Ds (n + 1) ∘ Ds (n + 1) ⊆ Ds n` for all `n`.
* The uniformity having beta for a base: its entourages are the sets containing a member of beta.

The dump of the page (April 2024) has one answer (score 1), which shows that the infimum of all
compatible uniformities is again compatible with the topology; it does not discuss beta.
-/

universe u

namespace OMA.S_mo_227170

open Filter Topology

/-- The uniformity `U` of the question: the initial uniformity on `X` with respect to the
identity maps `id_i : X → (X, V_i)`, where `V_i` runs over all uniformities on `X` compatible
with the topology of `X`. -/
abbrev fineUniformity (X : Type u) [t : TopologicalSpace X] : UniformSpace X :=
  ⨅ v : {v : UniformSpace X // v.toTopologicalSpace = t}, UniformSpace.comap id v.1

/-- Willard's family beta: the open sets `D ⊇ Δ` for which there is a sequence `D_1, D_2, ...` of
open sets containing the diagonal with `D_1 = D` and `D_n ∘ D_n ⊆ D_{n-1}` for all `n`
(indexed from `0`: `Ds 0 = D` and `Ds (n + 1) ∘ Ds (n + 1) ⊆ Ds n`). -/
def willardBase (X : Type u) [TopologicalSpace X] : Set (SetRel X X) :=
  {D | IsOpen D ∧ SetRel.id ⊆ D ∧ ∃ Ds : ℕ → SetRel X X, Ds 0 = D ∧
    (∀ n, IsOpen (Ds n) ∧ SetRel.id ⊆ Ds n) ∧ ∀ n, SetRel.comp (Ds (n + 1)) (Ds (n + 1)) ⊆ Ds n}

/-- On every uniformizable space, Willard's family beta is a base of the uniformity `U`, so the
uniformity `D_F` with base beta is exactly `U`. -/
theorem main : ∀ (X : Type u) [TopologicalSpace X],
    (∃ v : UniformSpace X, v.toTopologicalSpace = ‹TopologicalSpace X›) →
    ∀ s : SetRel X X, s ∈ (fineUniformity X).uniformity ↔ ∃ D ∈ willardBase X, D ⊆ s := by
  sorry

end OMA.S_mo_227170
