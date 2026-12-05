import Mathlib

/-!
# Extension of alg closed fields = limit of smooth algebras

Source: https://mathoverflow.net/questions/321764
Credit: @xor2k

The question (MathOverflow 321764) reads, in full:
  In the proof of https://stacks.math.columbia.edu/tag/0F0B, it is a claim that if $K/k$ is an
  extension of algebraically closed fields, then $K$ is a limit of smooth $k$-algebras. This is
  justified with https://stacks.math.columbia.edu/tag/07BV. However, this one is only valid if
  $K/k$ is separable. For our case this means $K=k$ so the Lemma has no content. Probably, it's
  a mistake, right?

What is stated: the claim that the asker doubts, namely that for an extension K/k of
algebraically closed fields, K is a limit of smooth k-algebras. The claim is TRUE, so the answer
to the question (is it a mistake?) is no. The asker's objection rests on reading separable as
separable algebraic; in the cited lemma a field extension is separable when every finitely
generated subextension is separably generated, and over a perfect field (in particular over an
algebraically closed field) every extension is separable in that sense.

Reading choices:
* Limit. In the cited proof the limit is a filtered colimit (a direct limit) of smooth
  k-algebras. `main` states it in the directed-union form: every finite subset E of K is
  contained in a k-subalgebra A of K that is smooth over k. This is the form in which the cited
  lemma (Stacks, tag 07BV) is proved there (its proof starts by saying that it suffices to find,
  for a finite subset E of K, a k-subalgebra of K that contains E and is smooth over k; the
  Stacks text is recalled from memory here, the site was not consulted). It gives the colimit
  statement: a smooth k-algebra is finitely generated, so two smooth k-subalgebras of K lie in
  a third one (apply `main` to the union of two finite sets of generators), every element of K
  lies in one (apply `main` to a singleton), hence the smooth k-subalgebras of K form a
  directed family with union K, and K is the filtered colimit of that family. The
  directed-union form is at least as strong as the bare existence of some filtered system of
  smooth k-algebras with colimit K.
* Smooth. `Algebra.Smooth k A` of Mathlib: A is formally smooth and finitely presented over k
  (equivalent to the definition of a smooth ring map in the Stacks project, tags 00T2 and 00TN).
  The k-algebra structure of a `Subalgebra k K` is the inherited one.
* Hypotheses. Exactly those of the sentence of the question: k and K are fields, K is a
  k-algebra (a field extension), and both are algebraically closed. No more is assumed. (The
  proof only uses that k is perfect; the hypothesis on K is not needed.)
* The page had no answers in the public data dump of April 2024; later answers and edits were
  not seen.
-/

namespace OMA.S_mo_321764

universe u v

/-- If `K/k` is an extension of algebraically closed fields, then every finite subset `E` of `K`
is contained in a `k`-subalgebra of `K` that is smooth over `k`; that is, `K` is the directed
union (a filtered colimit) of its smooth `k`-subalgebras. -/
theorem main : ∀ (k : Type u) (K : Type v) [Field k] [Field K] [Algebra k K]
    [IsAlgClosed k] [IsAlgClosed K] (E : Finset K),
    ∃ A : Subalgebra k K, (E : Set K) ⊆ (A : Set K) ∧ Algebra.Smooth k A := by
  sorry

end OMA.S_mo_321764
