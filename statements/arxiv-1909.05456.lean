import Mathlib

/-!
# Fixed-point ratios do not decrease when passing to a block system

Source: https://arxiv.org/abs/1909.05456 (Primož Potočnik, Pablo Spiga, On the number of fixed
points of automorphisms of vertex-transitive graphs of bounded valency, Lemma 1.16
(label lem:quofix), subsection Miscellanea)

> Let $G$ be a group acting transitively on the set $\Omega$ and let $\Sigma$ be a $G$-invariant
> partition of $\Omega$. For $g\in G$, let $g^\Sigma$ be the permutation of $\Sigma$ induced by
> $g$. Then
> $$\fpr_{\Omega}(g) \le \fpr_{\Sigma}(g^\Sigma).$$

Here, for a permutation g of a finite set Ω, the paper defines Fix_Ω(g) = {ω ∈ Ω | ω^g = ω} and
the fixed-point ratio fpr_Ω(g) = |Fix_Ω(g)| / |Ω|.

What is stated: the displayed inequality (the first sentence of the lemma's conclusion), for
every group G acting transitively on a finite set Ω, every G-invariant partition Σ of Ω and every
g ∈ G. The lemma's second sentence ("In particular, if N is a normal subgroup of G, then
fpr_Ω(g) ≤ fpr_{Ω/N}(Ng)") is not stated here.

Conventions: the action is a `MulAction G Ω` (a left action; the paper writes ω^g, which does not
affect fixed points or blocks), transitivity is `MulAction.IsPretransitive G Ω`, Ω is finite
(`Fintype Ω`, as fixed-point ratios are only defined for finite sets in the paper). The partition
Σ is a `Finpartition` of `Finset.univ`: its parts are nonempty, pairwise disjoint and cover Ω.
G-invariance means that every g ∈ G maps every part B onto a part (`B.image (g • ·)`), and g^Σ
fixes the part B exactly when `B.image (g • ·) = B`. Both ratios are computed in ℚ.
-/

namespace OMA.S_arxiv_1909_05456

theorem main :
    ∀ (G Ω : Type) [Group G] [MulAction G Ω] [Fintype Ω] [DecidableEq Ω],
      MulAction.IsPretransitive G Ω →
      ∀ (P : Finpartition (Finset.univ : Finset Ω)),
        (∀ g : G, ∀ B ∈ P.parts, B.image (fun x => g • x) ∈ P.parts) →
        ∀ g : G,
          ((Finset.univ.filter (fun x : Ω => g • x = x)).card : ℚ) / Fintype.card Ω ≤
            ((P.parts.filter (fun B => B.image (fun x => g • x) = B)).card : ℚ) /
              P.parts.card := by
  sorry

end OMA.S_arxiv_1909_05456
