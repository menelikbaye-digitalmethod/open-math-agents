import Mathlib

/-!
# Edge-disjoint path-systems in infinite digraphs

Source: https://mathoverflow.net/questions/203311
Credit: @Aryan-Poonacha

Quoted ask: Let D = (V, A) be a directed graph without backward-infinite paths and let
{s_i}_{i<λ}, U ⊆ V where λ is some cardinal. Assume that for all u ∈ U there is a system of
edge-disjoint paths {P_i}_{i<λ} such that P_i goes from s_i to u and for all v ∈ V ∖ U there is a
system of edge-disjoint paths {Q_i}_{i<λ} such that Q_i goes either from s_i to v or from U to v.
Is it true that then for all v ∈ V there is a system of edge-disjoint paths {P_i}_{i<λ} such that
P_i goes from s_i to v?

Left out: nothing.

Reading. An arc is an ordered pair of vertices, so `A : Set (V × V)`. The index set i < λ is a
type `I`; its order plays no role. A path may have length zero. A backward-infinite path is an
injective sequence of vertices f 0, f 1, f 2, ... with an arc from f (n + 1) to f n for every n.
A system of edge-disjoint paths from the starts b i to v is given by pairwise disjoint arc sets
R i ⊆ A such that v is reachable from b i using arcs of R i only; a walk inside R i contains a
path inside R i, so this is the same as asking for edge-disjoint paths.

Answer: yes.

I read the question page on 2026-11-29 (UTC). It had no answers and no comments. The answer and
the proof here are this submission's own, not taken from the source.
-/

namespace OMA.S_mo_203311

universe u v

/-- There are pairwise edge-disjoint paths in `A`, one from each `b i` to `x`. -/
def PathSystem {V : Type u} {I : Type v} (A : Set (V × V)) (b : I → V) (x : V) : Prop :=
  ∃ R : I → Set (V × V),
    (∀ i, R i ⊆ A) ∧
    (∀ i, Relation.ReflTransGen (fun y z => (y, z) ∈ R i) (b i) x) ∧
    (∀ i j, i ≠ j → Disjoint (R i) (R j))

theorem main :
    ∀ (V : Type u) (I : Type v) (A : Set (V × V)) (s : I → V) (U : Set V),
      (¬ ∃ f : ℕ → V, Function.Injective f ∧ ∀ n, (f (n + 1), f n) ∈ A) →
      (∀ x ∈ U, PathSystem A s x) →
      (∀ x ∉ U, ∃ b : I → V, (∀ i, b i = s i ∨ b i ∈ U) ∧ PathSystem A b x) →
      ∀ x : V, PathSystem A s x := by
  sorry

end OMA.S_mo_203311
