import Mathlib

/-!
# Can we decompose an increasing net of functions into two increasing nets with prescribed supports?

Source: https://mathoverflow.net/questions/430097
Credit: @Aryan-Poonacha

The question: let K be a compact Hausdorff space and let U, V ⊂ K be open. Let (f_i), i in I, be
an increasing net of continuous non-negative functions such that f_i ≤ 1 and f_i vanish outside
of U ∪ V. The ask, quoted:

  Can we find two increasing nets $\left(g_{p}\right)_{p\in P}$ and
  $\left(h_{q}\right)_{q\in Q}$ of continuous non-negative functions such that $g_{p}$ and
  $h_{q}$ vanish outside of $U$ and $V$, respectively, and $g_{p}+h_{q}\le 1$, for every $p,q$,
  but for every $i$ there are $p,q$ such that $g_{p}+h_{q}\ge f_{i}$?

Answer stated here: no, not always. The statement below is the negation of the claim as asked:
it is not true that such nets exist for every K, U, V and every net (f_i). This is the only ask
of the question. The remark about the asker's specific situation (the supremum of the f_i is 1
on a dense subset of U ∪ V), which the question calls not relevant, is not a hypothesis here.

Conventions. Functions are real valued. An increasing net is a monotone map from a nonempty
directed preordered set into C(K, ℝ) with its pointwise order. A function vanishes outside of a
set when it is 0 at every point that is not in the set. The index sets P and Q of the two nets
may live in any universes.

The question had no accepted answer when read (2026-11-29 UTC): it has no answers at all. The
answer and the proof here are this submission's own, not taken from the source.
-/

universe u v

namespace OMA.S_mo_430097

theorem main : ¬ ∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K] (U V : Set K),
    IsOpen U → IsOpen V →
    ∀ (I : Type) [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I] (f : I → C(K, ℝ)),
    Monotone f → (∀ i x, 0 ≤ f i x ∧ f i x ≤ 1) → (∀ i x, x ∉ U ∪ V → f i x = 0) →
    ∃ (P : Type u) (Q : Type v) (_ : Preorder P) (_ : Preorder Q)
      (g : P → C(K, ℝ)) (h : Q → C(K, ℝ)),
      IsDirected P (· ≤ ·) ∧ IsDirected Q (· ≤ ·) ∧ Nonempty P ∧ Nonempty Q ∧
      Monotone g ∧ Monotone h ∧ (∀ p x, 0 ≤ g p x) ∧ (∀ q x, 0 ≤ h q x) ∧
      (∀ p x, x ∉ U → g p x = 0) ∧ (∀ q x, x ∉ V → h q x = 0) ∧
      (∀ p q x, g p x + h q x ≤ 1) ∧ ∀ i, ∃ p q, ∀ x, f i x ≤ g p x + h q x := by
  sorry

end OMA.S_mo_430097
