import Mathlib

/-!
# Orthogonal vectors anticommute in the Clifford algebra

Source: https://arxiv.org/abs/1901.01746 (Melissa Emory, On the global Gan-Gross-Prasad
conjecture for general spin groups, Lemma 2.1, label L:orth)

> Let x and y be orthogonal in V; namely B_q(x, y) = 0, where B_q is the bilinear form associated
> with q. Then in C(V), x · y = − y · x.

(In the paper, (V, q) is a quadratic space over a field F of characteristic different from 2 with
dim V = n, C(V) = T(V)/I(q) is its Clifford algebra, with v² = q(v), and the proof uses that
B_q(x, y) = 0 means q(x + y) − q(x) − q(y) = 0.)

What is stated: the lemma, for an arbitrary field F and an arbitrary F-vector space V with a
quadratic form q: if q(x + y) − q(x) − q(y) = 0 then x · y = −(y · x) in the Clifford algebra.
This is slightly more general than the paper's setting: the hypotheses char F ≠ 2 and
dim V < ∞ are not needed and not assumed.

Conventions: the quadratic form q is `QuadraticForm F V`; the associated bilinear form is
`QuadraticMap.polar q x y = q (x + y) - q x - q y` (for char F ≠ 2 it vanishes iff the paper's B_q
does, whichever normalisation of B_q is used); C(V) is Mathlib's `CliffordAlgebra q`, the quotient
of the tensor algebra by the relations v ⊗ v = q(v) · 1, and a vector v ∈ V is identified with its
image `CliffordAlgebra.ι q v`.
-/

namespace OMA.S_arxiv_1901_01746

theorem main : ∀ (F : Type) [Field F] (V : Type) [AddCommGroup V] [Module F V]
    (q : QuadraticForm F V) (x y : V), QuadraticMap.polar q x y = 0 →
    CliffordAlgebra.ι q x * CliffordAlgebra.ι q y =
      -(CliffordAlgebra.ι q y * CliffordAlgebra.ι q x) := by
  sorry

end OMA.S_arxiv_1901_01746
