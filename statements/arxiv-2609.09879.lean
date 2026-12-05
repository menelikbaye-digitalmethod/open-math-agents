import Mathlib

/-!
Husen and Wagner ask whether a strongly graded ring always has a lift along
an inclusion of its grading group, preserving each old homogeneous component.
Source: https://arxiv.org/abs/2609.09879, the lifting problem in Section 1.

We use additive notation for the grading groups, without assuming commutativity.
The first condition is the internal direct sum decomposition. In a unital
graded ring strongness is equivalent to expressing 1 as a finite sum of
products in degrees g and -g for each g. Multiplying this identity by an
element of degree g+h gives the usual equality of component products.
-/

namespace OMA.S_arxiv_2609_09879

structure Strong {G A : Type} [AddGroup G] [Ring A] (P : G → AddSubgroup A) : Prop where
  decompose : ∀ a : A, ∃! f : G → A,
    (Function.support f).Finite ∧ (∀ g, f g ∈ P g) ∧ ∑ᶠ g, f g = a
  one_mem : 1 ∈ P 0
  mul_mem : ∀ {g h : G} {a b : A}, a ∈ P g → b ∈ P h → a*b ∈ P (g+h)
  unit_sum : ∀ g : G, ∃ (n : ℕ) (x y : Fin n → A),
    (∀ i, x i ∈ P g ∧ y i ∈ P (-g)) ∧ ∑ i, x i*y i = 1

theorem main : ∀ (G H : Type) [AddGroup G] [AddGroup H] (j : G →+ H),
    Function.Injective j → ∀ (A : Type) [Ring A] (P : G → AddSubgroup A), Strong P →
      ∃ (B : Type) (_ : Ring B) (Q : H → AddSubgroup B) (ι : A →+* B),
        Function.Injective ι ∧ Strong Q ∧ ∀ g, (P g).map ι.toAddMonoidHom = Q (j g) := by
  sorry

end OMA.S_arxiv_2609_09879
