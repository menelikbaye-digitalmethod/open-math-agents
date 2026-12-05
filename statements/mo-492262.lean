import Mathlib

/-!
# Separation in perfect compactifications

Source: https://mathoverflow.net/questions/492262 (Allotrios, 7 May 2025)
Credit: @sobrien032

Question (MathOverflow 492262). "Why $U',V'$ are open? According to LEMMA 7 the sets $U',V'$ correspond actually to $(cl_{βX}U \setminus cl_{βΧ} C), (cl_{βX}V\setminus cl_{βΧ} C)$. Can we prove that these are open? (It suffices of course to be closed.)"

`main` states that both displayed closure differences are open in the Stone–Čech
compactification.

Conventions:
* `X` is Tychonoff (`T35Space`), the usual setting in which `stoneCechUnit`
  identifies `X` with a dense subspace of its compact Hausdorff compactification
  `StoneCech X`. Each closure is taken there after mapping the set by `stoneCechUnit`.
* `C` is closed and `U`, `V` are the disjoint open pieces of its complement in
  the question, with `A ⊆ U` and `B ⊆ V`. The open pieces themselves are disjoint
  neighborhoods, as required by the stated separation convention. Inclusions
  allow equality and the sets may be empty.
* Openness is in the whole compactification. The parenthetical about closedness
  refers to relative closedness in the complement of the closure of `C`, where
  each piece is the complement of the other. It describes a way to prove openness.
  Proposition 38 and its compactification `Y` give the context for the step asked about.
* KP Hart's answer (https://mathoverflow.net/a/492940) identifies a piece as the
  complement of the closure of the union of `C` and the opposite piece in `X`.
-/

namespace OMA.S_mo_492262

open Set

theorem main : ∀ (X : Type*) [TopologicalSpace X] [T35Space X] (A B C U V : Set X),
    IsClosed C → IsOpen U → IsOpen V → Disjoint U V → Cᶜ = U ∪ V →
    A ⊆ U → B ⊆ V →
    IsOpen (closure (stoneCechUnit '' U) \ closure (stoneCechUnit '' C)) ∧
      IsOpen (closure (stoneCechUnit '' V) \ closure (stoneCechUnit '' C)) := by
  sorry

end OMA.S_mo_492262
