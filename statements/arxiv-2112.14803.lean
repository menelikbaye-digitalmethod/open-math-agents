import Mathlib

/-!
# Two non-tangent unisecants in an osculating plane

Alexander A. Davydov, Stefano Marcugini, and Fernanda Pambianco,
*Twisted cubic and orbits of lines in PG(3,q), II*, Lemma 6.1.
https://arxiv.org/abs/2112.14803

The two lines through P(0,0,0,1) with second points P(0,1,0,0) and
P(0,1,1,0) lie in its osculating plane. Both meet the twisted cubic
only at P(0,0,0,1) and differ from its tangent there.
Incidence is checked on homogeneous representatives.
-/

namespace OMA.S_arxiv_2112_14803

def line {F : Type*} [Field F] (k : F) : Set (Fin 4 → F) :=
  {x | ∃ a b : F, x = ![0, b, k * b, a]}

def tangentAtZero (F : Type*) [Field F] : Set (Fin 4 → F) :=
  {x | x 0 = 0 ∧ x 1 = 0}

theorem main : ∀ (F : Type) [Field F] [Fintype F], 5 ≤ Fintype.card F →
    ∀ k : F, k = 0 ∨ k = 1 →
      (∀ x ∈ line k, x 0 = 0) ∧
      (∀ t : F, (![t ^ 3, t ^ 2, t, 1] : Fin 4 → F) ∈ line k ↔ t = 0) ∧
      (![1, 0, 0, 0] : Fin 4 → F) ∉ line k ∧
      line k ≠ tangentAtZero F := by
  sorry

end OMA.S_arxiv_2112_14803
