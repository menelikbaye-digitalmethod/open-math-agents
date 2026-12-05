import Mathlib

/-!
# Quivers covered by chordless cycles have no parallel arrows

Ralf Schiffler and Khrystyna Serhiyenko,
*A geometric model for syzygies over 2-Calabi-Yau tilted algebras*, Proposition 3.4(1).
https://arxiv.org/abs/2106.06496

A chordless cycle is a cyclic list of distinct vertices whose full subquiver
consists of the listed cycle arrows. The proof of part (1) uses condition (Q1)
of Definition 3.3 alone: every arrow belongs to such a cycle.
-/

namespace OMA.S_arxiv_2106_06496

structure ChordlessCycle {V A : Type*} (src dst : A → V) where
  length : ℕ
  length_ge_three : 3 ≤ length
  vertex : Fin length ↪ V
  arrow : Fin length → A
  source : ∀ i, src (arrow i) = vertex i
  target : ∀ i, dst (arrow i) = vertex (finRotate length i)
  full : ∀ a, src a ∈ Set.range vertex → dst a ∈ Set.range vertex →
    a ∈ Set.range arrow

theorem main : ∀ {V A : Type*} (src dst : A → V),
    (∀ a, ∃ C : ChordlessCycle src dst, a ∈ Set.range C.arrow) →
    ∀ a b, src a = src b → dst a = dst b → a = b := by
  sorry

end OMA.S_arxiv_2106_06496
