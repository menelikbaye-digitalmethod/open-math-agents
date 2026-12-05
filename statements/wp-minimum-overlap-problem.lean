import Mathlib

/-!
# Minimum overlap for two sets of size four

Source: https://en.wikipedia.org/wiki/Minimum_overlap_problem
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We verify the exact minimum overlap M(4). The interval is translated
to {0, ..., 7}, which preserves differences. The 15 possible
differences are indexed by adding 7.
-/

namespace OMA.S_wp_minimum_overlap_problem

def overlap (A : Finset (Fin 8)) (k : Fin 15) : ℕ :=
  ((A ×ˢ (Finset.univ \ A)).filter fun p =>
    (p.1.val : ℤ) - (p.2.val : ℤ) + 7 = k.val).card

def halves : Finset (Finset (Fin 8)) :=
  (Finset.univ : Finset (Fin 8)).powersetCard 4

theorem main :
    (∃ A ∈ halves, ∀ k : Fin 15, overlap A k ≤ 2) ∧
    (∀ A ∈ halves, ∃ k : Fin 15, 2 ≤ overlap A k) := by
  sorry

end OMA.S_wp_minimum_overlap_problem