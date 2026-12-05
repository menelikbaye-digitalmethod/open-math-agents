import Mathlib

/-!
# Binary codes of length two

The question asks for the maximum size of a binary code whose distinct
words have Hamming distances between n/8 and n/2. This determines the
maximum in the special case n = 2: it is two.

Source: https://mathoverflow.net/questions/457497
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_457497

def distance (u v : Fin 2 → Bool) : ℕ :=
  (Finset.univ.filter fun i => u i ≠ v i).card

def valid (s : Finset (Fin 2 → Bool)) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, u ≠ v → 2 ≤ 8 * distance u v ∧ 2 * distance u v ≤ 2

theorem main : (∀ s : Finset (Fin 2 → Bool), valid s → s.card ≤ 2) ∧
    ∃ s : Finset (Fin 2 → Bool), valid s ∧ s.card = 2 := by sorry

end OMA.S_mo_457497