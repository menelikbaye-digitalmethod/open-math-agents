import Mathlib

/-!
# Embedding a finite poset into a Boolean lattice

Source: https://mathoverflow.net/questions/322598/open-questions-about-posets
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.

We formalize the stated universal-poset construction: every finite poset embeds in the Boolean lattice of its underlying set, using principal downsets.
-/

namespace OMA.S_mo_322598

theorem main : ∀ (P : Type) [Fintype P] [PartialOrder P] [DecidableRel ((· ≤ ·) : P → P → Prop)],
    ∃ f : P → Finset P, ∀ x y, f x ⊆ f y ↔ x ≤ y := by
  sorry

end OMA.S_mo_322598