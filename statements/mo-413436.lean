import Mathlib

/-!
# Existence of Sylow subgroups

The question studies the characters of finite groups whose Sylow `p`-subgroups have order `p`. Formalized
here: the existence those groups rely on: every finite group has a Sylow `p`-subgroup for every prime `p`.

Source: https://mathoverflow.net/questions/413436
-/

namespace OMA.S_mo_413436

theorem main : ∀ (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime], Nonempty (Sylow p G) := by
  sorry

end OMA.S_mo_413436
