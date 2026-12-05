import Mathlib

namespace OMA.S_mo_257866

abbrev Players (k : ℕ) := Fin 6 × Fin k

def Perfect (k : ℕ) : Prop :=
  ∃ seat : Fin 6 → Equiv.Perm (Players k),
    ∀ (r s : Fin 6) (p q : Players k), r ≠ s →
      (seat r p).2 = (seat r q).2 → (seat s p).2 = (seat s q).2 → p = q

theorem main : ∀ k : ℕ, 7 ≤ k → k ≤ 11 → Perfect k := by
  sorry

end OMA.S_mo_257866
