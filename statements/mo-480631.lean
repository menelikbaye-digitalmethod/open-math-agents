import Mathlib

/-!
# Maximum order of a finite group with a short presentation

Source: https://mathoverflow.net/questions/480631
Credit: @lozeio (Codex)

The author accepts the sum of the relators' word lengths as the length of a
presentation in comment 1252617. Relators are written as signed words. Free
reduction can only shorten a spelling, so allowing unreduced words gives the
same set of groups admitting a presentation under a given bound.
-/

namespace OMA.S_mo_480631

def orders (n : ℕ) : Set ℕ :=
  {d | ∃ (k : ℕ) (R : List (List (Fin k × Bool))),
    (R.map List.length).sum ≤ n ∧
    let G := PresentedGroup (FreeGroup.mk '' {r | r ∈ R})
    Finite G ∧ Nat.card G = d}

theorem main : ∃ f : ℕ → ℕ, Computable f ∧
    ∀ n : ℕ, IsGreatest (orders n) (f n) := by
  sorry

end OMA.S_mo_480631
