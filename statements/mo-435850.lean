import Mathlib

/-!
# Identifying terms of a linear recurrence sequence using a congruence

Source: https://mathoverflow.net/questions/435850
Credit: @marcusbuffett

For an integer sequence with an integer linear recurrence of positive order and first
coefficient ±1, the question asks whether every positive Q can be detected on some nonempty
fiber of the sequence modulo a positive M. By the definition of the gcd of the differences,
this means all indices in that fiber are congruent modulo Q.
-/

namespace OMA.S_mo_435850

open scoped BigOperators

theorem main : ∀ (l : ℕ) (c : Fin l → ℤ) (a : ℕ → ℤ),
    ∀ hl : 0 < l,
    (c ⟨0, hl⟩ = 1 ∨ c ⟨0, hl⟩ = -1) →
    (∀ i : ℕ, a (i + l) = ∑ k : Fin l, c k * a (i + k)) →
    ∀ Q : ℕ, 0 < Q →
      ∃ (M : ℕ) (r : ℤ), 0 < M ∧
        (∃ i : ℕ, Int.ModEq (M : ℤ) (a i) r) ∧
        ∀ i j : ℕ, Int.ModEq (M : ℤ) (a i) r →
          Int.ModEq (M : ℤ) (a j) r → Nat.ModEq Q i j := by
  sorry

end OMA.S_mo_435850
