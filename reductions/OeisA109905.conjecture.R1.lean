import FormalConjectures.OEIS.«109905»

/-!
# Reduction of OeisA109905.conjecture

Separates the existence of `n > 54` with no prime of the form `k * (n - k) + 1` (`H1`)
from the elementary `Finset.sup` reduction showing `OeisA109905.a n = 0` (`H2`).
-/

-- Reduction OeisA109905.conjecture.R1
-- Credit: @UCHAkerman

namespace OMA.R_OeisA109905_conjecture_R1

def H1 : Prop :=
  ∃ n : ℕ, 54 < n ∧ ∀ k ∈ Finset.Icc 1 (n / 2), ¬ Nat.Prime (k * (n - k) + 1)

def H2 : Prop :=
  ∀ n : ℕ, 54 < n →
    (∀ k ∈ Finset.Icc 1 (n / 2), ¬ Nat.Prime (k * (n - k) + 1)) →
    0 < n ∧ OeisA109905.a n = 0 ∧ n ∉ ({1, 6, 30, 54} : Finset ℕ)

theorem main : H1 → H2 → type_of% @OeisA109905.conjecture := by
  rintro ⟨n, hn54, hno⟩ h2
  exact ⟨n, h2 n hn54 hno⟩

end OMA.R_OeisA109905_conjecture_R1
