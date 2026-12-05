import OMAReductions.R_JugglerConjecture_juggler_conjecture_R2

-- Reduction JugglerConjecture.juggler_conjecture.R2.H1.R1 of step JugglerConjecture.juggler_conjecture.R2.H1
-- Credit: @Oceanswave

/-!
# Elementary Bounded-Return Reduction of the Juggler Conjecture (`JugglerConjecture`)

Eliminates `Filter.Tendsto`, `Filter.atTop`, and negation from
`OMA.R_JugglerConjecture_juggler_conjecture_R2.H1`, reducing non-divergence of every positive
Juggler orbit equivalently to the pure natural-number frequent-return bound
`∀ n > 0, ∃ B, ∀ K, ∃ k ≥ K, jugglerStep^[k] n ≤ B`.
-/

namespace OMA.R_JugglerConjecture_juggler_conjecture_R2_H1_R1

open JugglerConjecture

def H1 : Prop :=
  (∀ n : ℕ, 0 < n → ∃ B : ℕ, ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ jugglerStep^[k] n ≤ B) →
  (∀ n : ℕ, 0 < n →
    ¬ Filter.Tendsto (fun k : ℕ => jugglerStep^[k] n) Filter.atTop Filter.atTop)

def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∃ B : ℕ, ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ jugglerStep^[k] n ≤ B

theorem main : H1 → H2 → OMA.R_JugglerConjecture_juggler_conjecture_R2.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_JugglerConjecture_juggler_conjecture_R2_H1_R1
