import Mathlib

/-!
# A single common prime translate implies arbitrarily large translates

Source: https://math.stackexchange.com/questions/4969667
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

The question asks whether the slope-one case of Dickson's conjecture can
be proved for a single common translate. We formalize the equivalence
between a universal one-translate result and unbounded translates.
Admissibility means that for each prime some translate avoids divisibility
by that prime for every offset in the family.
-/

namespace OMA.S_mse_4969667

def admissible (offsets : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ a ∈ offsets, ¬ p ∣ a+t

theorem main :
    (∀ offsets : Finset ℕ, admissible offsets → ∃ n : ℕ, ∀ a ∈ offsets, (a+n).Prime) ↔
    (∀ offsets : Finset ℕ, admissible offsets → ∀ B : ℕ,
      ∃ n > B, ∀ a ∈ offsets, (a+n).Prime) := by
  sorry

end OMA.S_mse_4969667