import FormalConjectures.Mathoverflow.«434111»

/-! Reduction of the restricted prime-number asymptotic into upper and lower normalized envelopes.
The upper envelope is the sieve/enumerative side, while the lower envelope is the correlation or
constructive side; the main proof only applies the squeeze theorem. -/

namespace OMA.R_MathOverflow434111_restricted_prime_number_theorem_R1

open Filter Asymptotics MathOverflow434111
open scoped Topology

/-- A normalized upper envelope for the restricted prime count, asymptotic to one. -/
def H1 : Prop :=
  ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 1) ∧
    ∀ᶠ n : ℕ in atTop,
      (piRestricted n : ℝ) / ((n : ℝ) / (2 * Real.log n)) ≤ u n

/-- A normalized lower envelope for the restricted prime count, asymptotic to one. -/
def H2 : Prop :=
  ∃ l : ℕ → ℝ, Tendsto l atTop (𝓝 1) ∧
    ∀ᶠ n : ℕ in atTop,
      l n ≤ (piRestricted n : ℝ) / ((n : ℝ) / (2 * Real.log n))

theorem main : H1 → H2 → type_of% @MathOverflow434111.restricted_prime_number_theorem := by
  intro hupper hlower
  obtain ⟨u, huT, hu⟩ := hupper
  obtain ⟨l, hlT, hl⟩ := hlower
  refine isEquivalent_of_tendsto_one (u := fun n : ℕ ↦ (piRestricted n : ℝ))
    (v := fun n : ℕ ↦ (n : ℝ) / (2 * Real.log n)) ?_
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlT huT hl hu

end OMA.R_MathOverflow434111_restricted_prime_number_theorem_R1
