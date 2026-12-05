import OMAStatements.S_oeis_a087357
import Mathlib

namespace OMA.R_oeis_a087357_R1

open OMA.S_oeis_a087357

/-- Every exponent m is eventually in the used set of some state. -/
def H1 : Prop := ∀ m : ℕ, ∃ n : ℕ, m ∈ (state n).2

/-- Every exponent in the used set at step n was produced as a k for some k below n. -/
def H2 : Prop := ∀ n m : ℕ, m ∈ (state n).2 → ∃ k, k < n ∧ a k = m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087357.main := by
  intro h1 h2 m
  obtain ⟨n, hn⟩ := h1 m
  obtain ⟨k, -, hk⟩ := h2 n m hn
  exact ⟨k, hk⟩

end OMA.R_oeis_a087357_R1
