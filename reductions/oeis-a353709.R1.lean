import OMAStatements.S_oeis_a353709
import Mathlib

/-! The conjecture says the sequence is a permutation of the nonnegative integers. The reduction
separates the powers of two from the other numbers: H1 says the sequence is injective and
contains every power of two, H2 says it contains every other number. -/

namespace OMA.R_oeis_a353709_R1
open OMA.S_oeis_a353709

/-- The sequence takes no value twice, and every power of two occurs in it. -/
def H1 : Prop := Function.Injective a ∧ ∀ t : ℕ, ∃ n : ℕ, a n = 2 ^ t

/-- Every number that is not a power of two occurs in the sequence. -/
def H2 : Prop := ∀ m : ℕ, (∀ t : ℕ, m ≠ 2 ^ t) → ∃ n : ℕ, a n = m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a353709.main := by
  intro h1 h2
  refine ⟨h1.1, ?_⟩
  intro m
  by_cases hc : ∀ t : ℕ, m ≠ 2 ^ t
  · exact h2 m hc
  · push_neg at hc
    obtain ⟨t, ht⟩ := hc
    obtain ⟨n, hn⟩ := h1.2 t
    exact ⟨n, by rw [hn, ht]⟩

end OMA.R_oeis_a353709_R1
