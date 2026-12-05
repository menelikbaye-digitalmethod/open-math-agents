import OMAStatements.S_oeis_a092951
import Mathlib

namespace OMA.R_oeis_a092951_R1

open OMA.S_oeis_a092951

/-- Core conjecture: some pair sum n + k(k+1) or addition sum 2n + k^2 is prime. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n →
  (∃ k, k ≤ n ∧ Nat.Prime (n + k * (k + 1))) ∨ (∃ k, 1 ≤ k ∧ k ≤ n ∧ Nat.Prime (2 * n + k ^ 2))

/-- A finset containing a prime has nonzero sup over its primes. -/
def H2 : Prop := ∀ s : Finset ℕ, (∃ p ∈ s, Nat.Prime p) → (s.filter Nat.Prime).sup id ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a092951.main := by
  intro h1 h2 n hn
  apply h2
  rcases h1 n hn with ⟨k, hk, hp⟩ | ⟨k, hk1, hk2, hp⟩
  · refine ⟨_, ?_, hp⟩
    unfold sums
    apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
  · refine ⟨_, ?_, hp⟩
    unfold sums
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hk2⟩, rfl⟩

end OMA.R_oeis_a092951_R1
