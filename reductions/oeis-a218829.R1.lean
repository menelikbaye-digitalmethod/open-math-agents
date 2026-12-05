import OMAStatements.S_oeis_a218829

-- Reduction oeis-a218829.R1 of A218829.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A218829 to a finite check and a tail bound

The listed exceptions `3, 22, 25, 38, 101, 273` are all at most `300`, so the conjecture splits
into the finite range `2 < n ≤ 300` (H1, a kernel computation) and the tail claim that every
`n > 300` has `a n ≥ 2` (H2).
-/

namespace OMA.R_oeis_a218829_R1

open OMA.S_oeis_a218829

/-- The finite range: both parts of the conjecture for `2 < n ≤ 300`. -/
def H1 : Prop := ∀ n : ℕ, 2 < n → n ≤ 300 →
    0 < a n ∧ (a n = 1 ↔ n ∈ ({3, 22, 25, 38, 101, 273} : Finset ℕ))

/-- The tail: every `n > 300` has `a n ≥ 2`. -/
def H2 : Prop := ∀ n : ℕ, 300 < n → 2 ≤ a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a218829.main := by
  intro h1 h2
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · by_cases hN : n ≤ 300
    · exact (h1 n hn hN).1
    · have := h2 n (by omega); omega
  · by_cases hN : n ≤ 300
    · exact (h1 n hn hN).2
    · have := h2 n (by omega)
      constructor
      · intro h; omega
      · intro h
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        omega

end OMA.R_oeis_a218829_R1
