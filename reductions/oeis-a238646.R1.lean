import OMAStatements.S_oeis_a238646

-- Reduction oeis-a238646.R1 of A238646.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A238646 to a finite check and a tail bound

The listed exceptions `4, 10, 12, 14, 16, 24, 36` are all at most `100`, so the statement splits
into a finite range `1 ≤ n ≤ 100` (H1, a kernel computation) and the tail claim that every
`n > 100` has at least two primes `p < n` with `squarefreeCount (n - p)` prime (H2).
-/

namespace OMA.R_oeis_a238646_R1

open OMA.S_oeis_a238646

/-- The finite range: both parts of the conjecture for `1 ≤ n ≤ 100`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 100 →
    (3 < n → 0 < a n) ∧ (a n = 1 ↔ n ∈ ([4, 10, 12, 14, 16, 24, 36] : List ℕ))

/-- The tail: every `n > 100` has `a n ≥ 2`. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 2 ≤ a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a238646.main := by
  intro h1 h2
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · by_cases hN : n ≤ 100
    · exact (h1 n (by omega) hN).1 hn
    · have := h2 n (by omega); omega
  · by_cases hN : n ≤ 100
    · exact (h1 n hn hN).2
    · have := h2 n (by omega)
      constructor
      · intro h; omega
      · intro h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        omega

end OMA.R_oeis_a238646_R1
