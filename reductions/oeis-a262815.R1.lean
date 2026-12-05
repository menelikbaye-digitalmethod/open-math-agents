import OMAStatements.S_oeis_a262815

-- Reduction oeis-a262815.R1 of A262815: Number of ordered ways to write n as x^3 + y*(y+1)/2 + z*(3*z+1)/2, where x, y and z are nonnegative integers.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A262815: finite part and open tail

* `H1` (finite, provable): for `n ≤ 1000`, `a n > 0`, and `a n = 1` exactly for the nine listed
  values. Each unlisted `n` has two distinct representations. Each listed `n` has a unique one,
  with coordinates bounded by `x ≤ 4`, `y ≤ 14`, `z ≤ 8` for `n ≤ 117`.
* `H2` (open core): every `n > 1000` has at least two representations.

A convolution count up to `3 * 10^5` confirms the data: no zeros, `a n = 1` exactly on the listed
set, and `a n ≥ 2` beyond `117`. The OEIS entry reports verification up to `10^11`.

`main` splits at `1000`; the listed values are all at most `117`.
-/

namespace OMA.R_oeis_a262815_R1

open OMA.S_oeis_a262815

/-- Finite part: positivity and the exact exceptions up to `1000`. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 1000 →
    0 < a n ∧ (a n = 1 ↔ n ∈ ({0, 5, 12, 19, 20, 75, 83, 97, 117} : Finset ℕ))

/-- Open tail: every `n > 1000` has at least two representations. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n → 2 ≤ a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a262815.main := by
  intro h1 h2
  refine ⟨fun n => ?_, fun n => ?_⟩
  · rcases le_or_gt n 1000 with h | h
    · exact (h1 n h).1
    · have := h2 n h
      omega
  · rcases le_or_gt n 1000 with h | h
    · exact (h1 n h).2
    · have h2n := h2 n h
      constructor
      · intro h1n
        omega
      · intro hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        omega

end OMA.R_oeis_a262815_R1
