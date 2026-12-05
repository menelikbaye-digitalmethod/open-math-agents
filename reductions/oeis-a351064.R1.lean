import OMAStatements.S_oeis_a351064

-- Reduction oeis-a351064.R1 of A351064: Minimal number of positive perfect powers, with different exponents, whose sum is n (considering only minimal possible exponents f
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A351064: finite part and open tail

The conjecture says the numbers that need exactly five perfect powers with distinct exponents are
`15, 23, 55, 62, 71`.

* `H1` (finite, provable): the claim for `0 < n ≤ 71`. A summand `b ^ e` with `b ≥ 2` has
  `2 ^ e ≤ n ≤ 71`, so `e ≤ 6`. Summands with `b = 1` contribute `1` whatever their exponent, and
  the exponents `7, 8, …` are always free. So `HasRepresentation n m` is equivalent to a bounded
  search over subsets of `{2, …, 6}`, decidable in the kernel.
* `H2` (open, a mixed-exponent Waring tail): every `n > 71` is a sum of at most four perfect
  powers with distinct exponents. Verified to `4 · 10 ^ 5` (note #454598).

`main`: `H1` covers `n ≤ 71`. For `n > 71`, `H2` gives a representation with fewer than five
summands, and `n` is not listed, so both sides of the equivalence are false.
-/

namespace OMA.R_oeis_a351064_R1

open OMA.S_oeis_a351064

/-- Finite part: the claim for `n ≤ 71`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 71 →
    ((HasRepresentation n 5 ∧ ∀ m : ℕ, m < 5 → ¬ HasRepresentation n m) ↔
      n ∈ ({15, 23, 55, 62, 71} : Finset ℕ))

/-- Open tail: every `n > 71` has a representation with at most four summands. -/
def H2 : Prop := ∀ n : ℕ, 71 < n → ∃ m : ℕ, m < 5 ∧ HasRepresentation n m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a351064.main := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 71
  · exact h1 n hn hle
  · obtain ⟨m, hm, hrep⟩ := h2 n (by omega)
    constructor
    · rintro ⟨-, hno⟩
      exact absurd hrep (hno m hm)
    · intro hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      omega

end OMA.R_oeis_a351064_R1
