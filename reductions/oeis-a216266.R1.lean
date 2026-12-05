import OMAStatements.S_oeis_a216266

-- Reduction oeis-a216266.R1 of A216266: Number of primes between n^3 and n^3 + n (inclusive).
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a216266: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `23 < n ≤ 300`. A finite statement, proved in the Lean kernel
  by trial division.
* `H2`: the same for every `n > 300`. This is the open conjecture.
-/

namespace OMA.R_oeis_a216266_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 23 < n → n ≤ 300 →
    ∃ p : ℕ, p.Prime ∧ n ^ 3 ≤ p ∧ p ≤ n ^ 3 + n

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n →
    ∃ p : ℕ, p.Prime ∧ n ^ 3 ≤ p ∧ p ≤ n ^ 3 + n

lemma pos_of_exists (n : ℕ) (h : ∃ p : ℕ, p.Prime ∧ n ^ 3 ≤ p ∧ p ≤ n ^ 3 + n) :
    0 < OMA.S_oeis_a216266.a n := by
  obtain ⟨p, hp, h1, h2⟩ := h
  unfold OMA.S_oeis_a216266.a
  apply Finset.card_pos.mpr
  exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, hp⟩⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a216266.main := by
  intro h1 h2 n hn
  apply pos_of_exists
  by_cases h : n ≤ 300
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a216266_R1
