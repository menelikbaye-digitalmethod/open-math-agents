import OMAStatements.S_oeis_a014085

-- Reduction oeis-a014085.R1 of A014085 (Legendre's conjecture): Number of primes between n^2 and (n+1)^2.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a014085: a kernel-checkable initial range, and the open rest

`0 < a n` says some prime lies strictly between `n ^ 2` and `(n + 1) ^ 2`.

* `H1`: such a prime exists for `1 ≤ n ≤ 1000`. A finite statement, proved in the Lean kernel by
  trial division.
* `H2`: the same for every `n > 1000`. This is the open conjecture (Legendre).
-/

namespace OMA.R_oeis_a014085_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 1000 → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 < n → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

lemma pos_of_exists (n : ℕ) (h : ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2) :
    0 < OMA.S_oeis_a014085.a n := by
  obtain ⟨p, hp, h1, h2⟩ := h
  unfold OMA.S_oeis_a014085.a
  exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨h1, h2⟩, hp⟩⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a014085.main := by
  intro h1 h2 n hn
  apply pos_of_exists
  by_cases h : n ≤ 1000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a014085_R1
