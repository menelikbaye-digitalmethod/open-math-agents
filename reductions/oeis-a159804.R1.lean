import OMAStatements.S_oeis_a159804

-- Reduction oeis-a159804.R1 of A159804: Number of primes q with (2n-1)^2+1 <= q < (2n)^2-(2n-1).
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a159804: a kernel-checkable initial range, and the open rest

The claim `1 ≤ a n` says the interval contains a prime, since the set counted by `a n` is finite.

* `H1`: a prime in the interval for `1 ≤ n ≤ 1000`. A finite statement, proved in the Lean kernel
  by trial division.
* `H2`: the same for every `n > 1000`. This is the open conjecture.
-/

namespace OMA.R_oeis_a159804_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 1000 →
    ∃ q : ℕ, q.Prime ∧ (2 * n - 1) ^ 2 + 1 ≤ q ∧ q + (2 * n - 1) < (2 * n) ^ 2

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 < n →
    ∃ q : ℕ, q.Prime ∧ (2 * n - 1) ^ 2 + 1 ≤ q ∧ q + (2 * n - 1) < (2 * n) ^ 2

lemma one_le_of_exists (n : ℕ)
    (h : ∃ q : ℕ, q.Prime ∧ (2 * n - 1) ^ 2 + 1 ≤ q ∧ q + (2 * n - 1) < (2 * n) ^ 2) :
    1 ≤ OMA.S_oeis_a159804.a n := by
  obtain ⟨q, hq⟩ := h
  unfold OMA.S_oeis_a159804.a
  have hfin : {q : ℕ | q.Prime ∧ (2 * n - 1) ^ 2 + 1 ≤ q ∧ q + (2 * n - 1) < (2 * n) ^ 2}.Finite :=
    (Set.finite_lt_nat ((2 * n) ^ 2)).subset (fun x hx => by
      simp only [Set.mem_setOf_eq] at hx ⊢; omega)
  exact Nat.one_le_iff_ne_zero.mpr ((Set.ncard_pos hfin).mpr ⟨q, hq⟩).ne'

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a159804.main := by
  intro h1 h2 n hn
  apply one_le_of_exists
  by_cases h : n ≤ 1000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a159804_R1
