import OMAStatements.S_oeis_a276711

-- Reduction oeis-a276711.R1 of A276711: number of primes p with n = p + x^k, x >= 0, k >= 2.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a276711: a kernel-checkable initial range, and the open rest

The claim `0 < a n` says some prime `p` has `p + x ^ k = n` with `k ≥ 2`, since the set counted by
`a n` is finite (every member is at most `n`).

* `H1`: such a prime exists for `1 < n ≤ 5000`. A finite statement, proved in the Lean kernel by
  trial division.
* `H2`: the same for every `n > 5000` other than `11 ^ 6`. This is the open conjecture.
-/

namespace OMA.R_oeis_a276711_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 5000 → ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = n

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 5000 < n → n ≠ 11 ^ 6 → ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = n

lemma pos_of_exists (n : ℕ) (h : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = n) :
    0 < OMA.S_oeis_a276711.a n := by
  obtain ⟨p, x, k, hp, hk, hn⟩ := h
  unfold OMA.S_oeis_a276711.a
  have hfin : {p : ℕ | p.Prime ∧ ∃ x k : ℕ, 2 ≤ k ∧ p + x ^ k = n}.Finite :=
    (Set.finite_lt_nat (n + 1)).subset (fun q hq => by
      obtain ⟨-, y, j, -, hy⟩ := hq
      simp only [Set.mem_setOf_eq]; omega)
  exact (Set.ncard_pos hfin).mpr ⟨p, hp, x, k, hk, hn⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a276711.main := by
  intro h1 h2 n hn hne
  apply pos_of_exists
  by_cases h : n ≤ 5000
  · exact h1 n hn h
  · exact h2 n (by omega) hne

end OMA.R_oeis_a276711_R1
