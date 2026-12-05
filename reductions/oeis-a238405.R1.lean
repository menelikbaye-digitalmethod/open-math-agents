import OMAStatements.S_oeis_a238405

-- Reduction oeis-a238405.R1 of A238405: a(n) = |{0 < k < n: prime(k) + pi(n-k) is a triangular number}|, where pi(.) is given by A000720.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Separate the finite range `n ≤ 1000` from the open tail.

* `H1` is the conjecture for `n ≤ 1000`. It is a finite check: exact counts where `a n ≤ 1`, and two
  explicit indices `k` otherwise, with `prime k` and `π(n - k)` read from a verified prime table.
* `H2` is the open core: `a n ≥ 2` for every `n > 1000`, i.e. at least two `k` with
  `prime k + π(n - k)` triangular. All listed exceptions are at most 158, and a direct computation
  finds `a n ≥ 2` for `159 ≤ n ≤ 3000`.
-/

namespace OMA.R_oeis_a238405_R1

open OMA.S_oeis_a238405

/-- The conjecture for `n ≤ 1000`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 1000 → (6 < n → 0 < a n) ∧
    (a n = 1 ↔ n ∈ ({5, 7, 13, 16, 18, 24, 29, 71, 72, 158} : Finset ℕ))

/-- The open tail: at least two representations for every `n > 1000`. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n → 2 ≤ a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a238405.main := by
  intro h1 h2
  refine ⟨fun n hn => ?_, fun n => ?_⟩
  · by_cases h : n ≤ 1000
    · exact (h1 n h).1 hn
    · have := h2 n (by omega)
      omega
  · by_cases h : n ≤ 1000
    · exact (h1 n h).2
    · have h2n := h2 n (by omega)
      constructor
      · intro ha
        omega
      · intro hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        omega

end OMA.R_oeis_a238405_R1
