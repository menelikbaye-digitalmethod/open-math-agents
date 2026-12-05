import OMAStatements.S_oeis_a351692

-- Reduction oeis-a351692.R1 of A351692: a(n) is the least number k such that 1 <= k < n and prime(n) + 2*prime(n-k) and prime(n) + 2*prime(n+k) are both prime, or 0 if th
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A351692: finite part and open tail

* `H1` (finite, provable by computation): for `n ≤ 200`, `a(n) = 0` exactly for the 17 listed
  values. This needs `prime(i)` for `i ≤ 400` (at most `2741`, via `Nat.nth_count`) and primality
  below `6705`. The least witness `k` for `n ≤ 200` is at most `128`.
* `H2` (open core, see note #637893): every `n > 200` has a witness `k`, i.e. some `k < n` with
  `prime(n) + 2 prime(n-k)` and `prime(n) + 2 prime(n+k)` both prime.

A check up to `n = 5000` finds exactly the 17 listed zeros. `main` is set extensionality with a
split at `200`; the listed values are all at most `127`.
-/

namespace OMA.R_oeis_a351692_R1

open OMA.S_oeis_a351692

/-- Finite part: the zeros up to `200` are exactly the listed ones. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 200 →
    ((1 ≤ n ∧ ¬ ∃ k, IsWitness n k) ↔
      n ∈ ({1, 5, 7, 14, 16, 17, 18, 19, 33, 34, 43, 54, 77, 78, 80, 101, 127} : Set ℕ))

/-- Open tail: every `n > 200` has a witness. -/
def H2 : Prop := ∀ n : ℕ, 200 < n → ∃ k, IsWitness n k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a351692.main := by
  intro h1 h2
  ext n
  show (1 ≤ n ∧ ¬ ∃ k, IsWitness n k) ↔
    n ∈ ({1, 5, 7, 14, 16, 17, 18, 19, 33, 34, 43, 54, 77, 78, 80, 101, 127} : Set ℕ)
  rcases le_or_gt n 200 with h | h
  · exact h1 n h
  · constructor
    · rintro ⟨_, hno⟩
      exact absurd (h2 n h) hno
    · intro hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      omega

end OMA.R_oeis_a351692_R1
