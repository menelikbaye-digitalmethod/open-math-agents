import OMAStatements.S_oeis_a195378

-- Reduction oeis-a195378.R1 of A195378 (n with pandigital Fibonacci number F(n)).
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 (finite): exactly 154 indices n < 286 are terms (OEIS data). H2 (finite): F(n) is pandigital for
-- 285 < n ≤ 5000. H3 is the open tail n > 5000. The formula conjunct follows from H1 and the first conjunct.

namespace OMA.R_oeis_a195378_R1

open OMA.S_oeis_a195378

open Classical in
/-- Finite count: exactly `154` terms below `286`. -/
def H1 : Prop := Nat.count IsTerm 286 = 154

/-- Finite range: `F(n)` is pandigital for `285 < n ≤ 5000`. -/
def H2 : Prop := ∀ n : ℕ, 285 < n → n ≤ 5000 → IsPandigital (Nat.fib n)

/-- Open tail: `F(n)` is pandigital for `n > 5000`. -/
def H3 : Prop := ∀ n : ℕ, 5000 < n → IsPandigital (Nat.fib n)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a195378.main := by
  classical
  intro h1 h2 h3
  have hall : ∀ n : ℕ, 285 < n → IsPandigital (Nat.fib n) := by
    intro n hn
    by_cases h : n ≤ 5000
    · exact h2 n hn h
    · exact h3 n (by omega)
  refine ⟨hall, ?_⟩
  have hc : ∀ j : ℕ, Nat.count IsTerm (286 + j) = 154 + j := by
    intro j
    induction j with
    | zero => simpa [H1] using h1
    | succ j ih =>
      have ht : IsTerm (286 + j) := hall (286 + j) (by omega)
      rw [← Nat.add_assoc, Nat.count_succ, ih]
      simp [ht]
      omega
  intro n hn
  have key := Nat.nth_count (p := IsTerm) (hall (286 + (n - 155)) (by omega))
  rw [hc] at key
  unfold a
  have e : n - 1 = 154 + (n - 155) := by omega
  rw [e, key]
  omega

end OMA.R_oeis_a195378_R1
