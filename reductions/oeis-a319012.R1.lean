import OMAStatements.S_oeis_a319012

-- Reduction oeis-a319012.R1 of A319012: a(n) = Sum_{i=1..n} prime(n*(i - 1) + i).
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a319012: the range n <= 16, and the open tail

The target says `a n` is a perfect square exactly for `n = 2, 3` (`a 2 = 9`, `a 3 = 36`). This splits it at `n = 16`.

* `H1` (finite, provable): for `1 ≤ n ≤ 16`, `a n` is a square iff `n = 2` or `n = 3`. The values are
  `2, 9, 36, 99, 224, 407, 724, 1129, 1700, 2451, 3382, 4543, 5986, 7661, 9724, 12041`. They only need
  `Nat.nth Nat.Prime` at 96 indices up to `255` (primes up to `1619`), and non-squares are bracketed between
  consecutive squares.
* `H2` (the open tail): no `a n` with `n > 16` is a square. There is no structural reason; my own search found no
  further square for `n ≤ 1015`.

`main` combines them.
-/

namespace OMA.R_oeis_a319012_R1

/-- For `1 ≤ n ≤ 16`, `a n` is a square exactly at `n = 2, 3`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 16 → (IsSquare (OMA.S_oeis_a319012.a n) ↔ n = 2 ∨ n = 3)

/-- No `a n` with `n > 16` is a square. -/
def H2 : Prop := ∀ n : ℕ, 16 < n → ¬ IsSquare (OMA.S_oeis_a319012.a n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a319012.main := by
  intro h1 h2
  ext n
  constructor
  · rintro ⟨hn1, hsq⟩
    have h : n = 2 ∨ n = 3 := by
      by_cases hle : n ≤ 16
      · exact (h1 n hn1 hle).1 hsq
      · exact absurd hsq (h2 n (by omega))
    rcases h with rfl | rfl
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ rfl
  · intro hn
    have h : n = 2 ∨ n = 3 := by
      rcases hn with h | h
      · exact Or.inl h
      · exact Or.inr h
    have hb : 1 ≤ n ∧ n ≤ 16 := by omega
    exact ⟨hb.1, (h1 n hb.1 hb.2).2 h⟩

end OMA.R_oeis_a319012_R1
