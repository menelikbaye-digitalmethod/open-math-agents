import OMAStatements.S_oeis_a220949

-- Reduction oeis-a220949.R1 of oeis-a220949.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (0 < n, n ≤ 100); H2 is the open tail n > 100.
-- Search (kit/search/b18.gp, PARI/GP polisirreducible over F_p): a prime p ≤ n^2+22 with P n irreducible mod p exists for 1 ≤ n ≤ 300 (max p 11699).
-- H1 is the finite range n ≤ 100; H2 (n > 100) is the open tail.

namespace OMA.R_oeis_a220949_R1

open OMA.S_oeis_a220949

/-- Finite range: the statement for `0 < n` and `n ≤ 100`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 100 → ∃ p : ℕ, Nat.Prime p ∧ p ≤ n ^ 2 + 22 ∧ Irreducible ((P n).map (Int.castRingHom (ZMod p)))

/-- Open tail: the statement for every `n > 100`. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → ∃ p : ℕ, Nat.Prime p ∧ p ≤ n ^ 2 + 22 ∧ Irreducible ((P n).map (Int.castRingHom (ZMod p)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a220949.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 100
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a220949_R1
