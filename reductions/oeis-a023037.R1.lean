import OMAStatements.S_oeis_a023037

-- Reduction oeis-a023037.R1 of A023037: Minimal period of Bell numbers modulo a prime p.
-- Credit: @alpofreely
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The target says that for every prime `p` the number `a(p) = 1 + p + ... + p^(p-1)` is the minimal
-- positive period of the Bell numbers mod `p`, i.e. it is a period and nothing smaller is. Those
-- two halves are independent, so we split them.

namespace OMA.R_oeis_a023037_R1

open OMA.S_oeis_a023037

/-- `a(p)` is a period of the Bell numbers modulo `p`. -/
def H1 : Prop :=
  ∀ p : ℕ, Nat.Prime p → ∀ n : ℕ, bell (n + aSeq p) ≡ bell n [MOD p]

/-- No smaller positive `d` is a period of the Bell numbers modulo `p`. -/
def H2 : Prop :=
  ∀ p : ℕ, Nat.Prime p → ∀ d : ℕ, 1 ≤ d → d < aSeq p →
    ∃ n : ℕ, ¬ (bell (n + d) ≡ bell n [MOD p])

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a023037.main :=
  fun h1 h2 p hp => ⟨h1 p hp, h2 p hp⟩

end OMA.R_oeis_a023037_R1
