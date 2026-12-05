import OMAReductions.R_OeisA5258_conjecture_R1

-- Credit: @vikrant1998
-- Separate degrees admitting a prime-power Eisenstein argument.

namespace OMA.R_OeisA5258_conjecture_R1_H2_R1

/-- Prime-power degrees where Eisenstein applies to a reversal or a shift. -/
def H1 : Prop :=
  ∀ p r : ℕ, p.Prime → 0 < r →
    (p = 2 ∨ ¬ Nat.ModEq (p ^ 2) (2 ^ (p - 1)) 1) →
    Irreducible (OeisA5258.aperyPoly (p ^ r))

/-- Remaining positive degrees whose successor is composite. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ¬ (n + 1).Prime →
    (¬ ∃ p r : ℕ, p.Prime ∧ 0 < r ∧ n = p ^ r ∧
      (p = 2 ∨ ¬ Nat.ModEq (p ^ 2) (2 ^ (p - 1)) 1)) →
    Irreducible (OeisA5258.aperyPoly n)

theorem main : H1 → H2 → OMA.R_OeisA5258_conjecture_R1.H2 := by
  classical
  intro hPower hOther
  unfold OMA.R_OeisA5258_conjecture_R1.H2
  intro n hn hsucc
  by_cases h : ∃ p r : ℕ, p.Prime ∧ 0 < r ∧ n = p ^ r ∧
      (p = 2 ∨ ¬ Nat.ModEq (p ^ 2) (2 ^ (p - 1)) 1)
  · obtain ⟨p, r, hp, hr, rfl, hbase⟩ := h
    exact hPower p r hp hr hbase
  · exact hOther n hn hsucc h

end OMA.R_OeisA5258_conjecture_R1_H2_R1
