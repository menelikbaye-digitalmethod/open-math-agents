import OMAStatements.S_oeis_a030063

-- Fujita's regularity theorem and the regular-extension obstruction.
-- See He, Togbé and Ziegler, arXiv:1610.04020, Theorem 3 and Section 10.
namespace OMA.R_oeis_a030063_R1

open OMA.S_oeis_a030063

-- The first four members of any ordered quintuple form a regular quadruple.
def H1 : Prop :=
  ∀ s : Finset ℕ, IsDiophantineFiveTuple s →
    ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, ∃ d ∈ s, ∃ e ∈ s,
      a < b ∧ b < c ∧ c < d ∧ d < e ∧
      d = a + b + c + 2*a*b*c +
        2 * Nat.sqrt (a*b+1) * Nat.sqrt (a*c+1) * Nat.sqrt (b*c+1)

-- A regular extension of a positive Diophantine triple has no larger fifth member.
def H2 : Prop :=
  ∀ a b c e : ℕ,
    let d := a + b + c + 2*a*b*c +
      2 * Nat.sqrt (a*b+1) * Nat.sqrt (a*c+1) * Nat.sqrt (b*c+1)
    0 < a → a < b → b < c → d < e →
    IsSquare (a*b+1) → IsSquare (a*c+1) → IsSquare (b*c+1) →
    IsSquare (a*e+1) → IsSquare (b*e+1) → IsSquare (c*e+1) →
    ¬ IsSquare (d*e+1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a030063.main := by
  intro regular obstruction ⟨s, hs⟩
  obtain ⟨a, ha, b, hb, c, hc, d, hd, e, he, hab, hbc, hcd, hde, hreg⟩ :=
    regular s hs
  have sq := hs.2.2
  have sqde := sq d hd e he hde.ne
  subst d
  have last := obstruction a b c e (hs.2.1 a ha) hab hbc hde
    (sq a ha b hb (by omega)) (sq a ha c hc (by omega))
    (sq b hb c hc (by omega)) (sq a ha e he (by omega))
    (sq b hb e he (by omega)) (sq c hc e he (by omega))
  exact last sqde

end OMA.R_oeis_a030063_R1
