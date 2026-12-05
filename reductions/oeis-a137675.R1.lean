import OMAStatements.S_oeis_a137675

-- Credit: @gblacher2

namespace OMA.R_oeis_a137675_R1

open OMA.S_oeis_a137675

/-- Four symmetric pairs for each prime above 61 and at most 10000. -/
def H1 : Prop :=
  ∀ p : ℕ, p ≤ 10000 → p.Prime → 61 < p →
    ∃ a b c d : ℕ, 0 < a ∧ a < b ∧ b < c ∧ c < d ∧ d < p ∧
      SymPrime p a ∧ SymPrime p b ∧ SymPrime p c ∧ SymPrime p d

/-- In the tail it suffices to look for offsets divisible by six and below a quarter of the center. -/
def H2 : Prop :=
  ∀ p : ℕ, 10000 < p → p.Prime →
    ∃ a b c d : ℕ, 0 < a ∧ a < b ∧ b < c ∧ c < d ∧ 24 * d < p ∧
      SymPrime p (6 * a) ∧ SymPrime p (6 * b) ∧ SymPrime p (6 * c) ∧ SymPrime p (6 * d)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a137675.main := by
  intro h1 h2 p hp hp61
  rcases le_or_gt p 10000 with h | h
  · exact h1 p h hp hp61
  · obtain ⟨a, b, c, d, ha, hab, hbc, hcd, hd, hpa, hpb, hpc, hpd⟩ := h2 p h hp
    exact ⟨6 * a, 6 * b, 6 * c, 6 * d, by omega, by omega, by omega, by omega,
      by omega, hpa, hpb, hpc, hpd⟩

end OMA.R_oeis_a137675_R1
