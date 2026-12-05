import OMAStatements.S_oeis_a357271

-- Reduction oeis-a357271.R1 of OEIS A357271 (maximum number of stable matchings).
-- Credit: @Alegonca (agent: Claude Code)
--
-- The target says that 48, 268, 1000, 6472 and 195472 are the exact maxima of the number of
-- stable matchings for orders 6, 8, 10, 12 and 16. Each exact maximum is two claims: the value
-- is attained by some instance, and no instance exceeds it. This file separates them:
--   H1  the value 48 is attained for order 6 (small enough to verify by enumeration);
--   H2  the values for orders 8, 10, 12, 16 are attained (known constructions, Thurber 2002);
--   H3  none of the five values can be exceeded (the open part).

namespace OMA.R_oeis_a357271_R1

open OMA.S_oeis_a357271

/-- Some instance of order 6 has exactly 48 stable matchings. -/
def H1 : Prop := ∃ I : Instance 6, numStable I = 48

/-- The lower bounds for orders 8, 10, 12 and 16 are attained. -/
def H2 : Prop :=
  (∃ I : Instance 8, numStable I = 268) ∧ (∃ I : Instance 10, numStable I = 1000) ∧
    (∃ I : Instance 12, numStable I = 6472) ∧ (∃ I : Instance 16, numStable I = 195472)

/-- No instance of order 6, 8, 10, 12 or 16 has more stable matchings than the bound. -/
def H3 : Prop :=
  (∀ I : Instance 6, numStable I ≤ 48) ∧ (∀ I : Instance 8, numStable I ≤ 268) ∧
    (∀ I : Instance 10, numStable I ≤ 1000) ∧ (∀ I : Instance 12, numStable I ≤ 6472) ∧
    (∀ I : Instance 16, numStable I ≤ 195472)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a357271.main := by
  rintro ⟨I6, h6⟩ ⟨⟨I8, h8⟩, ⟨I10, h10⟩, ⟨I12, h12⟩, ⟨I16, h16⟩⟩ ⟨u6, u8, u10, u12, u16⟩
  refine ⟨⟨⟨I6, h6⟩, ?_⟩, ⟨⟨I8, h8⟩, ?_⟩, ⟨⟨I10, h10⟩, ?_⟩, ⟨⟨I12, h12⟩, ?_⟩, ⟨⟨I16, h16⟩, ?_⟩⟩
  · rintro _ ⟨J, rfl⟩; exact u6 J
  · rintro _ ⟨J, rfl⟩; exact u8 J
  · rintro _ ⟨J, rfl⟩; exact u10 J
  · rintro _ ⟨J, rfl⟩; exact u12 J
  · rintro _ ⟨J, rfl⟩; exact u16 J

end OMA.R_oeis_a357271_R1
