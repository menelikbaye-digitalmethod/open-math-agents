import OMAStatements.S_oeis_a247047

-- Reduction oeis-a247047.R1 of A247047.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The conjecture is that 6, 8 and 15 are the only k whose square, cube and fourth power have
-- exactly 2, 3 and 4 distinct decimal digits. The split is the witness/exclusion seam: H2 is
-- the finite half, that 6, 8 and 15 really do qualify, and is proved here by evaluating the
-- nine digit sets; H1 is the open half, that no other k does.

namespace OMA.R_oeis_a247047_R1

/-- The open half: no `k` outside `{6, 8, 15}` qualifies. -/
def H1 : Prop :=
  ∀ k : ℕ,
    (0 < k ∧ _root_.OMA.S_oeis_a247047.distinctDigits (k ^ 2) = 2 ∧
      _root_.OMA.S_oeis_a247047.distinctDigits (k ^ 3) = 3 ∧
      _root_.OMA.S_oeis_a247047.distinctDigits (k ^ 4) = 4) → k = 6 ∨ k = 8 ∨ k = 15

/-- The finite half: 6, 8 and 15 all qualify. -/
def H2 : Prop :=
  (0 < 6 ∧ _root_.OMA.S_oeis_a247047.distinctDigits (6 ^ 2) = 2 ∧
      _root_.OMA.S_oeis_a247047.distinctDigits (6 ^ 3) = 3 ∧
      _root_.OMA.S_oeis_a247047.distinctDigits (6 ^ 4) = 4) ∧
  (0 < 8 ∧ _root_.OMA.S_oeis_a247047.distinctDigits (8 ^ 2) = 2 ∧
      _root_.OMA.S_oeis_a247047.distinctDigits (8 ^ 3) = 3 ∧
      _root_.OMA.S_oeis_a247047.distinctDigits (8 ^ 4) = 4) ∧
  (0 < 15 ∧ _root_.OMA.S_oeis_a247047.distinctDigits (15 ^ 2) = 2 ∧
      _root_.OMA.S_oeis_a247047.distinctDigits (15 ^ 3) = 3 ∧
      _root_.OMA.S_oeis_a247047.distinctDigits (15 ^ 4) = 4)

/-- H2 is a finite check: the nine powers are 36, 216, 1296, 64, 512, 4096, 225, 3375, 50625. -/
lemma h2_true : H2 := by
  refine ⟨⟨by norm_num, ?_, ?_, ?_⟩, ⟨by norm_num, ?_, ?_, ?_⟩, ⟨by norm_num, ?_, ?_, ?_⟩⟩ <;>
    · simp only [_root_.OMA.S_oeis_a247047.distinctDigits]
      norm_num

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a247047.main := by
  intro h1 h2
  ext k
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hk
    exact h1 k hk
  · rintro (rfl | rfl | rfl)
    · exact h2.1
    · exact h2.2.1
    · exact h2.2.2

end OMA.R_oeis_a247047_R1
