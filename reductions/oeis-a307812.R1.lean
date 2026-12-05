import OMAStatements.S_oeis_a307812

-- Reduction oeis-a307812.R1 of A307812: triangular numbers with a zeroless decimal
-- representation whose digit product equals the index.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The conjecture is that 1 and 15 are the only such triangular numbers. The split is the usual
-- witness/exclusion seam: H2 is the finite half, that 1 and 15 really do qualify (with n = 1
-- and n = 5), and is proved here; H1 is the open half, that nothing else does.

namespace OMA.R_oeis_a307812_R1

/-- The open half: nothing outside `{1, 15}` is a zeroless triangular number whose digit
product is its index. -/
def H1 : Prop :=
  ∀ t : ℕ,
    (∃ n : ℕ, 0 < n ∧ t = n * (n + 1) / 2 ∧ 0 ∉ Nat.digits 10 t ∧
      (Nat.digits 10 t).prod = n) → t = 1 ∨ t = 15

/-- The finite half: 1 and 15 both qualify, with `n = 1` and `n = 5`. -/
def H2 : Prop :=
  (∃ n : ℕ, 0 < n ∧ (1 : ℕ) = n * (n + 1) / 2 ∧ 0 ∉ Nat.digits 10 1 ∧
      (Nat.digits 10 1).prod = n) ∧
  (∃ n : ℕ, 0 < n ∧ (15 : ℕ) = n * (n + 1) / 2 ∧ 0 ∉ Nat.digits 10 15 ∧
      (Nat.digits 10 15).prod = n)

/-- H2 is a finite check: `t(1) = 1` has digit product 1, and `t(5) = 15` has digit
product 5. -/
lemma h2_true : H2 := by
  constructor
  · refine ⟨1, by norm_num, by norm_num, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, by norm_num, by norm_num, ?_, ?_⟩ <;> norm_num

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a307812.main := by
  intro h1 h2
  ext t
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro ht
    exact h1 t ht
  · rintro (rfl | rfl)
    · exact h2.1
    · exact h2.2

end OMA.R_oeis_a307812_R1
