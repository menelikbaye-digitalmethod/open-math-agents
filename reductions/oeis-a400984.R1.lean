import OMAStatements.S_oeis_a400984

-- Reduction oeis-a400984.R1 of A400984: numbers k > 1 whose Collatz A014682 trajectory hits k + 1.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a400984_R1

/-- No number outside the twenty-one listed ones reaches its own successor (the open core;
Rozier and Terracol verified it below 2.8 * 10 ^ 19). -/
def H1 : Prop :=
  ∀ k : ℕ, (1 < k ∧ ∃ j : ℕ, _root_.OMA.S_oeis_a400984.T^[j] k = k + 1) →
      (k = 3 ∨ k = 7 ∨ k = 9 ∨ k = 19 ∨ k = 25 ∨ k = 91 ∨ k = 121 ∨ k = 166 ∨ k = 243 ∨ k = 250 ∨
      k = 333 ∨ k = 376 ∨ k = 432 ∨ k = 487 ∨ k = 649 ∨ k = 667 ∨ k = 865 ∨ k = 889 ∨ k = 1153 ∨
      k = 2307 ∨ k = 3643)

/-- Each of the twenty-one listed numbers does reach its own successor (a finite check). -/
def H2 : Prop :=
  ∀ k : ℕ,
      (k = 3 ∨ k = 7 ∨ k = 9 ∨ k = 19 ∨ k = 25 ∨ k = 91 ∨ k = 121 ∨ k = 166 ∨ k = 243 ∨ k = 250 ∨
      k = 333 ∨ k = 376 ∨ k = 432 ∨ k = 487 ∨ k = 649 ∨ k = 667 ∨ k = 865 ∨ k = 889 ∨ k = 1153 ∨
      k = 2307 ∨ k = 3643) →
    (1 < k ∧ ∃ j : ℕ, _root_.OMA.S_oeis_a400984.T^[j] k = k + 1)

set_option maxRecDepth 40000 in
lemma h2_true : H2 := by
  intro k hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, 3, by decide⟩
  · exact ⟨by norm_num, 8, by decide⟩
  · exact ⟨by norm_num, 8, by decide⟩
  · exact ⟨by norm_num, 8, by decide⟩
  · exact ⟨by norm_num, 8, by decide⟩
  · exact ⟨by norm_num, 46, by decide⟩
  · exact ⟨by norm_num, 46, by decide⟩
  · exact ⟨by norm_num, 27, by decide⟩
  · exact ⟨by norm_num, 46, by decide⟩
  · exact ⟨by norm_num, 27, by decide⟩
  · exact ⟨by norm_num, 27, by decide⟩
  · exact ⟨by norm_num, 27, by decide⟩
  · exact ⟨by norm_num, 54, by decide⟩
  · exact ⟨by norm_num, 73, by decide⟩
  · exact ⟨by norm_num, 73, by decide⟩
  · exact ⟨by norm_num, 46, by decide⟩
  · exact ⟨by norm_num, 73, by decide⟩
  · exact ⟨by norm_num, 46, by decide⟩
  · exact ⟨by norm_num, 73, by decide⟩
  · exact ⟨by norm_num, 73, by decide⟩
  · exact ⟨by norm_num, 73, by decide⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a400984.main := by
  intro h1 h2
  ext k
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h => h1 k h, fun h => h2 k h⟩

end OMA.R_oeis_a400984_R1
