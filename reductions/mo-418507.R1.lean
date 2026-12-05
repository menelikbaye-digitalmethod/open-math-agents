import OMAStatements.S_mo_418507

-- Reduction mo-418507.R1 of Number of {0,1}-matrices with an even number of 1’s in each row vs in each column
-- Credit: @shunendo181-boop
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Proved here: for odd `i` the set `A` is empty, since the number of ones is the sum of the row counts,
each even; so the inequality holds. For `l ≤ 1` the hypothesis `i + 1 ≤ k * (l / 2) = 0` cannot hold.
The remaining cases, with `i` even, are `l = 2` (`H1`) and `l ≥ 3` (`H2`). A brute-force check finds
no counterexample with `k * l ≤ 16`.
-/

namespace OMA.R_mo_418507_R1

open OMA.S_mo_418507

/-- Two columns (`l = 2`) and an even number of ones. -/
def H1 : Prop := ∀ k i : ℕ, 2 ≤ k → Even i → i + 1 ≤ k → (A k 2 i).card ≤ (B k 2 i).card

/-- At least three columns and an even number of ones. -/
def H2 : Prop := ∀ k l i : ℕ, 3 ≤ l → l ≤ k → Even i → i + 1 ≤ k * (l / 2) →
  (A k l i).card ≤ (B k l i).card

/-- If every row has an even number of ones, so does the whole matrix. -/
lemma A_eq_empty_of_odd {k l i : ℕ} (hi : ¬ Even i) : A k l i = ∅ := by
  ext S
  simp only [A, Finset.mem_filter, Finset.mem_powersetCard, Finset.notMem_empty, iff_false]
  rintro ⟨⟨-, hcard⟩, hrows⟩
  apply hi
  rw [← hcard, Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  exact Finset.even_sum _ fun r _ => hrows r

theorem main : H1 → H2 → type_of% @OMA.S_mo_418507.main := by
  intro h1 h2 k l i hlk hi
  by_cases he : Even i
  · rcases Nat.lt_or_ge l 3 with hl | hl
    · rcases (by omega : l ≤ 1 ∨ l = 2) with hl1 | rfl
      · have : l / 2 = 0 := by omega
        rw [this, mul_zero] at hi
        omega
      · exact h1 k i hlk he (by simpa using hi)
    · exact h2 k l i hl hlk he hi
  · rw [A_eq_empty_of_odd he, Finset.card_empty]
    exact Nat.zero_le _

end OMA.R_mo_418507_R1
