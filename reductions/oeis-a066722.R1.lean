import OMAStatements.S_oeis_a066722

-- Reduction oeis-a066722.R1 of A066722: numbers that are a sum of two primes in exactly six ways.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a066722_R1

/-- Above 332 no number has exactly six Goldbach representations (the open core; Guy expects
this to follow from the Hardy-Littlewood conjecture on partitio numerorum). -/
def H1 : Prop :=
  ∀ n : ℕ, (_root_.OMA.S_oeis_a066722.goldbachReps n).card = 6 →
    (n = 60 ∨ n = 66 ∨ n = 72 ∨ n = 100 ∨ n = 106 ∨ n = 110 ∨ n = 116 ∨ n = 118 ∨ n = 134 ∨
      n = 146 ∨ n = 166 ∨ n = 172 ∨ n = 182 ∨ n = 212 ∨ n = 248 ∨ n = 332)

/-- Each of the sixteen listed numbers does have exactly six (a finite check). -/
def H2 : Prop :=
  ∀ n : ℕ,
      (n = 60 ∨ n = 66 ∨ n = 72 ∨ n = 100 ∨ n = 106 ∨ n = 110 ∨ n = 116 ∨ n = 118 ∨ n = 134 ∨
        n = 146 ∨ n = 166 ∨ n = 172 ∨ n = 182 ∨ n = 212 ∨ n = 248 ∨ n = 332) →
    (_root_.OMA.S_oeis_a066722.goldbachReps n).card = 6

set_option maxRecDepth 1000000 in
lemma h2_true : H2 := by
  intro n hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> decide

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a066722.main := by
  intro h1 h2
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h => h1 n h, fun h => h2 n h⟩

end OMA.R_oeis_a066722_R1
