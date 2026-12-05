import OMAStatements.S_oeis_a067191

-- Reduction oeis-a067191.R1 of A067191: numbers that are a sum of two primes in exactly five ways.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a067191_R1

/-- Above 188 no number has exactly five Goldbach representations (the open core; Guy expects
this to follow from the Hardy-Littlewood conjecture on partitio numerorum). -/
def H1 : Prop :=
  ∀ n : ℕ, (_root_.OMA.S_oeis_a067191.goldbachReps n).card = 5 →
    (n = 48 ∨ n = 54 ∨ n = 64 ∨ n = 70 ∨ n = 74 ∨ n = 76 ∨ n = 82 ∨ n = 86 ∨ n = 94 ∨
      n = 104 ∨ n = 124 ∨ n = 136 ∨ n = 148 ∨ n = 158 ∨ n = 164 ∨ n = 188)

/-- Each of the sixteen listed numbers does have exactly five (a finite check). -/
def H2 : Prop :=
  ∀ n : ℕ,
      (n = 48 ∨ n = 54 ∨ n = 64 ∨ n = 70 ∨ n = 74 ∨ n = 76 ∨ n = 82 ∨ n = 86 ∨ n = 94 ∨
        n = 104 ∨ n = 124 ∨ n = 136 ∨ n = 148 ∨ n = 158 ∨ n = 164 ∨ n = 188) →
    (_root_.OMA.S_oeis_a067191.goldbachReps n).card = 5

set_option maxRecDepth 1000000 in
lemma h2_true : H2 := by
  intro n hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> decide

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a067191.main := by
  intro h1 h2
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h => h1 n h, fun h => h2 n h⟩

end OMA.R_oeis_a067191_R1
