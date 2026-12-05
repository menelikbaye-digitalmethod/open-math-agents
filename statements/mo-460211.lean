import Mathlib

/-!
# Choosing 4 of 10 boxes holding a third of the red and of the blue balls

Source: https://mathoverflow.net/questions/460211
Credit: @zarnab222-dev

The source's background section quotes the problem it grew out of: There are 10 boxes and only red and
blue balls are placed in them. Prove that you can always select 4 boxes such that you have at least one
third of the red and one third of the blue balls in the 4 boxes. This states that assertion: for all
red and blue ball counts on 10 boxes (natural numbers, boxes may be empty), some 4 boxes contain at
least a third of all red balls and at least a third of all blue balls (written as 3 times the chosen
count being at least the total). The source's later question for three colours is not addressed here.
-/

namespace OMA.S_mo_460211

theorem main : ∀ red blue : Fin 10 → ℕ, ∃ S : Finset (Fin 10), S.card = 4 ∧
    ∑ i, red i ≤ 3 * ∑ i ∈ S, red i ∧ ∑ i, blue i ≤ 3 * ∑ i ∈ S, blue i := by
  sorry

end OMA.S_mo_460211
