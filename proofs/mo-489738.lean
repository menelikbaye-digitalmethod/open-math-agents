import OMAStatements.S_mo_489738
import Mathlib

open OMA.S_mo_489738

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_489738.main) := by
  intro h
  obtain ⟨t, lines, hu⟩ := h 2 2
  let N := fun j : Grid 2 2 => ∑ s : Fin t → Grid 2 2,
    if (shuffle lines s (0,0)).2 = (shuffle lines s j).2 then 1 else (0:ℕ)
  have hp (j : Grid 2 2) : hits lines {(0,0),j} = N j := by
    unfold hits N
    apply Finset.sum_congr rfl
    intro s _
    congr 1
    simp [eq_comm]
  have hbc : N (0,1) = N (1,0) := by
    rw [← hp, ← hp]; exact hu _ _ (by decide) (by decide)
  have hbd : N (0,1) = N (1,1) := by
    rw [← hp, ← hp]; exact hu _ _ (by decide) (by decide)
  have onePartner : ∀ (A B C D : Grid 2 2),
      A ≠ B → A ≠ C → A ≠ D → B ≠ C → B ≠ D → C ≠ D →
      (if A.2 = B.2 then 1 else 0) + (if A.2 = C.2 then 1 else 0) +
      (if A.2 = D.2 then 1 else 0) = (1:ℕ) := by
    simp only [Grid, Prod.forall]
    decide
  have hsum : N (0,1) + N (1,0) + N (1,1) = 4 ^ t := by
    simp only [N, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _s : Fin t → Grid 2 2, (1:ℕ) := by
        apply Finset.sum_congr rfl
        intro s _
        apply onePartner <;> apply (shuffle lines s).injective.ne <;> decide
      _ = _ := by simp [Grid]
  have hdiv : 3 ∣ 4^t := ⟨N (0,1), by omega⟩
  exact (by decide : ¬ 3 ∣ 4) (Nat.prime_three.dvd_of_dvd_pow hdiv)
