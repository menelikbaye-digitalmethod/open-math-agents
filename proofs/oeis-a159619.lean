import OMAStatements.S_oeis_a159619
import Mathlib.Tactic

open OMA.S_oeis_a159619

namespace OMA.A159619Proof

lemma h {s : Set ℕ} {k : ℕ} (hk : k ∈ s) (h : ∀ m < k, m ∉ s) :
    sInf s = k := by
  refine le_antisymm (Nat.sInf_le hk) ?_
  by_contra hk'
  exact h _ (lt_of_not_ge hk') (Nat.sInf_mem ⟨k, hk⟩)

lemma v1 : a026491 1 = 4 := by
  rw [a026491]
  change sInf {k : ℕ | 1 < k ∧ a001285 (k - 1) = a001285 0} = 4
  apply h
  · norm_num [a001285, thueBlock]
  · intro n hn
    interval_cases n <;> norm_num [a001285, thueBlock]

lemma v2 : a026491 2 = 5 := by
  rw [a026491, v1]
  apply h
  · norm_num [a001285, thueBlock]
  · intro n hn
    interval_cases n <;> norm_num [a001285, thueBlock]

lemma v3 : a026491 3 = 8 := by
  rw [a026491, v2]
  apply h
  · norm_num [a001285, thueBlock]
  · intro n hn
    interval_cases n <;> norm_num [a001285, thueBlock]

end OMA.A159619Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a159619.main) := by
  intro h
  have h1 := h 1 (by norm_num)
  rw [OMA.A159619Proof.v3] at h1
  norm_num [a] at h1
