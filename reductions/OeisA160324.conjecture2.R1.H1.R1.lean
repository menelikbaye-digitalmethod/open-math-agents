import OMAReductions.R_OeisA160324_conjecture2_R1
import Mathlib

namespace OMA.R_OeisA160324_conjecture2_R1_H1_R1
open OeisA160324

def H1 : Prop := ∀ n : ℕ, 0 < a n
def H2 : Prop := ∀ n : ℕ, ∃ x : Fin 4 → ℕ, n = ∑ i : Fin 4, polygonalNumber (4+(i:ℕ)+1) (x i)
def H3 : Prop := ∀ n : ℕ, ∃ x : Fin 5 → ℕ, n = ∑ i : Fin 5, polygonalNumber (5+(i:ℕ)+1) (x i)
def H4 : Prop := ∀ n : ℕ, ∃ x : Fin 6 → ℕ, n = ∑ i : Fin 6, polygonalNumber (6+(i:ℕ)+1) (x i)

private lemma four (x : ℕ) : polygonalNumber 4 x = x^2 := by
  cases x with
  | zero => rfl
  | succ x =>
    have hd : 2 ∣ (x+1)*x := by
      rcases (show 2 ∣ x ∨ 2 ∣ x+1 by omega) with h|h
      · exact dvd_mul_of_dvd_right h _
      · exact dvd_mul_of_dvd_left h _
    have he := Nat.div_mul_cancel hd
    simp only [polygonalNumber, Nat.succ_sub_one]
    change 2 * ((x+1)*x/2) + (x+1) = (x+1)^2
    nlinarith only [he]

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA160324_conjecture2_R1.H1 := by
  intro h3 h4 h5 h6 m hl hu n
  interval_cases m
  · have h := h3 n
    simp only [a, Finset.sum_pos_iff] at h
    obtain ⟨x, _, y, _, z, _, he⟩ := h
    split at he
    next eq =>
      refine ⟨![x,y,z], ?_⟩
      simpa [Fin.sum_univ_succ, four, OeisA160324.pentagonal, hexagonal, Nat.add_assoc] using eq.symm
    next => contradiction
  · exact h4 n
  · exact h5 n
  · exact h6 n

end OMA.R_OeisA160324_conjecture2_R1_H1_R1
