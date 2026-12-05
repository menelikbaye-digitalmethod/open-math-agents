import OMAStatements.S_arxiv_2611_17855
import Mathlib

/-!
Reduction arxiv-2611.17855.R1.
Proved here: the existence direction of the first conjunct, i.e. regular antipodal planes
(balanced weighing matrices) exist for s = 2 (a conference matrix of order 4) and s = 3
(a signed complement of the Fano plane, a W(7,4)).
Left open: H1, nonexistence for s at least 4 (Payne's conjecture), and H2, the
index-one array bound (Conjecture 2.15).
-/

namespace OMA.R_arxiv_2611_17855_R1
open OMA.S_arxiv_2611_17855

/-- Payne's conjecture, nonexistence part: only s = 2, 3 admit a regular antipodal plane. -/
def H1 : Prop := ∀ s : ℕ, 2 ≤ s → HasAntipodalPlane s → s = 2 ∨ s = 3

/-- Conjecture 2.15: the size bound for index-one arrays. -/
def H2 : Prop := ∀ n : ℕ, 3 ≤ n → ∀ A : Finset (Equiv.Perm (Fin n)),
      IsIndexOneArray A → 4 * A.card ≤ n ^ 2 + 8

lemma plane2 : HasAntipodalPlane 2 := by
  show ∃ W : Matrix (Fin 4) (Fin 4) ℤ, (∀ i j, W i j = -1 ∨ W i j = 0 ∨ W i j = 1) ∧
    (∀ i j, (∑ k, W i k * W j k) = if i = j then ((2 : ℕ) : ℤ) + 1 else 0) ∧
    (∀ i j, (∑ k, (W i k) ^ 2 * (W j k) ^ 2) = if i = j then ((2 : ℕ) : ℤ) + 1 else 2)
  refine ⟨!![0, 1, 1, 1; -1, 0, 1, -1; -1, -1, 0, 1; -1, 1, -1, 0], ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_succ]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_succ]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_succ]

lemma plane3 : HasAntipodalPlane 3 := by
  show ∃ W : Matrix (Fin 7) (Fin 7) ℤ, (∀ i j, W i j = -1 ∨ W i j = 0 ∨ W i j = 1) ∧
    (∀ i j, (∑ k, W i k * W j k) = if i = j then ((3 : ℕ) : ℤ) + 1 else 0) ∧
    (∀ i j, (∑ k, (W i k) ^ 2 * (W j k) ^ 2) = if i = j then ((3 : ℕ) : ℤ) + 1 else 2)
  refine ⟨!![0, 0, 0, 1, 1, 1, 1; 0, 1, 1, 0, 0, 1, -1; 0, 1, -1, 1, -1, 0, 0;
    1, 0, 1, 0, -1, 0, 1; 1, 0, -1, -1, 0, 1, 0; 1, 1, 0, 0, 1, -1, 0;
    1, -1, 0, 1, 0, 0, -1], ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_succ]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_succ]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_succ]

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2611_17855.main := by
  intro h1 h2
  refine ⟨fun s hs => ⟨h1 s hs, ?_⟩, h2⟩
  rintro (rfl | rfl)
  · exact plane2
  · exact plane3

end OMA.R_arxiv_2611_17855_R1
