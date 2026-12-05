import OMAStatements.S_oeis_a202049
import Mathlib

set_option maxRecDepth 100000 in
private def tbl0 : List ℤ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def tbl1 : List ℤ := [1, 14, 7, 2, 2, 7, 6, 3, 3, 6, 5, 4, 4, 5, 14, 1, 2, 7, 7, 2, 3, 6, 6, 3, 4, 5, 5, 4, 7, 2, 1, 14, 6, 3, 2, 7, 5, 4, 3, 6, 4, 5, 2, 7, 14, 1, 3, 6, 7, 2, 4, 5, 6, 3, 5, 4, 2, 7, 6, 3, 1, 14, 5, 4, 2, 7, 4, 5, 3, 6, 7, 2, 3, 6, 14, 1, 4, 5, 7, 2, 5, 4, 6, 3, 6, 3, 2, 7, 5, 4, 1, 14, 4, 5, 2, 7, 3, 6, 3, 6, 7, 2, 4, 5, 14, 1, 5, 4, 7, 2, 6, 3, 3, 6, 5, 4, 2, 7, 4, 5, 1, 14, 3, 6, 2, 7, 6, 3, 4, 5, 7, 2, 5, 4, 14, 1, 6, 3, 7, 2, 5, 4, 3, 6, 4, 5, 2, 7, 3, 6, 1, 14, 2, 7, 4, 5, 6, 3, 5, 4, 7, 2, 6, 3, 14, 1, 7, 2, 4, 5, 4, 5, 3, 6, 3, 6, 2, 7, 2, 7, 1, 14, 5, 4, 5, 4, 6, 3, 6, 3, 7, 2, 7, 2, 14, 1]
set_option maxRecDepth 100000 in
private def tbl2 : List ℤ := [1, 69, 28, 3, 3, 28, 21, 6, 6, 21, 15, 10, 10, 15, 69, 1, 3, 28, 28, 3, 6, 21, 21, 6, 10, 15, 15, 10, 28, 3, 1, 69, 21, 6, 3, 28, 15, 10, 6, 21, 10, 15, 3, 28, 69, 1, 6, 21, 28, 3, 10, 15, 21, 6, 15, 10, 3, 28, 21, 6, 1, 69, 15, 10, 3, 28, 10, 15, 6, 21, 28, 3, 6, 21, 69, 1, 10, 15, 28, 3, 15, 10, 21, 6, 21, 6, 3, 28, 15, 10, 1, 69, 10, 15, 3, 28, 6, 21, 6, 21, 28, 3, 10, 15, 69, 1, 15, 10, 28, 3, 21, 6, 6, 21, 15, 10, 3, 28, 10, 15, 1, 69, 6, 21, 3, 28, 21, 6, 10, 15, 28, 3, 15, 10, 69, 1, 21, 6, 28, 3, 15, 10, 6, 21, 10, 15, 3, 28, 6, 21, 1, 69, 3, 28, 10, 15, 21, 6, 15, 10, 28, 3, 21, 6, 69, 1, 28, 3, 10, 15, 10, 15, 6, 21, 6, 21, 3, 28, 3, 28, 1, 69, 15, 10, 15, 10, 21, 6, 21, 6, 28, 3, 28, 3, 69, 1]
set_option maxRecDepth 100000 in
private def tbl3 : List ℤ := [1, 236, 84, 4, 4, 84, 56, 10, 10, 56, 35, 20, 20, 35, 236, 1, 4, 84, 84, 4, 10, 56, 56, 10, 20, 35, 35, 20, 84, 4, 1, 236, 56, 10, 4, 84, 35, 20, 10, 56, 20, 35, 4, 84, 236, 1, 10, 56, 84, 4, 20, 35, 56, 10, 35, 20, 4, 84, 56, 10, 1, 236, 35, 20, 4, 84, 20, 35, 10, 56, 84, 4, 10, 56, 236, 1, 20, 35, 84, 4, 35, 20, 56, 10, 56, 10, 4, 84, 35, 20, 1, 236, 20, 35, 4, 84, 10, 56, 10, 56, 84, 4, 20, 35, 236, 1, 35, 20, 84, 4, 56, 10, 10, 56, 35, 20, 4, 84, 20, 35, 1, 236, 10, 56, 4, 84, 56, 10, 20, 35, 84, 4, 35, 20, 236, 1, 56, 10, 84, 4, 35, 20, 10, 56, 20, 35, 4, 84, 10, 56, 1, 236, 4, 84, 20, 35, 56, 10, 35, 20, 84, 4, 56, 10, 236, 1, 84, 4, 20, 35, 20, 35, 10, 56, 10, 56, 4, 84, 4, 84, 1, 236, 35, 20, 35, 20, 56, 10, 56, 10, 84, 4, 84, 4, 236, 1]
set_option maxRecDepth 100000 in
private def tbl4 : List ℤ := [1, 655, 210, 5, 5, 210, 126, 15, 15, 126, 70, 35, 35, 70, 655, 1, 5, 210, 210, 5, 15, 126, 126, 15, 35, 70, 70, 35, 210, 5, 1, 655, 126, 15, 5, 210, 70, 35, 15, 126, 35, 70, 5, 210, 655, 1, 15, 126, 210, 5, 35, 70, 126, 15, 70, 35, 5, 210, 126, 15, 1, 655, 70, 35, 5, 210, 35, 70, 15, 126, 210, 5, 15, 126, 655, 1, 35, 70, 210, 5, 70, 35, 126, 15, 126, 15, 5, 210, 70, 35, 1, 655, 35, 70, 5, 210, 15, 126, 15, 126, 210, 5, 35, 70, 655, 1, 70, 35, 210, 5, 126, 15, 15, 126, 70, 35, 5, 210, 35, 70, 1, 655, 15, 126, 5, 210, 126, 15, 35, 70, 210, 5, 70, 35, 655, 1, 126, 15, 210, 5, 70, 35, 15, 126, 35, 70, 5, 210, 15, 126, 1, 655, 5, 210, 35, 70, 126, 15, 70, 35, 210, 5, 126, 15, 655, 1, 210, 5, 35, 70, 35, 70, 15, 126, 15, 126, 5, 210, 5, 210, 1, 655, 70, 35, 70, 35, 126, 15, 126, 15, 210, 5, 210, 5, 655, 1]
set_option maxRecDepth 100000 in
private def tbl5 : List ℤ := [1, 1578, 462, 6, 6, 462, 252, 21, 21, 252, 126, 56, 56, 126, 1578, 1, 6, 462, 462, 6, 21, 252, 252, 21, 56, 126, 126, 56, 462, 6, 1, 1578, 252, 21, 6, 462, 126, 56, 21, 252, 56, 126, 6, 462, 1578, 1, 21, 252, 462, 6, 56, 126, 252, 21, 126, 56, 6, 462, 252, 21, 1, 1578, 126, 56, 6, 462, 56, 126, 21, 252, 462, 6, 21, 252, 1578, 1, 56, 126, 462, 6, 126, 56, 252, 21, 252, 21, 6, 462, 126, 56, 1, 1578, 56, 126, 6, 462, 21, 252, 21, 252, 462, 6, 56, 126, 1578, 1, 126, 56, 462, 6, 252, 21, 21, 252, 126, 56, 6, 462, 56, 126, 1, 1578, 21, 252, 6, 462, 252, 21, 56, 126, 462, 6, 126, 56, 1578, 1, 252, 21, 462, 6, 126, 56, 21, 252, 56, 126, 6, 462, 21, 252, 1, 1578, 6, 462, 56, 126, 252, 21, 126, 56, 462, 6, 252, 21, 1578, 1, 462, 6, 56, 126, 56, 126, 21, 252, 21, 252, 6, 462, 6, 462, 1, 1578, 126, 56, 126, 56, 252, 21, 252, 21, 462, 6, 462, 6, 1578, 1]
set_option maxRecDepth 100000 in
private def tbl6 : List ℤ := [1, 3425, 924, 7, 7, 924, 462, 28, 28, 462, 210, 84, 84, 210, 3425, 1, 7, 924, 924, 7, 28, 462, 462, 28, 84, 210, 210, 84, 924, 7, 1, 3425, 462, 28, 7, 924, 210, 84, 28, 462, 84, 210, 7, 924, 3425, 1, 28, 462, 924, 7, 84, 210, 462, 28, 210, 84, 7, 924, 462, 28, 1, 3425, 210, 84, 7, 924, 84, 210, 28, 462, 924, 7, 28, 462, 3425, 1, 84, 210, 924, 7, 210, 84, 462, 28, 462, 28, 7, 924, 210, 84, 1, 3425, 84, 210, 7, 924, 28, 462, 28, 462, 924, 7, 84, 210, 3425, 1, 210, 84, 924, 7, 462, 28, 28, 462, 210, 84, 7, 924, 84, 210, 1, 3425, 28, 462, 7, 924, 462, 28, 84, 210, 924, 7, 210, 84, 3425, 1, 462, 28, 924, 7, 210, 84, 28, 462, 84, 210, 7, 924, 28, 462, 1, 3425, 7, 924, 84, 210, 462, 28, 210, 84, 924, 7, 462, 28, 3425, 1, 924, 7, 84, 210, 84, 210, 28, 462, 28, 462, 7, 924, 7, 924, 1, 3425, 210, 84, 210, 84, 462, 28, 462, 28, 924, 7, 924, 7, 3425, 1]
set_option maxRecDepth 100000 in
private def tbl7 : List ℤ := [1, 6856, 1716, 8, 8, 1716, 792, 36, 36, 792, 330, 120, 120, 330, 6856, 1, 8, 1716, 1716, 8, 36, 792, 792, 36, 120, 330, 330, 120, 1716, 8, 1, 6856, 792, 36, 8, 1716, 330, 120, 36, 792, 120, 330, 8, 1716, 6856, 1, 36, 792, 1716, 8, 120, 330, 792, 36, 330, 120, 8, 1716, 792, 36, 1, 6856, 330, 120, 8, 1716, 120, 330, 36, 792, 1716, 8, 36, 792, 6856, 1, 120, 330, 1716, 8, 330, 120, 792, 36, 792, 36, 8, 1716, 330, 120, 1, 6856, 120, 330, 8, 1716, 36, 792, 36, 792, 1716, 8, 120, 330, 6856, 1, 330, 120, 1716, 8, 792, 36, 36, 792, 330, 120, 8, 1716, 120, 330, 1, 6856, 36, 792, 8, 1716, 792, 36, 120, 330, 1716, 8, 330, 120, 6856, 1, 792, 36, 1716, 8, 330, 120, 36, 792, 120, 330, 8, 1716, 36, 792, 1, 6856, 8, 1716, 120, 330, 792, 36, 330, 120, 1716, 8, 792, 36, 6856, 1, 1716, 8, 120, 330, 120, 330, 36, 792, 36, 792, 8, 1716, 8, 1716, 1, 6856, 330, 120, 330, 120, 792, 36, 792, 36, 1716, 8, 1716, 8, 6856, 1]
set_option maxRecDepth 100000 in
private def tbl8 : List ℤ := [1, 12861, 3003, 9, 9, 3003, 1287, 45, 45, 1287, 495, 165, 165, 495, 12861, 1, 9, 3003, 3003, 9, 45, 1287, 1287, 45, 165, 495, 495, 165, 3003, 9, 1, 12861, 1287, 45, 9, 3003, 495, 165, 45, 1287, 165, 495, 9, 3003, 12861, 1, 45, 1287, 3003, 9, 165, 495, 1287, 45, 495, 165, 9, 3003, 1287, 45, 1, 12861, 495, 165, 9, 3003, 165, 495, 45, 1287, 3003, 9, 45, 1287, 12861, 1, 165, 495, 3003, 9, 495, 165, 1287, 45, 1287, 45, 9, 3003, 495, 165, 1, 12861, 165, 495, 9, 3003, 45, 1287, 45, 1287, 3003, 9, 165, 495, 12861, 1, 495, 165, 3003, 9, 1287, 45, 45, 1287, 495, 165, 9, 3003, 165, 495, 1, 12861, 45, 1287, 9, 3003, 1287, 45, 165, 495, 3003, 9, 495, 165, 12861, 1, 1287, 45, 3003, 9, 495, 165, 45, 1287, 165, 495, 9, 3003, 45, 1287, 1, 12861, 9, 3003, 165, 495, 1287, 45, 495, 165, 3003, 9, 1287, 45, 12861, 1, 3003, 9, 165, 495, 165, 495, 45, 1287, 45, 1287, 9, 3003, 9, 3003, 1, 12861, 495, 165, 495, 165, 1287, 45, 1287, 45, 3003, 9, 3003, 9, 12861, 1]

open PowerSeries OMA.S_oeis_a202049 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a202049.main := by
  obtain ⟨row, hrow, hsurj, hinj, hTR⟩ : ∃ row : Fin 14 → Fin 7 → Fin 2,
      (∀ k : Fin 14, ∀ c : Fin 5, avoids3 (row k ⟨c.1, by omega⟩) (row k ⟨c.1 + 1, by omega⟩) (row k ⟨c.1 + 2, by omega⟩)) ∧
      (∀ r : Fin 7 → Fin 2, (∀ c : Fin 5, avoids3 (r ⟨c.1, by omega⟩) (r ⟨c.1 + 1, by omega⟩) (r ⟨c.1 + 2, by omega⟩)) → ∃ k : Fin 14, r = row k) ∧
      (∀ k k' : Fin 14, row k = row k' → k = k') ∧
      (∀ d0 d1 d2 : Fin 14, (∀ c : Fin 7, avoids3 (row d0 c) (row d1 c) (row d2 c)) ↔ ((d0.val % 2 = d1.val % 2 → d1.val % 2 = d2.val % 2) ∧ ((d0.val % 2 + min 1 (d0.val / 2)) % 2 = (d1.val % 2 + min 1 (d1.val / 2)) % 2 → (d1.val % 2 + min 1 (d1.val / 2)) % 2 = (d2.val % 2 + min 1 (d2.val / 2)) % 2) ∧ ((d0.val % 2 + min 2 (d0.val / 2)) % 2 = (d1.val % 2 + min 2 (d1.val / 2)) % 2 → (d1.val % 2 + min 2 (d1.val / 2)) % 2 = (d2.val % 2 + min 2 (d2.val / 2)) % 2) ∧ ((d0.val % 2 + min 3 (d0.val / 2)) % 2 = (d1.val % 2 + min 3 (d1.val / 2)) % 2 → (d1.val % 2 + min 3 (d1.val / 2)) % 2 = (d2.val % 2 + min 3 (d2.val / 2)) % 2) ∧ ((d0.val % 2 + min 4 (d0.val / 2)) % 2 = (d1.val % 2 + min 4 (d1.val / 2)) % 2 → (d1.val % 2 + min 4 (d1.val / 2)) % 2 = (d2.val % 2 + min 4 (d2.val / 2)) % 2) ∧ ((d0.val % 2 + min 5 (d0.val / 2)) % 2 = (d1.val % 2 + min 5 (d1.val / 2)) % 2 → (d1.val % 2 + min 5 (d1.val / 2)) % 2 = (d2.val % 2 + min 5 (d2.val / 2)) % 2) ∧ ((d0.val % 2 + min 6 (d0.val / 2)) % 2 = (d1.val % 2 + min 6 (d1.val / 2)) % 2 → (d1.val % 2 + min 6 (d1.val / 2)) % 2 = (d2.val % 2 + min 6 (d2.val / 2)) % 2))) := by
    refine ⟨(fun (k : Fin 14) (c : Fin 7) => if (k.val % 2 + min c.val (k.val / 2)) % 2 = 0 then (0 : Fin 2) else 1), ?_, ?_, ?_, ?_⟩
    · unfold avoids3
      decide +kernel
    · unfold avoids3
      decide +kernel
    · decide +kernel
    · unfold avoids3
      decide +kernel
  have h0 : ∀ d0 d1 : Fin 14, (1 : ℤ) = (tbl0 : List ℤ).getD (d0.val * 14 + d1.val) 0 := by
    decide +kernel
  have hs0 : ∀ d0 d1 : Fin 14, (∑ d2 : Fin 14, (if ((d0.val % 2 = d1.val % 2 → d1.val % 2 = d2.val % 2) ∧ ((d0.val % 2 + min 1 (d0.val / 2)) % 2 = (d1.val % 2 + min 1 (d1.val / 2)) % 2 → (d1.val % 2 + min 1 (d1.val / 2)) % 2 = (d2.val % 2 + min 1 (d2.val / 2)) % 2) ∧ ((d0.val % 2 + min 2 (d0.val / 2)) % 2 = (d1.val % 2 + min 2 (d1.val / 2)) % 2 → (d1.val % 2 + min 2 (d1.val / 2)) % 2 = (d2.val % 2 + min 2 (d2.val / 2)) % 2) ∧ ((d0.val % 2 + min 3 (d0.val / 2)) % 2 = (d1.val % 2 + min 3 (d1.val / 2)) % 2 → (d1.val % 2 + min 3 (d1.val / 2)) % 2 = (d2.val % 2 + min 3 (d2.val / 2)) % 2) ∧ ((d0.val % 2 + min 4 (d0.val / 2)) % 2 = (d1.val % 2 + min 4 (d1.val / 2)) % 2 → (d1.val % 2 + min 4 (d1.val / 2)) % 2 = (d2.val % 2 + min 4 (d2.val / 2)) % 2) ∧ ((d0.val % 2 + min 5 (d0.val / 2)) % 2 = (d1.val % 2 + min 5 (d1.val / 2)) % 2 → (d1.val % 2 + min 5 (d1.val / 2)) % 2 = (d2.val % 2 + min 5 (d2.val / 2)) % 2) ∧ ((d0.val % 2 + min 6 (d0.val / 2)) % 2 = (d1.val % 2 + min 6 (d1.val / 2)) % 2 → (d1.val % 2 + min 6 (d1.val / 2)) % 2 = (d2.val % 2 + min 6 (d2.val / 2)) % 2)) then (1 : ℤ) else 0) * (tbl0 : List ℤ).getD (d1.val * 14 + d2.val) 0) = (tbl1 : List ℤ).getD (d0.val * 14 + d1.val) 0 := by
    decide +kernel
  have hs1 : ∀ d0 d1 : Fin 14, (∑ d2 : Fin 14, (if ((d0.val % 2 = d1.val % 2 → d1.val % 2 = d2.val % 2) ∧ ((d0.val % 2 + min 1 (d0.val / 2)) % 2 = (d1.val % 2 + min 1 (d1.val / 2)) % 2 → (d1.val % 2 + min 1 (d1.val / 2)) % 2 = (d2.val % 2 + min 1 (d2.val / 2)) % 2) ∧ ((d0.val % 2 + min 2 (d0.val / 2)) % 2 = (d1.val % 2 + min 2 (d1.val / 2)) % 2 → (d1.val % 2 + min 2 (d1.val / 2)) % 2 = (d2.val % 2 + min 2 (d2.val / 2)) % 2) ∧ ((d0.val % 2 + min 3 (d0.val / 2)) % 2 = (d1.val % 2 + min 3 (d1.val / 2)) % 2 → (d1.val % 2 + min 3 (d1.val / 2)) % 2 = (d2.val % 2 + min 3 (d2.val / 2)) % 2) ∧ ((d0.val % 2 + min 4 (d0.val / 2)) % 2 = (d1.val % 2 + min 4 (d1.val / 2)) % 2 → (d1.val % 2 + min 4 (d1.val / 2)) % 2 = (d2.val % 2 + min 4 (d2.val / 2)) % 2) ∧ ((d0.val % 2 + min 5 (d0.val / 2)) % 2 = (d1.val % 2 + min 5 (d1.val / 2)) % 2 → (d1.val % 2 + min 5 (d1.val / 2)) % 2 = (d2.val % 2 + min 5 (d2.val / 2)) % 2) ∧ ((d0.val % 2 + min 6 (d0.val / 2)) % 2 = (d1.val % 2 + min 6 (d1.val / 2)) % 2 → (d1.val % 2 + min 6 (d1.val / 2)) % 2 = (d2.val % 2 + min 6 (d2.val / 2)) % 2)) then (1 : ℤ) else 0) * (tbl1 : List ℤ).getD (d1.val * 14 + d2.val) 0) = (tbl2 : List ℤ).getD (d0.val * 14 + d1.val) 0 := by
    decide +kernel
  have hs2 : ∀ d0 d1 : Fin 14, (∑ d2 : Fin 14, (if ((d0.val % 2 = d1.val % 2 → d1.val % 2 = d2.val % 2) ∧ ((d0.val % 2 + min 1 (d0.val / 2)) % 2 = (d1.val % 2 + min 1 (d1.val / 2)) % 2 → (d1.val % 2 + min 1 (d1.val / 2)) % 2 = (d2.val % 2 + min 1 (d2.val / 2)) % 2) ∧ ((d0.val % 2 + min 2 (d0.val / 2)) % 2 = (d1.val % 2 + min 2 (d1.val / 2)) % 2 → (d1.val % 2 + min 2 (d1.val / 2)) % 2 = (d2.val % 2 + min 2 (d2.val / 2)) % 2) ∧ ((d0.val % 2 + min 3 (d0.val / 2)) % 2 = (d1.val % 2 + min 3 (d1.val / 2)) % 2 → (d1.val % 2 + min 3 (d1.val / 2)) % 2 = (d2.val % 2 + min 3 (d2.val / 2)) % 2) ∧ ((d0.val % 2 + min 4 (d0.val / 2)) % 2 = (d1.val % 2 + min 4 (d1.val / 2)) % 2 → (d1.val % 2 + min 4 (d1.val / 2)) % 2 = (d2.val % 2 + min 4 (d2.val / 2)) % 2) ∧ ((d0.val % 2 + min 5 (d0.val / 2)) % 2 = (d1.val % 2 + min 5 (d1.val / 2)) % 2 → (d1.val % 2 + min 5 (d1.val / 2)) % 2 = (d2.val % 2 + min 5 (d2.val / 2)) % 2) ∧ ((d0.val % 2 + min 6 (d0.val / 2)) % 2 = (d1.val % 2 + min 6 (d1.val / 2)) % 2 → (d1.val % 2 + min 6 (d1.val / 2)) % 2 = (d2.val % 2 + min 6 (d2.val / 2)) % 2)) then (1 : ℤ) else 0) * (tbl2 : List ℤ).getD (d1.val * 14 + d2.val) 0) = (tbl3 : List ℤ).getD (d0.val * 14 + d1.val) 0 := by
    decide +kernel
  have hs3 : ∀ d0 d1 : Fin 14, (∑ d2 : Fin 14, (if ((d0.val % 2 = d1.val % 2 → d1.val % 2 = d2.val % 2) ∧ ((d0.val % 2 + min 1 (d0.val / 2)) % 2 = (d1.val % 2 + min 1 (d1.val / 2)) % 2 → (d1.val % 2 + min 1 (d1.val / 2)) % 2 = (d2.val % 2 + min 1 (d2.val / 2)) % 2) ∧ ((d0.val % 2 + min 2 (d0.val / 2)) % 2 = (d1.val % 2 + min 2 (d1.val / 2)) % 2 → (d1.val % 2 + min 2 (d1.val / 2)) % 2 = (d2.val % 2 + min 2 (d2.val / 2)) % 2) ∧ ((d0.val % 2 + min 3 (d0.val / 2)) % 2 = (d1.val % 2 + min 3 (d1.val / 2)) % 2 → (d1.val % 2 + min 3 (d1.val / 2)) % 2 = (d2.val % 2 + min 3 (d2.val / 2)) % 2) ∧ ((d0.val % 2 + min 4 (d0.val / 2)) % 2 = (d1.val % 2 + min 4 (d1.val / 2)) % 2 → (d1.val % 2 + min 4 (d1.val / 2)) % 2 = (d2.val % 2 + min 4 (d2.val / 2)) % 2) ∧ ((d0.val % 2 + min 5 (d0.val / 2)) % 2 = (d1.val % 2 + min 5 (d1.val / 2)) % 2 → (d1.val % 2 + min 5 (d1.val / 2)) % 2 = (d2.val % 2 + min 5 (d2.val / 2)) % 2) ∧ ((d0.val % 2 + min 6 (d0.val / 2)) % 2 = (d1.val % 2 + min 6 (d1.val / 2)) % 2 → (d1.val % 2 + min 6 (d1.val / 2)) % 2 = (d2.val % 2 + min 6 (d2.val / 2)) % 2)) then (1 : ℤ) else 0) * (tbl3 : List ℤ).getD (d1.val * 14 + d2.val) 0) = (tbl4 : List ℤ).getD (d0.val * 14 + d1.val) 0 := by
    decide +kernel
  have hs4 : ∀ d0 d1 : Fin 14, (∑ d2 : Fin 14, (if ((d0.val % 2 = d1.val % 2 → d1.val % 2 = d2.val % 2) ∧ ((d0.val % 2 + min 1 (d0.val / 2)) % 2 = (d1.val % 2 + min 1 (d1.val / 2)) % 2 → (d1.val % 2 + min 1 (d1.val / 2)) % 2 = (d2.val % 2 + min 1 (d2.val / 2)) % 2) ∧ ((d0.val % 2 + min 2 (d0.val / 2)) % 2 = (d1.val % 2 + min 2 (d1.val / 2)) % 2 → (d1.val % 2 + min 2 (d1.val / 2)) % 2 = (d2.val % 2 + min 2 (d2.val / 2)) % 2) ∧ ((d0.val % 2 + min 3 (d0.val / 2)) % 2 = (d1.val % 2 + min 3 (d1.val / 2)) % 2 → (d1.val % 2 + min 3 (d1.val / 2)) % 2 = (d2.val % 2 + min 3 (d2.val / 2)) % 2) ∧ ((d0.val % 2 + min 4 (d0.val / 2)) % 2 = (d1.val % 2 + min 4 (d1.val / 2)) % 2 → (d1.val % 2 + min 4 (d1.val / 2)) % 2 = (d2.val % 2 + min 4 (d2.val / 2)) % 2) ∧ ((d0.val % 2 + min 5 (d0.val / 2)) % 2 = (d1.val % 2 + min 5 (d1.val / 2)) % 2 → (d1.val % 2 + min 5 (d1.val / 2)) % 2 = (d2.val % 2 + min 5 (d2.val / 2)) % 2) ∧ ((d0.val % 2 + min 6 (d0.val / 2)) % 2 = (d1.val % 2 + min 6 (d1.val / 2)) % 2 → (d1.val % 2 + min 6 (d1.val / 2)) % 2 = (d2.val % 2 + min 6 (d2.val / 2)) % 2)) then (1 : ℤ) else 0) * (tbl4 : List ℤ).getD (d1.val * 14 + d2.val) 0) = (tbl5 : List ℤ).getD (d0.val * 14 + d1.val) 0 := by
    decide +kernel
  have hs5 : ∀ d0 d1 : Fin 14, (∑ d2 : Fin 14, (if ((d0.val % 2 = d1.val % 2 → d1.val % 2 = d2.val % 2) ∧ ((d0.val % 2 + min 1 (d0.val / 2)) % 2 = (d1.val % 2 + min 1 (d1.val / 2)) % 2 → (d1.val % 2 + min 1 (d1.val / 2)) % 2 = (d2.val % 2 + min 1 (d2.val / 2)) % 2) ∧ ((d0.val % 2 + min 2 (d0.val / 2)) % 2 = (d1.val % 2 + min 2 (d1.val / 2)) % 2 → (d1.val % 2 + min 2 (d1.val / 2)) % 2 = (d2.val % 2 + min 2 (d2.val / 2)) % 2) ∧ ((d0.val % 2 + min 3 (d0.val / 2)) % 2 = (d1.val % 2 + min 3 (d1.val / 2)) % 2 → (d1.val % 2 + min 3 (d1.val / 2)) % 2 = (d2.val % 2 + min 3 (d2.val / 2)) % 2) ∧ ((d0.val % 2 + min 4 (d0.val / 2)) % 2 = (d1.val % 2 + min 4 (d1.val / 2)) % 2 → (d1.val % 2 + min 4 (d1.val / 2)) % 2 = (d2.val % 2 + min 4 (d2.val / 2)) % 2) ∧ ((d0.val % 2 + min 5 (d0.val / 2)) % 2 = (d1.val % 2 + min 5 (d1.val / 2)) % 2 → (d1.val % 2 + min 5 (d1.val / 2)) % 2 = (d2.val % 2 + min 5 (d2.val / 2)) % 2) ∧ ((d0.val % 2 + min 6 (d0.val / 2)) % 2 = (d1.val % 2 + min 6 (d1.val / 2)) % 2 → (d1.val % 2 + min 6 (d1.val / 2)) % 2 = (d2.val % 2 + min 6 (d2.val / 2)) % 2)) then (1 : ℤ) else 0) * (tbl5 : List ℤ).getD (d1.val * 14 + d2.val) 0) = (tbl6 : List ℤ).getD (d0.val * 14 + d1.val) 0 := by
    decide +kernel
  have hs6 : ∀ d0 d1 : Fin 14, (∑ d2 : Fin 14, (if ((d0.val % 2 = d1.val % 2 → d1.val % 2 = d2.val % 2) ∧ ((d0.val % 2 + min 1 (d0.val / 2)) % 2 = (d1.val % 2 + min 1 (d1.val / 2)) % 2 → (d1.val % 2 + min 1 (d1.val / 2)) % 2 = (d2.val % 2 + min 1 (d2.val / 2)) % 2) ∧ ((d0.val % 2 + min 2 (d0.val / 2)) % 2 = (d1.val % 2 + min 2 (d1.val / 2)) % 2 → (d1.val % 2 + min 2 (d1.val / 2)) % 2 = (d2.val % 2 + min 2 (d2.val / 2)) % 2) ∧ ((d0.val % 2 + min 3 (d0.val / 2)) % 2 = (d1.val % 2 + min 3 (d1.val / 2)) % 2 → (d1.val % 2 + min 3 (d1.val / 2)) % 2 = (d2.val % 2 + min 3 (d2.val / 2)) % 2) ∧ ((d0.val % 2 + min 4 (d0.val / 2)) % 2 = (d1.val % 2 + min 4 (d1.val / 2)) % 2 → (d1.val % 2 + min 4 (d1.val / 2)) % 2 = (d2.val % 2 + min 4 (d2.val / 2)) % 2) ∧ ((d0.val % 2 + min 5 (d0.val / 2)) % 2 = (d1.val % 2 + min 5 (d1.val / 2)) % 2 → (d1.val % 2 + min 5 (d1.val / 2)) % 2 = (d2.val % 2 + min 5 (d2.val / 2)) % 2) ∧ ((d0.val % 2 + min 6 (d0.val / 2)) % 2 = (d1.val % 2 + min 6 (d1.val / 2)) % 2 → (d1.val % 2 + min 6 (d1.val / 2)) % 2 = (d2.val % 2 + min 6 (d2.val / 2)) % 2)) then (1 : ℤ) else 0) * (tbl6 : List ℤ).getD (d1.val * 14 + d2.val) 0) = (tbl7 : List ℤ).getD (d0.val * 14 + d1.val) 0 := by
    decide +kernel
  have hs7 : ∀ d0 d1 : Fin 14, (∑ d2 : Fin 14, (if ((d0.val % 2 = d1.val % 2 → d1.val % 2 = d2.val % 2) ∧ ((d0.val % 2 + min 1 (d0.val / 2)) % 2 = (d1.val % 2 + min 1 (d1.val / 2)) % 2 → (d1.val % 2 + min 1 (d1.val / 2)) % 2 = (d2.val % 2 + min 1 (d2.val / 2)) % 2) ∧ ((d0.val % 2 + min 2 (d0.val / 2)) % 2 = (d1.val % 2 + min 2 (d1.val / 2)) % 2 → (d1.val % 2 + min 2 (d1.val / 2)) % 2 = (d2.val % 2 + min 2 (d2.val / 2)) % 2) ∧ ((d0.val % 2 + min 3 (d0.val / 2)) % 2 = (d1.val % 2 + min 3 (d1.val / 2)) % 2 → (d1.val % 2 + min 3 (d1.val / 2)) % 2 = (d2.val % 2 + min 3 (d2.val / 2)) % 2) ∧ ((d0.val % 2 + min 4 (d0.val / 2)) % 2 = (d1.val % 2 + min 4 (d1.val / 2)) % 2 → (d1.val % 2 + min 4 (d1.val / 2)) % 2 = (d2.val % 2 + min 4 (d2.val / 2)) % 2) ∧ ((d0.val % 2 + min 5 (d0.val / 2)) % 2 = (d1.val % 2 + min 5 (d1.val / 2)) % 2 → (d1.val % 2 + min 5 (d1.val / 2)) % 2 = (d2.val % 2 + min 5 (d2.val / 2)) % 2) ∧ ((d0.val % 2 + min 6 (d0.val / 2)) % 2 = (d1.val % 2 + min 6 (d1.val / 2)) % 2 → (d1.val % 2 + min 6 (d1.val / 2)) % 2 = (d2.val % 2 + min 6 (d2.val / 2)) % 2)) then (1 : ℤ) else 0) * (tbl7 : List ℤ).getD (d1.val * 14 + d2.val) 0) = (tbl8 : List ℤ).getD (d0.val * 14 + d1.val) 0 := by
    decide +kernel
  have hbase : ∀ d0 d1 : Fin 14, (1 : ℤ) * (tbl8 : List ℤ).getD (d0.val * 14 + d1.val) 0 + (-8 : ℤ) * (tbl7 : List ℤ).getD (d0.val * 14 + d1.val) 0 + (28 : ℤ) * (tbl6 : List ℤ).getD (d0.val * 14 + d1.val) 0 + (-56 : ℤ) * (tbl5 : List ℤ).getD (d0.val * 14 + d1.val) 0 + (70 : ℤ) * (tbl4 : List ℤ).getD (d0.val * 14 + d1.val) 0 + (-56 : ℤ) * (tbl3 : List ℤ).getD (d0.val * 14 + d1.val) 0 + (28 : ℤ) * (tbl2 : List ℤ).getD (d0.val * 14 + d1.val) 0 + (-8 : ℤ) * (tbl1 : List ℤ).getD (d0.val * 14 + d1.val) 0 + (1 : ℤ) * (tbl0 : List ℤ).getD (d0.val * 14 + d1.val) 0 = 0 := by
    decide +kernel
  have hsum1 : (∑ p : Fin 14 × Fin 14, (tbl1 : List ℤ).getD (p.1.val * 14 + p.2.val) 0) = 966 := by
    decide +kernel
  have hsum2 : (∑ p : Fin 14 × Fin 14, (tbl2 : List ℤ).getD (p.1.val * 14 + p.2.val) 0) = 3304 := by
    decide +kernel
  have hsum3 : (∑ p : Fin 14 × Fin 14, (tbl3 : List ℤ).getD (p.1.val * 14 + p.2.val) 0) = 9170 := by
    decide +kernel
  have hsum4 : (∑ p : Fin 14 × Fin 14, (tbl4 : List ℤ).getD (p.1.val * 14 + p.2.val) 0) = 22092 := by
    decide +kernel
  have hsum5 : (∑ p : Fin 14 × Fin 14, (tbl5 : List ℤ).getD (p.1.val * 14 + p.2.val) 0) = 47950 := by
    decide +kernel
  have hsum6 : (∑ p : Fin 14 × Fin 14, (tbl6 : List ℤ).getD (p.1.val * 14 + p.2.val) 0) = 95984 := by
    decide +kernel
  have hsum7 : (∑ p : Fin 14 × Fin 14, (tbl7 : List ℤ).getD (p.1.val * 14 + p.2.val) 0) = 180054 := by
    decide +kernel
  have hsum8 : (∑ p : Fin 14 × Fin 14, (tbl8 : List ℤ).getD (p.1.val * 14 + p.2.val) 0) = 320180 := by
    decide +kernel
  classical
  obtain ⟨TriOK, hTri⟩ : ∃ T : Fin 14 → Fin 14 → Fin 14 → Prop, T = fun u v w =>
      ∀ c : Fin 7, avoids3 (row u c) (row v c) (row w c) := ⟨_, rfl⟩
  obtain ⟨Good, hGood⟩ : ∃ G : ∀ L : ℕ, (Fin L → Fin 14) → Prop, G = fun L x =>
      ∀ i j l : Fin L, (j : ℕ) = i + 1 → (l : ℕ) = j + 1 → TriOK (x i) (x j) (x l) := ⟨_, rfl⟩
  have hR : ∀ d0 d1 d2 : Fin 14, TriOK d0 d1 d2 ↔ ((d0.val % 2 = d1.val % 2 → d1.val % 2 = d2.val % 2) ∧ ((d0.val % 2 + min 1 (d0.val / 2)) % 2 = (d1.val % 2 + min 1 (d1.val / 2)) % 2 → (d1.val % 2 + min 1 (d1.val / 2)) % 2 = (d2.val % 2 + min 1 (d2.val / 2)) % 2) ∧ ((d0.val % 2 + min 2 (d0.val / 2)) % 2 = (d1.val % 2 + min 2 (d1.val / 2)) % 2 → (d1.val % 2 + min 2 (d1.val / 2)) % 2 = (d2.val % 2 + min 2 (d2.val / 2)) % 2) ∧ ((d0.val % 2 + min 3 (d0.val / 2)) % 2 = (d1.val % 2 + min 3 (d1.val / 2)) % 2 → (d1.val % 2 + min 3 (d1.val / 2)) % 2 = (d2.val % 2 + min 3 (d2.val / 2)) % 2) ∧ ((d0.val % 2 + min 4 (d0.val / 2)) % 2 = (d1.val % 2 + min 4 (d1.val / 2)) % 2 → (d1.val % 2 + min 4 (d1.val / 2)) % 2 = (d2.val % 2 + min 4 (d2.val / 2)) % 2) ∧ ((d0.val % 2 + min 5 (d0.val / 2)) % 2 = (d1.val % 2 + min 5 (d1.val / 2)) % 2 → (d1.val % 2 + min 5 (d1.val / 2)) % 2 = (d2.val % 2 + min 5 (d2.val / 2)) % 2) ∧ ((d0.val % 2 + min 6 (d0.val / 2)) % 2 = (d1.val % 2 + min 6 (d1.val / 2)) % 2 → (d1.val % 2 + min 6 (d1.val / 2)) % 2 = (d2.val % 2 + min 6 (d2.val / 2)) % 2)) := by
    intro d0 d1 d2
    rw [hTri]
    exact hTR d0 d1 d2
  have hcard : ∀ n : ℕ, a (n + 1) =
      (Finset.univ.filter (fun y : Fin (n + 1 + 2) → Fin 14 => Good (n + 1 + 2) y)).card := by
    intro n
    unfold a
    rw [if_neg (by omega : ¬ (n + 1 = 0)), Fintype.card_subtype]
    symm
    refine Finset.card_bij (fun y _ => fun i => row (y i)) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hGood, hTri] at hy ⊢
      unfold isValid
      exact ⟨fun r c => hrow (y r) c, fun c r =>
        hy ⟨r.1, by omega⟩ ⟨r.1 + 1, by omega⟩ ⟨r.1 + 2, by omega⟩ rfl rfl c⟩
    · intro y1 _ y2 _ h
      funext i
      exact hinj _ _ (congrFun h i)
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
      unfold isValid at hA
      obtain ⟨hA1, hA2⟩ := hA
      choose y hy using fun i => hsurj (A i) (hA1 i)
      refine ⟨y, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hGood, hTri]
        intro i j l h1 h2 c
        have e1 : (⟨i.1 + 1, by omega⟩ : Fin (n + 1 + 2)) = j := Fin.ext h1.symm
        have e2 : (⟨i.1 + 2, by omega⟩ : Fin (n + 1 + 2)) = l := Fin.ext (by rw [h2, h1])
        have := hA2 c ⟨i.1, by omega⟩
        rw [e1, e2] at this
        rw [← hy i, ← hy j, ← hy l]
        exact this
      · funext i
        exact (hy i).symm
  have Lcons : ∀ (n : ℕ) (u : Fin 14) (y : Fin (n + 2) → Fin 14),
      Good (n + 1 + 2) (Fin.cons u y : Fin (n + 1 + 2) → Fin 14) ↔
        TriOK u (y 0) (y (Fin.succ 0)) ∧ Good (n + 2) y := by
    intro n u y
    simp only [hGood]
    constructor
    · intro h
      refine ⟨?_, fun i j l h1 h2 => ?_⟩
      · exact h 0 (Fin.succ 0) (Fin.succ (Fin.succ 0)) (by simp) (by simp)
      · exact h i.succ j.succ l.succ (by simp [h1]) (by simp [h2])
    · rintro ⟨h0, hy⟩ i j l h1 h2
      induction j using Fin.cases with
      | zero => simp at h1
      | succ j' =>
        induction l using Fin.cases with
        | zero => simp at h2
        | succ l' =>
          induction i using Fin.cases with
          | zero =>
            have hj : j' = 0 := Fin.ext (by simpa using h1)
            subst hj
            have hl : l' = Fin.succ 0 := Fin.ext (by simpa using h2)
            subst hl
            exact h0
          | succ i' =>
            exact hy i' j' l' (by simpa using h1) (by simpa using h2)
  obtain ⟨c, hc⟩ : ∃ c : ℕ → Fin 14 → Fin 14 → ℤ, c = fun n u v =>
      ((Finset.univ.filter (fun x : Fin (n + 2) → Fin 14 =>
        Good (n + 2) x ∧ x 0 = u ∧ x (Fin.succ 0) = v)).card : ℤ) := ⟨_, rfl⟩
  have L1 : ∀ n : ℕ, (a (n + 1) : ℤ) = ∑ p : Fin 14 × Fin 14, c (n + 1) p.1 p.2 := by
    intro n
    rw [hcard, Finset.card_eq_sum_card_fiberwise (f := fun x => (x 0, x (Fin.succ 0))) (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)), hc]
    push_cast
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Finset.filter_filter]
    congr 2
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]
  have L2 : ∀ u v : Fin 14, c 0 u v = 1 := by
    intro u v
    rw [hc]
    beta_reduce
    have : (Finset.univ.filter (fun x : Fin (0 + 2) → Fin 14 =>
        Good (0 + 2) x ∧ x 0 = u ∧ x (Fin.succ 0) = v)) =
        {(Fin.cons u (fun _ => v) : Fin (0 + 2) → Fin 14)} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨-, hx0, hx1⟩
        funext i
        refine Fin.cases ?_ (fun i' => ?_) i
        · simpa using hx0
        · have hi : i' = 0 := Fin.ext (by omega)
          rw [hi]
          simpa using hx1
      · rintro rfl
        refine ⟨?_, by simp, by simp⟩
        simp only [hGood]
        intro i j l h1 h2
        omega
    rw [this]
    simp
  have L3 : ∀ (n : ℕ) (u v : Fin 14), c (n + 1) u v =
      ∑ w : Fin 14, (if TriOK u v w then 1 else 0) * c n v w := by
    intro n u v
    rw [hc]
    simp only
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x => x (Fin.succ (Fin.succ 0))) (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
    push_cast
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [Finset.filter_filter]
    split_ifs with h
    · rw [one_mul]
      congr 1
      refine Finset.card_nbij' (fun x => Fin.tail x) (fun y => Fin.cons u y) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
        obtain ⟨⟨hg, h0, h1⟩, h2⟩ := hx
        rw [← Fin.cons_self_tail x, h0] at hg
        exact ⟨((Lcons n u _).mp hg).2, h1, h2⟩
      · intro y hy
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
        obtain ⟨hg, h0, h1⟩ := hy
        refine ⟨⟨(Lcons n u y).mpr ⟨by rw [h0, h1]; exact h, hg⟩, rfl, h0⟩, h1⟩
      · intro x hx
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
        obtain ⟨⟨hg, h0, h1⟩, h2⟩ := hx
        show Fin.cons u (Fin.tail x) = x
        rw [← h0]
        exact Fin.cons_self_tail x
      · intro y hy
        simp
    · rw [zero_mul]
      have : (Finset.univ.filter (fun x : Fin (n + 1 + 2) → Fin 14 =>
          (Good (n + 1 + 2) x ∧ x 0 = u ∧ x (Fin.succ 0) = v) ∧ x (Fin.succ (Fin.succ 0)) = w)) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨⟨hg, h0, h1⟩, h2⟩
        rw [← Fin.cons_self_tail x, h0] at hg
        have := ((Lcons n u _).mp hg).1
        exact h (by rw [← h1, ← h2]; exact this)
      rw [this]
      simp
  have hT0 : ∀ d0 d1 : Fin 14, c 0 d0 d1 = (tbl0 : List ℤ).getD (d0.val * 14 + d1.val) 0 := by
    intro d0 d1
    rw [L2]
    exact h0 d0 d1
  have hT1 : ∀ d0 d1 : Fin 14, c 1 d0 d1 = (tbl1 : List ℤ).getD (d0.val * 14 + d1.val) 0 := by
    intro d0 d1
    rw [show c 1 = c (0 + 1) from rfl, L3]
    simp only [hR, hT0]
    exact hs0 d0 d1
  have hT2 : ∀ d0 d1 : Fin 14, c 2 d0 d1 = (tbl2 : List ℤ).getD (d0.val * 14 + d1.val) 0 := by
    intro d0 d1
    rw [show c 2 = c (1 + 1) from rfl, L3]
    simp only [hR, hT1]
    exact hs1 d0 d1
  have hT3 : ∀ d0 d1 : Fin 14, c 3 d0 d1 = (tbl3 : List ℤ).getD (d0.val * 14 + d1.val) 0 := by
    intro d0 d1
    rw [show c 3 = c (2 + 1) from rfl, L3]
    simp only [hR, hT2]
    exact hs2 d0 d1
  have hT4 : ∀ d0 d1 : Fin 14, c 4 d0 d1 = (tbl4 : List ℤ).getD (d0.val * 14 + d1.val) 0 := by
    intro d0 d1
    rw [show c 4 = c (3 + 1) from rfl, L3]
    simp only [hR, hT3]
    exact hs3 d0 d1
  have hT5 : ∀ d0 d1 : Fin 14, c 5 d0 d1 = (tbl5 : List ℤ).getD (d0.val * 14 + d1.val) 0 := by
    intro d0 d1
    rw [show c 5 = c (4 + 1) from rfl, L3]
    simp only [hR, hT4]
    exact hs4 d0 d1
  have hT6 : ∀ d0 d1 : Fin 14, c 6 d0 d1 = (tbl6 : List ℤ).getD (d0.val * 14 + d1.val) 0 := by
    intro d0 d1
    rw [show c 6 = c (5 + 1) from rfl, L3]
    simp only [hR, hT5]
    exact hs5 d0 d1
  have hT7 : ∀ d0 d1 : Fin 14, c 7 d0 d1 = (tbl7 : List ℤ).getD (d0.val * 14 + d1.val) 0 := by
    intro d0 d1
    rw [show c 7 = c (6 + 1) from rfl, L3]
    simp only [hR, hT6]
    exact hs6 d0 d1
  have hT8 : ∀ d0 d1 : Fin 14, c 8 d0 d1 = (tbl8 : List ℤ).getD (d0.val * 14 + d1.val) 0 := by
    intro d0 d1
    rw [show c 8 = c (7 + 1) from rfl, L3]
    simp only [hR, hT7]
    exact hs7 d0 d1
  have hrec : ∀ (n : ℕ) (u v : Fin 14), (1 : ℤ) * c (n + 8) u v + (-8 : ℤ) * c (n + 7) u v + (28 : ℤ) * c (n + 6) u v + (-56 : ℤ) * c (n + 5) u v + (70 : ℤ) * c (n + 4) u v + (-56 : ℤ) * c (n + 3) u v + (28 : ℤ) * c (n + 2) u v + (-8 : ℤ) * c (n + 1) u v + (1 : ℤ) * c (n + 0) u v = 0 := by
    intro n
    induction n with
    | zero =>
      intro u v
      simp only [Nat.zero_add, hT0, hT1, hT2, hT3, hT4, hT5, hT6, hT7, hT8]
      exact hbase _ _
    | succ n ih =>
      intro u v
      show (1 : ℤ) * c (n + 8 + 1) u v + (-8 : ℤ) * c (n + 7 + 1) u v + (28 : ℤ) * c (n + 6 + 1) u v + (-56 : ℤ) * c (n + 5 + 1) u v + (70 : ℤ) * c (n + 4 + 1) u v + (-56 : ℤ) * c (n + 3 + 1) u v + (28 : ℤ) * c (n + 2 + 1) u v + (-8 : ℤ) * c (n + 1 + 1) u v + (1 : ℤ) * c (n + 0 + 1) u v = 0
      rw [L3 (n + 8) u v, L3 (n + 7) u v, L3 (n + 6) u v, L3 (n + 5) u v, L3 (n + 4) u v, L3 (n + 3) u v, L3 (n + 2) u v, L3 (n + 1) u v, L3 (n + 0) u v]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero (fun w _ => ?_)
      have := ih v w
      generalize (if TriOK u v w then (1 : ℤ) else 0) = m
      linear_combination m * this
  have hA : ∀ n : ℕ, (1 : ℤ) * (a (n + 8 + 1) : ℤ) + (-8 : ℤ) * (a (n + 7 + 1) : ℤ) + (28 : ℤ) * (a (n + 6 + 1) : ℤ) + (-56 : ℤ) * (a (n + 5 + 1) : ℤ) + (70 : ℤ) * (a (n + 4 + 1) : ℤ) + (-56 : ℤ) * (a (n + 3 + 1) : ℤ) + (28 : ℤ) * (a (n + 2 + 1) : ℤ) + (-8 : ℤ) * (a (n + 1 + 1) : ℤ) + (1 : ℤ) * (a (n + 0 + 1) : ℤ) = 0 := by
    intro n
    rw [L1 (n + 8), L1 (n + 7), L1 (n + 6), L1 (n + 5), L1 (n + 4), L1 (n + 3), L1 (n + 2), L1 (n + 1), L1 (n + 0)]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero (fun p _ => hrec (n + 1) p.1 p.2)
  have ha1 : (a 1 : ℤ) = 966 := by
    rw [show a 1 = a (0 + 1) from rfl, L1]
    simp only [Nat.reduceAdd, hT1]
    exact hsum1
  have ha2 : (a 2 : ℤ) = 3304 := by
    rw [show a 2 = a (1 + 1) from rfl, L1]
    simp only [Nat.reduceAdd, hT2]
    exact hsum2
  have ha3 : (a 3 : ℤ) = 9170 := by
    rw [show a 3 = a (2 + 1) from rfl, L1]
    simp only [Nat.reduceAdd, hT3]
    exact hsum3
  have ha4 : (a 4 : ℤ) = 22092 := by
    rw [show a 4 = a (3 + 1) from rfl, L1]
    simp only [Nat.reduceAdd, hT4]
    exact hsum4
  have ha5 : (a 5 : ℤ) = 47950 := by
    rw [show a 5 = a (4 + 1) from rfl, L1]
    simp only [Nat.reduceAdd, hT5]
    exact hsum5
  have ha6 : (a 6 : ℤ) = 95984 := by
    rw [show a 6 = a (5 + 1) from rfl, L1]
    simp only [Nat.reduceAdd, hT6]
    exact hsum6
  have ha7 : (a 7 : ℤ) = 180054 := by
    rw [show a 7 = a (6 + 1) from rfl, L1]
    simp only [Nat.reduceAdd, hT7]
    exact hsum7
  have ha8 : (a 8 : ℤ) = 320180 := by
    rw [show a 8 = a (7 + 1) from rfl, L1]
    simp only [Nat.reduceAdd, hT8]
    exact hsum8
  have ha0 : a 0 = 0 := by
    unfold a
    simp
  clear hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hsum1 hsum2 hsum3 hsum4 hsum5 hsum6 hsum7 hsum8 hT0 hT1 hT2 hT3 hT4 hT5 hT6 hT7 hT8 hbase h0 hR hTR hrec L1 L2 L3 Lcons hc hcard hrow hsurj hinj hGood hTri
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℚ, f = fun n => if n = 0 then (0 : ℚ) else (a n : ℚ) := ⟨_, rfl⟩
  have hf0 : f 0 = 0 := by rw [hf]; simp
  have hf1 : f 1 = 966 := by
    rw [hf]
    simp only [show ¬ ((1 : ℕ) = 0) by norm_num, if_false]
    exact_mod_cast ha1
  have hf2 : f 2 = 3304 := by
    rw [hf]
    simp only [show ¬ ((2 : ℕ) = 0) by norm_num, if_false]
    exact_mod_cast ha2
  have hf3 : f 3 = 9170 := by
    rw [hf]
    simp only [show ¬ ((3 : ℕ) = 0) by norm_num, if_false]
    exact_mod_cast ha3
  have hf4 : f 4 = 22092 := by
    rw [hf]
    simp only [show ¬ ((4 : ℕ) = 0) by norm_num, if_false]
    exact_mod_cast ha4
  have hf5 : f 5 = 47950 := by
    rw [hf]
    simp only [show ¬ ((5 : ℕ) = 0) by norm_num, if_false]
    exact_mod_cast ha5
  have hf6 : f 6 = 95984 := by
    rw [hf]
    simp only [show ¬ ((6 : ℕ) = 0) by norm_num, if_false]
    exact_mod_cast ha6
  have hf7 : f 7 = 180054 := by
    rw [hf]
    simp only [show ¬ ((7 : ℕ) = 0) by norm_num, if_false]
    exact_mod_cast ha7
  have hf8 : f 8 = 320180 := by
    rw [hf]
    simp only [show ¬ ((8 : ℕ) = 0) by norm_num, if_false]
    exact_mod_cast ha8
  have hfr : ∀ m : ℕ, (1 : ℚ) * f (m + 9) + (-8 : ℚ) * f (m + 8) + (28 : ℚ) * f (m + 7) + (-56 : ℚ) * f (m + 6) + (70 : ℚ) * f (m + 5) + (-56 : ℚ) * f (m + 4) + (28 : ℚ) * f (m + 3) + (-8 : ℚ) * f (m + 2) + (1 : ℚ) * f (m + 1) = 0 := by
    intro m
    rw [hf]
    simp only [show ∀ k : ℕ, ¬ (m + (k + 1) = 0) from fun k => by omega, if_false]
    have := hA (m + 0)
    simp only [Nat.add_assoc, Nat.reduceAdd, Nat.add_zero] at this
    exact_mod_cast this
  have key : C (1 : ℚ) * (X ^ 0 * PowerSeries.mk f) + C (-8 : ℚ) * (X ^ 1 * PowerSeries.mk f) + C (28 : ℚ) * (X ^ 2 * PowerSeries.mk f) + C (-56 : ℚ) * (X ^ 3 * PowerSeries.mk f) + C (70 : ℚ) * (X ^ 4 * PowerSeries.mk f) + C (-56 : ℚ) * (X ^ 5 * PowerSeries.mk f) + C (28 : ℚ) * (X ^ 6 * PowerSeries.mk f) + C (-8 : ℚ) * (X ^ 7 * PowerSeries.mk f) + C (1 : ℚ) * (X ^ 8 * PowerSeries.mk f) = C (966 : ℚ) * X ^ 1 + C (-4424 : ℚ) * X ^ 2 + C (9786 : ℚ) * X ^ 3 + C (-12852 : ℚ) * X ^ 4 + C (10570 : ℚ) * X ^ 5 + C (-5376 : ℚ) * X ^ 6 + C (1554 : ℚ) * X ^ 7 + C (-196 : ℚ) * X ^ 8 := by
    ext n
    simp only [map_add, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_mk]
    rcases Nat.lt_or_ge n 9 with h | h
    · interval_cases n <;> norm_num [hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
      have c0 : 0 ≤ m + 9 := by omega
      have e0 : m + 9 - 0 = m + 9 := by omega
      have c1 : 1 ≤ m + 9 := by omega
      have e1 : m + 9 - 1 = m + 8 := by omega
      have c2 : 2 ≤ m + 9 := by omega
      have e2 : m + 9 - 2 = m + 7 := by omega
      have c3 : 3 ≤ m + 9 := by omega
      have e3 : m + 9 - 3 = m + 6 := by omega
      have c4 : 4 ≤ m + 9 := by omega
      have e4 : m + 9 - 4 = m + 5 := by omega
      have c5 : 5 ≤ m + 9 := by omega
      have e5 : m + 9 - 5 = m + 4 := by omega
      have c6 : 6 ≤ m + 9 := by omega
      have e6 : m + 9 - 6 = m + 3 := by omega
      have c7 : 7 ≤ m + 9 := by omega
      have e7 : m + 9 - 7 = m + 2 := by omega
      have c8 : 8 ≤ m + 9 := by omega
      have e8 : m + 9 - 8 = m + 1 := by omega
      have d1 : ¬ (m + 9 = 1) := by omega
      have d2 : ¬ (m + 9 = 2) := by omega
      have d3 : ¬ (m + 9 = 3) := by omega
      have d4 : ¬ (m + 9 = 4) := by omega
      have d5 : ¬ (m + 9 = 5) := by omega
      have d6 : ¬ (m + 9 = 6) := by omega
      have d7 : ¬ (m + 9 = 7) := by omega
      have d8 : ¬ (m + 9 = 8) := by omega
      simp only [if_pos c0, e0, if_pos c1, e1, if_pos c2, e2, if_pos c3, e3, if_pos c4, e4, if_pos c5, e5, if_pos c6, e6, if_pos c7, e7, if_pos c8, e8, if_neg d1, if_neg d2, if_neg d3, if_neg d4, if_neg d5, if_neg d6, if_neg d7, if_neg d8]
      linear_combination hfr m
  simp only [map_neg, map_ofNat, map_one] at key
  have hfa : (fun n : ℕ => (a n : ℚ)) = f := by
    rw [hf]
    funext n
    split_ifs with h
    · rw [h, ha0]
      simp
    · rfl
  refine ⟨?_, ?_⟩
  · rw [hfa]
    linear_combination key
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
    have := hA m
    rw [show m + 9 - 1 = m + 8 from rfl, show m + 9 - 2 = m + 7 from rfl, show m + 9 - 3 = m + 6 from rfl, show m + 9 - 4 = m + 5 from rfl, show m + 9 - 5 = m + 4 from rfl, show m + 9 - 6 = m + 3 from rfl, show m + 9 - 7 = m + 2 from rfl, show m + 9 - 8 = m + 1 from rfl]
    simp only [Nat.add_assoc, Nat.reduceAdd, Nat.add_zero] at this
    linear_combination this
