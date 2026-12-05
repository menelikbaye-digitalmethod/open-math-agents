import OMAReductions.R_oeis_a261176_R1
import Mathlib

namespace A261176H1
open OMA.S_oeis_a261176

def tb (n : ℕ) (L : List ℕ) : Fin n × Fin n → ℕ := fun p => L.getD (p.1.val * n + p.2.val) 0

theorem w (n : ℕ) (L : List ℕ)
    (h1 : Function.Injective (tb n L)) (h2 : ∀ p, 1 ≤ tb n L p ∧ tb n L p ≤ n ^ 2)
    (h3 : cost n (tb n L) ≤ data.getD (n - 1) 0) :
    ∃ f : Fin n × Fin n → ℕ, Function.Injective f ∧
      (∀ p, 1 ≤ f p ∧ f p ≤ n ^ 2) ∧ cost n f ≤ data.getD (n - 1) 0 :=
  ⟨tb n L, h1, h2, h3⟩

end A261176H1

open A261176H1 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a261176_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact w 1 [1] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact w 2 [3, 1, 2, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact w 3 [8, 2, 7, 4, 6, 9, 1, 3, 5] (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  · exact w 4 [13, 7, 1, 11, 2, 14, 10, 5, 4, 12, 6, 15, 16, 8, 3, 9] (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact w 5 [19, 9, 21, 7, 1, 3, 18, 6, 14, 23, 15, 12, 24, 4, 17, 25, 20, 16, 8, 13, 5, 10,
      2, 22, 11] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact w 6 [23, 7, 35, 5, 25, 31, 13, 14, 21, 10, 15, 1, 26, 28, 20, 30, 27, 3, 4, 8, 12, 36,
      18, 9, 32, 16, 24, 6, 33, 19, 17, 34, 2, 22, 11, 29] (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
