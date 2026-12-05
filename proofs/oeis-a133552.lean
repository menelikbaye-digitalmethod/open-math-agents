import OMAStatements.S_oeis_a133552
import Mathlib

namespace OMA.S_oeis_a133552

def V : ℕ → List ℤ
  | 0 => (List.finRange 32).map (count 0)
  | k + 1 => (List.finRange 32).map (step fun t => (V k).getD t 0)

theorem cV (k) : count k = fun s : Fin 32 => (V k).getD s 0 := by
  induction k <;> ext <;> simp_all [V, count, List.getD_eq_getElem?_getD]

theorem dv (n) : ∀ s, deviation (fun j => count (n + j) s) = 0 := by
  induction n with
  | zero => simpa [cV] using (by decide +kernel : ∀ s : Fin 32, deviation (fun j => (V j).getD s 0) = 0)
  | succ n ih =>
    intro s
    have := ih (shift s 0); have := ih (shift s 1)
    simp only [Nat.add_right_comm n 1, count]
    simp only [deviation, step] at *
    split_ifs <;> linarith

end OMA.S_oeis_a133552

open OMA.S_oeis_a133552 in
theorem OMA.solution : type_of% @OMA.S_oeis_a133552.main :=
  ⟨(dv · 0), fun n => if h : n < 15 then by
    rw [show a = fun j => (V j).getD 0 0 by ext; simp [a, cV]]; exact (by decide +kernel : ∀ n : Fin 15, productCoeff (fun j => (V j).getD 0 0) denominator n = numeratorCoeff n) ⟨n, h⟩ else by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 15 := ⟨n - 15, by omega⟩
    have := dv m 0
    have : productCoeff a [-1] m = -a m := by cases m <;> simp [productCoeff]
    simp [deviation, productCoeff, denominator, numeratorCoeff, a, add_assoc] at *
    linarith⟩
