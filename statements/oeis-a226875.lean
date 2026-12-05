import Mathlib

/-!
# OEIS A226875: words over a 5-letter alphabet with weakly decreasing letter counts

Source: https://oeis.org/A226875
Credit: @max-otc

a(n) is the number of words w of length n over the alphabet Fin 5 such that
#(w,a1) >= #(w,a2) >= ... >= #(w,a5) >= 0. The offset is 0, so a(0) = 1.
Conjecture (Kotesovec): a(n) ~ 5^n / 5!, stated as IsEquivalent at atTop over ℝ.
-/

namespace OMA.S_oeis_a226875

/-- Number of occurrences of the letter `i` in the word `w`. -/
def cnt {n : ℕ} (w : Fin n → Fin 5) (i : Fin 5) : ℕ :=
  (Finset.univ.filter (fun k => w k = i)).card

/-- A226875: number of words of length n over Fin 5 with weakly decreasing letter counts. -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun w : Fin n → Fin 5 =>
    ∀ i j : Fin 5, i ≤ j → cnt w j ≤ cnt w i)).card

theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (5 : ℝ) ^ n / 120) := by
  sorry

end OMA.S_oeis_a226875
