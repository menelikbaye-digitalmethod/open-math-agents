import Mathlib

/-! Seven-row binary arrays, OEIS A223954. R. H. Hardin introduced the
sequence. Colin Barker proposed its generating function and recurrence in
August 2018. The polynomial expression is the empirical formula in the
same entry. The definition counts each array once, with weak inequalities
and the first column at the left. A diagonal is unimodal exactly when its
middle entry is never strictly below both outer entries in an ordered
triple. Writing the series after division by X indexes it from width one.

Source: https://oeis.org/A223954
The grid predicates follow this project's neighboring five-row statement. -/

namespace OMA.S_oeis_a223954


open PowerSeries

/-- Every diagonal of x (the cells (i, j) with i - j constant), read by increasing column, is
unimodal. -/
def DiagUnimodal {r c : ℕ} (x : Fin r → Fin c → Fin 2) : Prop :=
  ∀ i₁ i₂ i₃ : Fin r, ∀ j₁ j₂ j₃ : Fin c, j₁ < j₂ → j₂ < j₃ →
    (i₁ : ℤ) - j₁ = (i₂ : ℤ) - j₂ → (i₂ : ℤ) - j₂ = (i₃ : ℤ) - j₃ →
    ¬ (x i₂ j₂ < x i₁ j₁ ∧ x i₂ j₂ < x i₃ j₃)

/-- Every antidiagonal of x (the cells (i, j) with i + j constant), read by increasing column, is
unimodal. -/
def AntidiagUnimodal {r c : ℕ} (x : Fin r → Fin c → Fin 2) : Prop :=
  ∀ i₁ i₂ i₃ : Fin r, ∀ j₁ j₂ j₃ : Fin c, j₁ < j₂ → j₂ < j₃ →
    (i₁ : ℕ) + j₁ = i₂ + j₂ → (i₂ : ℕ) + j₂ = i₃ + j₃ →
    ¬ (x i₂ j₂ < x i₁ j₁ ∧ x i₂ j₂ < x i₃ j₃)

/-- The 7 X n arrays with entries in 0..1 whose diagonals and antidiagonals are unimodal and whose rows are nondecreasing. -/
def Good {n : ℕ} (x : Fin 7 → Fin n → Fin 2) : Prop :=
  DiagUnimodal x ∧ AntidiagUnimodal x ∧ ∀ i, Monotone (x i)

instance {r c : ℕ} (x : Fin r → Fin c → Fin 2) : Decidable (DiagUnimodal x) := by
  unfold DiagUnimodal; infer_instance

instance {r c : ℕ} (x : Fin r → Fin c → Fin 2) : Decidable (AntidiagUnimodal x) := by
  unfold AntidiagUnimodal; infer_instance

instance {n : ℕ} : DecidablePred (@Good n) := fun x => by
  unfold Good Monotone; infer_instance

/-- A223954(n): the number of such 7 X n arrays. -/
def a (n : ℕ) : ℕ := ((Finset.univ : Finset (Fin 7 → Fin n → Fin 2)).filter Good).card


theorem main :
    (∀ n : ℕ, 5 < n → (a n : ℚ) = (7577 / 1) * (n : ℚ) ^ 0 + (53997 / 140) * (n : ℚ) ^ 1 + (42283 / 360) * (n : ℚ) ^ 2 + (4507 / 180) * (n : ℚ) ^ 3 + (221 / 72) * (n : ℚ) ^ 4 + (34 / 45) * (n : ℚ) ^ 5 + (-1 / 45) * (n : ℚ) ^ 6 + (4 / 315) * (n : ℚ) ^ 7) ∧
    (PowerSeries.mk (fun n => (a (n + 1) : ℚ)) * (1 - X) ^ 8 = 128 + 1163 * X - 7043 * X ^ 2 + 11972 * X ^ 3 - 3753 * X ^ 4 - 9075 * X ^ 5 + 7046 * X ^ 6 + 2119 * X ^ 7 - 1755 * X ^ 8 - 2009 * X ^ 9 + 1146 * X ^ 10 + 346 * X ^ 11 - 221 * X ^ 12) ∧
    (∀ n : ℕ, 13 < n → (a n : ℤ) = 8 * (a (n - 1) : ℤ) - 28 * (a (n - 2) : ℤ) + 56 * (a (n - 3) : ℤ) - 70 * (a (n - 4) : ℤ) + 56 * (a (n - 5) : ℤ) - 28 * (a (n - 6) : ℤ) + 8 * (a (n - 7) : ℤ) - (a (n - 8) : ℤ)) := by
  sorry

end OMA.S_oeis_a223954
