import OMAStatements.S_oeis_a131935
open OMA.S_oeis_a131935
-- Four advance steps from any state satisfy the recurrence (case on the parity flag); the
-- generating-function identity follows from it, with the first five coefficients by rfl.
lemma r (m) : a (m + 5) + a (m + 2) + a (m + 1) = a (m + 4) + 3 * a (m + 3) := by
  simp [a, state]; rcases state m with ⟨_|_, _⟩ <;> simp +arith [advance, oddToEven, evenToOdd, Endpoints.total]
theorem OMA.solution : type_of% @OMA.S_oeis_a131935.main :=
  ⟨fun | n+1, _ => r n, fun | 0|1|2|3|4 => rfl | k+5 => by have := r k; simp +arith [productCoeff, numeratorCoeff]; omega⟩
