import OMAStatements.S_oeis_a078173

open OMA.S_oeis_a078173 in
theorem OMA.solution : type_of% @OMA.S_oeis_a078173.main := by
  refine fun n _ => ⟨⟨⟨1, n+1, ?_, ?_, ?_, ?_⟩, ?_⟩, ⟨1, 2*n+1, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> try nlinarith
  all_goals rintro x ⟨r, s, _, _, _, _⟩; by_contra! hc; nlinarith [Nat.mul_le_mul_right (n*n) (show n < r*s by nlinarith), Nat.mul_le_mul_left n (show r + s ≤ r*s+1 by nlinarith), Nat.mul_le_mul_left r hc]
