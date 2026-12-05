import OMAStatements.S_oeis_a251421
import Mathlib

open PowerSeries OMA.S_oeis_a251421 in
theorem OMA.solution : type_of% @OMA.S_oeis_a251421.main := by
  have tw : ∀ k x y o, (completions (2*k) x y o : ℚ) = (2^(2*k) + (if o then -1 else 1) * 2^k) / 2 := by
    intro k
    induction k with
    | zero => intro x y o; cases o <;> norm_num [completions]
    | succ k ih =>
      intro x y o
      cases x <;> cases y <;> cases o <;> simp [completions, nonconstant, mul_add, ih, pow_succ] <;> ring
  have E (j : ℕ) : (a (2*j+2) : ℚ) = 2^(j+2) + 2^(2*j+3) := by
    rw [show 2*j+2 = 2*(j+1) from rfl]
    simp [a, countedWords, tw]
    ring
  have O (j : ℕ) : (a (2*j+1) : ℚ) = 2^(2*j+2) - 2^(j+1) := by
    simp [a, countedWords, completions, nonconstant, tw]
    ring
  have R (k : ℕ) : ((a (k+4) : ℕ) : ℤ) = 2 * a (k+3) + 2 * a (k+2) - 4 * a (k+1) := by
    have : ((a (k+4) : ℕ) : ℚ) = 2 * a (k+3) + 2 * a (k+2) - 4 * a (k+1) := by
      obtain ⟨j, rfl | rfl⟩ := k.even_or_odd'
      · rw [show 2*j+4 = 2*(j+1)+2 from rfl, show 2*j+3 = 2*(j+1)+1 from rfl, E, E, O, O]
        ring
      · rw [show 2*j+1+4 = 2*(j+2)+1 from rfl, show 2*j+1+3 = 2*(j+1)+2 from rfl,
          show 2*j+1+2 = 2*(j+1)+1 from rfl, show 2*j+1+1 = 2*j+2 from rfl, O, E, O, E]
        ring
    exact_mod_cast this
  refine ⟨?_, fun n h0 h => ?_, fun n h0 h => ?_⟩
  · rw [mul_comm _ (mk _), show ((1 - 2*X) * (1 - 2*X^2) : ℤ⟦X⟧) = C 1 * X^0 + C (-2) * X^1 + C (-2) * X^2
        + C 4 * X^3 by simp only [map_neg, map_ofNat, map_one]; ring,
      show (2 * X * (1 + 4*X - 8*X^2) : ℤ⟦X⟧) = C 2 * X^1 + C 8 * X^2 + C (-16) * X^3 by
        simp only [map_neg, map_ofNat]; ring]
    ext n
    simp only [mul_add, map_add, ← mul_assoc, coeff_mul_X_pow', coeff_mul_C, coeff_mk, coeff_C]
    rcases n with _|_|_|_|n
    iterate 4 (simp <;> decide)
    simp [R]
    ring
  · obtain ⟨j, rfl⟩ : ∃ j, n = 2*j+2 := ⟨n/2-1, by omega⟩
    rw [← @Nat.cast_inj ℚ, E, show (2*j+2)/2 = j+1 by omega]
    push_cast
    ring
  · obtain ⟨j, rfl⟩ : ∃ j, n = 2*j+1 := ⟨n/2, by omega⟩
    rw [← @Nat.cast_inj ℚ, O, show (2*j+1)/2 = j by omega]
    push_cast [Nat.cast_sub (Nat.pow_le_pow_right two_pos (by omega : j ≤ 2*j+1))]
    ring
