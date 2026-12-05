import OMAStatements.S_oeis_a210374

open Finset OMA.S_oeis_a210374 PowerSeries

abbrev P (m : ℕ) := piAntidiag (univ : Finset (Fin 4)) m

theorem X1 m : #(P m) = (m+3).choose m := by
  simpa [finsuppAntidiag, add_comm] using card_finsuppAntidiag_nat_eq_choose (s := (univ : Finset (Fin 4))) m

theorem X2 n : a n = #((P (n+2)).filter fun f => ∀ i, f i ≤ n) := by
  refine card_nbij' (fun t => ![t.1, t.2.1, t.2.2.1, t.2.2.2]) (fun f => (f 0, f 1, f 2, f 3)) ?_ ?_ (fun _ _ => rfl) (fun f _ => funext fun i => by fin_cases i <;> rfl) <;>
    intro x <;> simp [Fin.forall_fin_succ, Fin.sum_univ_four] <;> omega

theorem X3 n (i : Fin 4) : #((P (n+2)).filter (n < · i)) = 4 := by
  refine (card_nbij' (· - Pi.single i (n+1)) (· + Pi.single i (n+1)) ?_ ?_ ?_ ?_).trans (X1 1) <;> intro x <;> fin_cases i <;> simp [Fin.sum_univ_four, funext_iff, Fin.forall_fin_succ] <;> omega

theorem closed (n : ℕ) (hn : 0 < n) :
    (a n : ℚ) = (-36 + 47 * (n : ℚ) + 12 * (n : ℚ) ^ 2 + (n : ℚ) ^ 3) / 6 := by
  have e : ∀ f ∈ P (n+2), 1 = (if ∀ i, f i ≤ n then 1 else 0) + ∑ i : Fin 4, if n < f i then 1 else 0 := fun f => by
    rw [Fin.sum_univ_four]
    simp [Fin.forall_fin_succ, Fin.sum_univ_four]
    split_ifs <;> omega
  have h := X1 (n+2)
  rw [card_eq_sum_ones, sum_congr rfl e, sum_add_distrib, sum_comm] at h
  simp only [← card_filter, X3, ← X2] at h
  have := Nat.cast_choose ℚ (by omega : n + 2 ≤ n + 2 + 3)
  rw [← h] at this
  simp [Nat.factorial_succ] at this
  field_simp at this
  linear_combination this / 6

theorem OMA.solution : type_of% @OMA.S_oeis_a210374.main := by
  refine ⟨?_, closed, fun n hn => ?_⟩
  · ext n
    rw [show ∀ p : ℚ⟦X⟧, p * (1-X)^4 = p - C 4 * (X^1*p) + C 6 * (X^2*p) - C 4 * (X^3*p) + X^4*p by intro; simp only [map_ofNat]; ring,
      show X * (4 + 3*X - 12*X^2 + 6*X^3 : ℚ⟦X⟧) = C 4 * X ^ 1 + C 3 * X ^ 2 - C 12 * X ^ 3 + C 6 * X ^ 4 by simp only [map_ofNat]; ring]
    rcases n with _|_|_|_|_|k <;> simp (disch := omega) [coeff_X_pow_mul', coeff_X_pow, show a 0 = 0 by decide, closed] <;> ring
  · obtain ⟨k, rfl⟩ : ∃ k, n = k+5 := ⟨n-5, by omega⟩
    qify
    simp (disch := omega) [closed]
    ring
