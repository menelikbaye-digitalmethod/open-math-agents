import OMAStatements.S_oeis_a291514

open PowerSeries OMA.S_oeis_a291514

theorem vl (n d : ℕ) (hd : 5 < d) : val n 3 5 d = -d := by
  have (h : ℕ) (_ : 0 < h) (_ : h ≤ d) : ⌈(h : ℚ) / d⌉ = 1 :=
    Int.ceil_eq_iff.2 ⟨by simp; positivity, div_le_one_of_le₀ (by norm_cast) (by positivity)⟩
  rw [val, this 3, this 5] <;> try omega
  simp [delta]
  omega

theorem al (n : ℕ) (hn : 9 ≤ n) : a n = -n := by
  unfold a uhat
  refine le_antisymm ((Finset.fold_min_le _).2 (.inr ⟨n, by simp; omega, (vl n n (by omega)).le⟩))
    ((Finset.le_fold_min _).2 ⟨by omega, fun d hd => ?_⟩)
  have := Nat.divisor_le hd
  by_cases h : 5 < d
  · rw [vl n d h]; omega
  · interval_cases d <;> norm_num [val, delta] <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a291514.main := by
  refine ⟨fun n hn => by rw [al, al, al] <;> omega, .trans ?_ (show -X^10 + 9 • (X^2 - X^1) = _ by ring)⟩
  ext n
  simp only [show ∀ f : ℤ⟦X⟧, f * (X-1)^2 = f * X^2 - 2 • (f * X^1) + f from fun f => by ring, map_add, map_sub, map_neg, map_nsmul, coeff_X_pow, coeff_mul_X_pow', coeff_mk]
  by_cases h : n < 11
  · interval_cases n <;> decide +kernel
  · simp (disch := omega) [if_neg, if_pos, al]
    omega
