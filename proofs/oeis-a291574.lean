import OMAStatements.S_oeis_a291574

open OMA.S_oeis_a291574 PowerSeries

private theorem V (n d : ℕ) (hn : 0 < n) (hd : 0 < d) : val n 6 6 d = if d ∣ 6 then 2 - (d : ℤ) else 1 := by
  by_cases h : 6 < d
  · have hc : ⌈(6 : ℚ) / d⌉ = 1 := Int.ceil_eq_iff.mpr ⟨by norm_num; positivity,
      by rw [div_le_iff₀ (by positivity)]; norm_num; exact_mod_cast h.le⟩
    rw [if_neg fun h' => h.not_ge (Nat.le_of_dvd (by decide) h')]
    norm_num [val, hc, show (6 : ℤ) ≤ d - 1 by omega]; omega
  · interval_cases d <;> norm_num [val, delta] <;> omega

private theorem K (n : ℕ) (hn : 0 < n) : a n = 2 - (Nat.gcd n 6 : ℤ) := by
  have hp : 0 < Nat.gcd n 6 := Nat.gcd_pos_of_pos_left 6 hn
  unfold a uhat
  apply le_antisymm
  · exact (Finset.fold_min_le _).2 (.inr ⟨_, Nat.mem_divisors.2 ⟨Nat.gcd_dvd_left n 6, by omega⟩,
      by rw [V n _ hn hp, if_pos (Nat.gcd_dvd_right n 6)]⟩)
  · refine (Finset.le_fold_min _).2 ⟨by omega, fun d hd => ?_⟩
    have := (Nat.mem_divisors.1 hd).1
    rw [V n d hn (Nat.pos_of_dvd_of_pos this hn)]
    split_ifs with h
    · have := Nat.le_of_dvd hp (Nat.dvd_gcd this h); omega
    · omega

private theorem P (n : ℕ) (hn : 6 < n) : a n = a (n - 6) := by
  rw [K n (by omega), K (n - 6) (by omega), Nat.gcd_sub_self_left (by omega)]

theorem OMA.solution : type_of% @OMA.S_oeis_a291574.main := by
  refine ⟨P, ?_⟩
  rw [show (X * (4 * X ^ 5 - X ^ 4 + X ^ 2 - 1) : ℤ⟦X⟧) = X ^ 6 * 4 - X ^ 5 + X ^ 3 - X ^ 1 by ring]
  simp only [← map_ofNat (C (R := ℤ))]
  ext (_ | _ | _ | _ | _ | _ | _ | m) <;>
    simp only [mul_sub, mul_one, map_add, map_sub, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, coeff_mk]
  all_goals first | (rw [show m + 1 + 1 + 1 + 1 + 1 + 1 + 1 = m + 7 from rfl, P (m + 7) (by omega)]; simp) | norm_num [K, Nat.gcd]
