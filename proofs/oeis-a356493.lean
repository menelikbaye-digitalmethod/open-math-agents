import OMAStatements.S_oeis_a356493

open Matrix OMA.S_oeis_a356493 Nat Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a356493.main := by
  have p0 := nth_prime_zero_eq_two
  have p1 := nth_prime_one_eq_three
  have p2 := nth_prime_two_eq_five
  intro n
  refine ⟨fun hp => ?_, ?_⟩
  · by_contra h
    obtain rfl | h4 : n = 0 ∨ 4 ≤ n := by omega
    · simp [a, permanent, Nat.not_prime_one] at hp
    have odd k (hk : 1 ≤ k) : nth Nat.Prime k % 2 = 1 :=
      (prime_nth_prime k).eq_two_or_odd.resolve_left fun h' =>
        (by rw [← p0]; exact nth_strictMono infinite_setOfPred_prime hk : 2 < nth Nat.Prime k).ne' h'
    have hd : ((toep n).map (Nat.cast : ℕ → ZMod 2)).det = 0 := by
      apply det_zero_of_row_eq (i := ⟨1, by omega⟩) (j := ⟨2, by omega⟩) (by simp [Fin.ext_iff])
      funext k
      simp only [map_apply, toep, of_apply]
      rw [ZMod.natCast_eq_natCast_iff']
      have hk := k.isLt
      rw [odd _ (by simp only [Nat.cast_one]; omega), odd _ (by simp only [Nat.cast_ofNat]; omega)]
    have he : (a n : ZMod 2) = 0 := by
      rw [← hd, a, permanent, det_apply]
      push_cast
      refine sum_congr rfl fun σ _ => ?_
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, CharTwo.neg_eq]
    have h3 : ∏ i, toep n ((1 : Equiv.Perm (Fin n)) i) i ≤ a n :=
      single_le_sum (f := fun σ : Equiv.Perm (Fin n) => ∏ i, toep n (σ i) i) (fun _ _ => zero_le _) (mem_univ 1)
    simp [toep] at h3
    have := hp.eq_one_or_self_of_dvd 2 ((ZMod.natCast_eq_zero_iff _ 2).1 he)
    have := le_self_pow (by omega : n ≠ 0) (nth Nat.Prime (n - 1))
    have := odd (n - 1) (by omega)
    have := (prime_nth_prime (n - 1)).two_le
    omega
  · rintro (rfl | rfl | rfl)
    · simp [a, toep, permanent, p0, prime_two]
    · rw [a, show toep 2 = !![3, 2; 2, 3] by ext i j; fin_cases i <;> fin_cases j <;> simp [toep, p0, p1],
        show permanent !![(3 : ℕ), 2; 2, 3] = 13 by decide]
      norm_num
    · rw [a, show toep 3 = !![5, 3, 2; 3, 5, 3; 2, 3, 5] by
        ext i j; fin_cases i <;> fin_cases j <;> simp [toep, p0, p1, p2],
        show permanent !![(5 : ℕ), 3, 2; 3, 5, 3; 2, 3, 5] = 271 by decide]
      norm_num
