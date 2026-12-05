import OMAStatements.S_oeis_a238373

open OMA.S_oeis_a238373 in
theorem OMA.solution : type_of% @OMA.S_oeis_a238373.main := by
  intro n hn
  let m : ℤ := 2 * (n : ℤ) - 1
  have hmn : m = 2 * (n : ℤ) - 1 := rfl
  have hm : 0 < m := by omega
  let f (a : ℤ) : ℤ := min (a % m) ((-a) % m)
  have fc : ∀ {a b}, a ≡ b [ZMOD m] → f a = f b := by
    intro a b h; dsimp [f]; rw [show a % m = b % m from h, show -a % m = -b % m from h.neg]
  have fn : ∀ a, f (-a) = f a := fun a => by simp [f, min_comm]
  have fm : ∀ a, f a ≡ a [ZMOD m] ∨ f a ≡ -a [ZMOD m] := fun a => by
    rcases le_total (a % m) ((-a) % m) with h | h
    · exact Or.inl (by dsimp [f]; rw [min_eq_left h]; exact Int.mod_modEq _ _)
    · exact Or.inr (by dsimp [f]; rw [min_eq_right h]; exact Int.mod_modEq _ _)
  have fi : ∀ {a}, 0 ≤ a → a < m → f a = min a (m - a) := by
    intro a ha hal
    rcases eq_or_lt_of_le ha with rfl | ha
    · simp [f, min_eq_left hm.le]
    · dsimp [f]
      rw [Int.neg_emod_eq_sub_emod, Int.emod_eq_of_lt ha.le hal,
        Int.emod_eq_of_lt (by omega : 0 ≤ m - a) (by omega : m - a < m)]
  have hit : ∀ {i : ℤ}, 0 ≤ i → i < n → ∀ k, (shuffle n)^[k] i = f ((2 : ℤ)^k * i) := by
    intro i hi hin k
    induction k with
    | zero =>
      simp only [Function.iterate_zero_apply, pow_zero, one_mul]
      rw [fi hi (by omega), min_eq_left (by omega)]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      let a : ℤ := (2 : ℤ)^k * i
      have hfa : f a = min (a % m) (m - a % m) := by
        rw [fc (Int.mod_modEq a m).symm, fi (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ hm)]
      have h0 : 0 ≤ f a := le_min (Int.emod_nonneg _ (by omega)) (Int.emod_nonneg _ (by omega))
      have h2 : 2 * f a < m := by
        have := min_le_left (a % m) (m - a % m)
        have := min_le_right (a % m) (m - a % m)
        omega
      change min (2 * f a) (m - 2 * f a) = f ((2 : ℤ)^(k + 1) * i)
      rw [← fi (by omega) h2, show (2 : ℤ)^(k + 1) * i = 2 * a by dsimp [a]; rw [pow_succ]; ring]
      rcases fm a with h | h
      · exact fc (h.mul_left 2)
      · rw [fc (h.mul_left 2), mul_neg, fn]
  unfold shuffleOrder suborder
  rw [show 2 * ((n - 1 : ℕ) : ℤ) + 1 = m by omega]
  congr 1; ext k
  simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h i hi hin => ?_⟩
  · have h1 := h 1 (by omega) (by omega)
    rw [hit (by omega) (by omega), mul_one] at h1
    rcases fm ((2 : ℤ)^k) with hl | hr
    · rw [h1] at hl; exact Or.inl hl.symm
    · rw [h1] at hr; simpa using Or.inr hr.neg.symm
  · rw [hit hi hin]
    have hfold : f i = i := by rw [fi hi (by omega), min_eq_left (by omega)]
    rcases h with hl | hr
    · rw [fc (hl.mul_right i), one_mul, hfold]
    · rw [fc (hr.mul_right i), neg_one_mul, fn, hfold]
