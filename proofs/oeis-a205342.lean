import OMAStatements.S_oeis_a205342

-- Problem: A205342: Number of length 5 nonnegative integer arrays starting and ending with 0 with adjacent elements unequal but differing by no more than n.
-- Upstream: formal-conjectures statements/oeis-a205342.lean:0 (declaration OMA.S_oeis_a205342.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Proof idea: for the array (0, x, y, z, 0) the conditions on x and on z depend only on y, and
-- they are the same condition, so a(n) is the sum over y in 0..2n of c(y)^2, where c(y) is the
-- number of admissible x: c(0) = n, c(y) = n - 1 for 1 <= y <= n, c(y) = 2n + 1 - y for
-- n < y <= 2n. With 6 * (1^2 + ... + n^2) = n(n+1)(2n+1) this gives
-- 6a(n) + 3n^2 = 8n^3 + 7n; the recurrence is the vanishing fourth difference of this cubic,
-- and the g.f. follows by comparing coefficients.

open OMA.S_oeis_a205342 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a205342.main := by
  obtain ⟨cnt, hcnt⟩ : ∃ cnt : ℕ → ℕ → ℕ, ∀ n y, cnt n y =
      ((Finset.range (2 * n + 1)).filter (fun x => adj n 0 x ∧ adj n x y)).card :=
    ⟨_, fun _ _ => rfl⟩
  have hsum : ∀ n, a n = ∑ y ∈ Finset.range (2 * n + 1), cnt n y * cnt n y := by
    intro n
    simp only [hcnt]
    unfold a
    rw [Finset.card_filter]
    simp only [Finset.sum_product]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finset.card_filter, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun z _ => ?_))
    rw [ite_zero_mul_ite_zero, one_mul]
    refine if_congr ?_ rfl rfl
    simp only [adj]
    omega
  have hinterval n y :
      (Finset.range (2 * n + 1)).filter (fun x => adj n 0 x ∧ adj n x y) =
        (Finset.Icc (max 1 (y - n)) n).erase y := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase, Finset.mem_Icc, max_le_iff, adj]
    omega
  have hcard n y : cnt n y =
      if max 1 (y - n) ≤ y ∧ y ≤ n then n + 1 - max 1 (y - n) - 1
      else n + 1 - max 1 (y - n) := by
    simp only [hcnt, hinterval, Finset.card_erase_eq_ite, Finset.mem_Icc, Nat.card_Icc]
  have hlow0 n : cnt n 0 = n := by
    rw [hcard]
    split <;> omega
  have hmid n y (hy : y < n) : cnt n (y + 1) = n - 1 := by
    rw [hcard]
    split <;> omega
  have hhigh n x (hx : x < n) : cnt n (n + 1 + x) = n - x := by
    rw [hcard]
    split <;> omega
  have hsq : ∀ N, 6 * ∑ j ∈ Finset.range N, (N - j) * (N - j) = N * (N + 1) * (2 * N + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ']
      simp only [Nat.add_sub_add_right, Nat.sub_zero, mul_add, ih]
      ring
  have hcf : ∀ n, 6 * a n + 3 * n ^ 2 = 8 * n ^ 3 + 7 * n := by
    intro n
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      simp [hsum 0, hlow0 0]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
      rw [hsum (k + 1), show 2 * (k + 1) + 1 = k + 1 + 1 + (k + 1) by ring,
        Finset.sum_range_add, Finset.sum_range_succ']
      have h1 : ∑ y ∈ Finset.range (k + 1), cnt (k + 1) (y + 1) * cnt (k + 1) (y + 1) =
          ∑ y ∈ Finset.range (k + 1), k * k := by
        refine Finset.sum_congr rfl (fun y hy => ?_)
        rw [Finset.mem_range] at hy
        rw [hmid _ _ hy, Nat.add_sub_cancel]
      have h2 : ∑ x ∈ Finset.range (k + 1),
          cnt (k + 1) (k + 1 + 1 + x) * cnt (k + 1) (k + 1 + 1 + x) =
          ∑ x ∈ Finset.range (k + 1), (k + 1 - x) * (k + 1 - x) := by
        refine Finset.sum_congr rfl (fun x hx => ?_)
        rw [Finset.mem_range] at hx
        rw [hhigh _ _ hx]
      rw [h1, h2, Finset.sum_const, Finset.card_range, smul_eq_mul, hlow0 (k + 1)]
      linarith [hsq (k + 1)]
  have hcfz : ∀ n, (6 : ℤ) * (a n : ℤ) + 3 * (n : ℤ) ^ 2 = 8 * (n : ℤ) ^ 3 + 7 * (n : ℤ) := by
    intro n
    exact_mod_cast hcf n
  have hdiff j : (a (j + 4) : ℤ) - 4 * a (j + 3) + 6 * a (j + 2) -
      4 * a (j + 1) + a j = 0 := by
    have h0 := hcfz j
    have h1 := hcfz (j + 1)
    have h2 := hcfz (j + 2)
    have h3 := hcfz (j + 3)
    have h4 := hcfz (j + 4)
    push_cast at h1 h2 h3 h4
    linarith
  have a0 : a 0 = 0 := by
    have h := hcf 0
    norm_num at h
    omega
  have a1 : a 1 = 2 := by
    have h := hcf 1
    norm_num at h
    omega
  have a2 : a 2 = 11 := by
    have h := hcf 2
    norm_num at h
    omega
  have a3 : a 3 = 35 := by
    have h := hcf 3
    norm_num at h
    omega
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp (disch := omega) only [Nat.add_sub_assoc, Nat.reduceSub]
    have h := hdiff (k + 1)
    simp only [Nat.add_assoc, Nat.reduceAdd] at h
    linarith
  · let F := mk (fun n => (a n : ℚ))
    let c := C (R := ℚ)
    change F * (1 - X) ^ 4 = _
    have e : F * (1 - X) ^ 4 =
        F - c 4 * (F * X ^ 1) + c 6 * (F * X ^ 2) - c 4 * (F * X ^ 3) +
          F * X ^ 4 := by
      simp only [c, map_ofNat]
      ring
    have e2 : X * (2 + 3 * X + 3 * X ^ 2) = c 2 * X ^ 1 + c 3 * X ^ 2 +
        c 3 * X ^ 3 := by
      simp only [c, map_ofNat]
      ring
    rw [e, e2]
    ext m
    simp only [map_add, map_sub, c, coeff_C_mul_X_pow]
    simp only [coeff_C_mul, coeff_mul_X_pow', F, coeff_mk]
    rcases Nat.lt_or_ge m 4 with hm | hm
    · interval_cases m <;> norm_num [a0, a1, a2, a3]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
      simp (disch := omega) only [if_pos, if_neg, Nat.add_sub_assoc, Nat.reduceSub, add_zero]
      exact_mod_cast hdiff j
