import OMAStatements.S_oeis_a000188

open Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a000188.main := by
  intro n hn
  obtain ⟨r, q, rfl, hr⟩ := Nat.sq_mul_squarefree n
  have hq : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have hr0 : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have K (x) (h : q ^ 2 * r ∣ x * x) : q * r ∣ x := by
    obtain ⟨y, rfl⟩ := (Nat.pow_dvd_pow_iff two_ne_zero).1 (show q ^ 2 ∣ x ^ 2 from (Dvd.intro r rfl).trans (by rwa [sq x]))
    exact mul_dvd_mul_left q ((hr.dvd_pow_iff_dvd two_ne_zero).1
      ((Nat.mul_dvd_mul_iff_left (pow_pos hq 2)).1 (by convert h using 1; ring)))
  rw [show (range (q ^ 2 * r)).filter (fun x => x * x % (q ^ 2 * r) = 0) = (range q).image (q * r * ·) by
      ext x
      simp only [mem_filter, mem_range, mem_image, ← Nat.dvd_iff_mod_eq_zero]
      constructor
      · rintro ⟨hx, h⟩
        obtain ⟨y, rfl⟩ := K x h
        exact ⟨y, by nlinarith, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨by nlinarith, r * y ^ 2, by ring⟩,
    show (Icc 1 (q ^ 2 * r)).filter (fun k => IsSquare (q ^ 2 * r * k)) = (Icc 1 q).image (fun m => r * m ^ 2) by
      ext k
      simp only [mem_filter, mem_Icc, mem_image]
      constructor
      · rintro ⟨⟨hk1, hk2⟩, u, hu⟩
        obtain ⟨w, rfl⟩ := K u ⟨k, hu.symm⟩
        obtain rfl : k = r * w ^ 2 := Nat.eq_of_mul_eq_mul_left (show 0 < q ^ 2 * r by positivity) (by rw [hu]; ring)
        exact ⟨w, ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at hk1),
          (Nat.pow_le_pow_iff_left two_ne_zero).1 (Nat.le_of_mul_le_mul_left (by rwa [mul_comm (q ^ 2)] at hk2) hr0)⟩, rfl⟩
      · rintro ⟨m, ⟨hm1, hm2⟩, rfl⟩
        exact ⟨⟨Nat.mul_pos hr0 (by positivity), by nlinarith [Nat.pow_le_pow_left hm2 2]⟩, q * m * r, by ring⟩,
    card_image_of_injective _ (mul_right_injective₀ (by positivity)),
    card_image_of_injective _ fun a b h => Nat.pow_left_injective two_ne_zero (Nat.eq_of_mul_eq_mul_left hr0 h)]
  simp
