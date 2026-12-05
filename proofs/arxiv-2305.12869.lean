import OMAStatements.S_arxiv_2305_12869

open OMA.S_arxiv_2305_12869 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2305_12869.main := by
  intro K A _ _ _ _ _ _ br halt _ htp a1 a2 a3 a4
  have anti : ∀ x y, br x y + br y x = 0 := by
    intro x y
    have h := halt (x + y)
    simp only [map_add, LinearMap.add_apply, halt, zero_add, add_zero] at h
    rw [add_comm]
    exact h
  set D : A := br (a1 * a2) (a3 * a4) -
      (br (a1 * a2) a3 * a4 + br (a1 * a2) a4 * a3 + a1 * br a2 (a3 * a4) + a2 * br a1 (a3 * a4)
        - (a1 * a3) * br a2 a4 - (a2 * a3) * br a1 a4 - (a2 * a4) * br a1 a3
        - (a1 * a4) * br a2 a3) with hD
  have e1 : a3 * (2 • (a1 * br a2 a4)) - (a3 * (br (a1 * a2) a4 + br a2 (a1 * a4))) = 0 := sub_eq_zero.mpr (by rw [htp a2 a4 a1])
  have e2 : 2 • (a1 * br a2 (a3 * a4)) - (br (a1 * a2) (a3 * a4) + br a2 (a1 * (a3 * a4))) = 0 := sub_eq_zero.mpr (htp a2 (a3 * a4) a1)
  have e3 : a3 * (2 • (a1 * br a4 a2)) - (a3 * (br (a1 * a4) a2 + br a4 (a1 * a2))) = 0 := sub_eq_zero.mpr (by rw [htp a4 a2 a1])
  have e4 : a2 * (2 • (a1 * br a4 a3)) - (a2 * (br (a1 * a4) a3 + br a4 (a1 * a3))) = 0 := sub_eq_zero.mpr (by rw [htp a4 a3 a1])
  have e5 : 2 • (a1 * br a4 (a2 * a3)) - (br (a1 * a4) (a2 * a3) + br a4 (a1 * (a2 * a3))) = 0 := sub_eq_zero.mpr (htp a4 (a2 * a3) a1)
  have e6 : 2 • (a1 * br (a3 * a4) a2) - (br (a1 * (a3 * a4)) a2 + br (a3 * a4) (a1 * a2)) = 0 := sub_eq_zero.mpr (htp (a3 * a4) a2 a1)
  have e7 : a4 * (2 • (a2 * br a1 a3)) - (a4 * (br (a2 * a1) a3 + br a1 (a2 * a3))) = 0 := sub_eq_zero.mpr (by rw [htp a1 a3 a2])
  have e8 : a3 * (2 • (a2 * br a1 a4)) - (a3 * (br (a2 * a1) a4 + br a1 (a2 * a4))) = 0 := sub_eq_zero.mpr (by rw [htp a1 a4 a2])
  have e9 : 2 • (a2 * br a1 (a3 * a4)) - (br (a2 * a1) (a3 * a4) + br a1 (a2 * (a3 * a4))) = 0 := sub_eq_zero.mpr (htp a1 (a3 * a4) a2)
  have e10 : a3 * (2 • (a2 * br a4 a1)) - (a3 * (br (a2 * a4) a1 + br a4 (a2 * a1))) = 0 := sub_eq_zero.mpr (by rw [htp a4 a1 a2])
  have e11 : a1 * (2 • (a2 * br a4 a3)) - (a1 * (br (a2 * a4) a3 + br a4 (a2 * a3))) = 0 := sub_eq_zero.mpr (by rw [htp a4 a3 a2])
  have e12 : 2 • (a2 * br (a3 * a4) a1) - (br (a2 * (a3 * a4)) a1 + br (a3 * a4) (a2 * a1)) = 0 := sub_eq_zero.mpr (htp (a3 * a4) a1 a2)
  have e13 : a2 * (2 • (a3 * br a4 a1)) - (a2 * (br (a3 * a4) a1 + br a4 (a3 * a1))) = 0 := sub_eq_zero.mpr (by rw [htp a4 a1 a3])
  have e14 : a1 * (2 • (a3 * br a4 a2)) - (a1 * (br (a3 * a4) a2 + br a4 (a3 * a2))) = 0 := sub_eq_zero.mpr (by rw [htp a4 a2 a3])
  have e15 : 2 • (a3 * br a4 (a1 * a2)) - (br (a3 * a4) (a1 * a2) + br a4 (a3 * (a1 * a2))) = 0 := sub_eq_zero.mpr (htp a4 (a1 * a2) a3)
  have e16 : a3 * (2 • (a4 * br a1 a2)) - (a3 * (br (a4 * a1) a2 + br a1 (a4 * a2))) = 0 := sub_eq_zero.mpr (by rw [htp a1 a2 a4])
  have e17 : a2 * (2 • (a4 * br a1 a3)) - (a2 * (br (a4 * a1) a3 + br a1 (a4 * a3))) = 0 := sub_eq_zero.mpr (by rw [htp a1 a3 a4])
  have e18 : 2 • (a4 * br a1 (a2 * a3)) - (br (a4 * a1) (a2 * a3) + br a1 (a4 * (a2 * a3))) = 0 := sub_eq_zero.mpr (htp a1 (a2 * a3) a4)
  have e19 : a3 * (2 • (a4 * br a2 a1)) - (a3 * (br (a4 * a2) a1 + br a2 (a4 * a1))) = 0 := sub_eq_zero.mpr (by rw [htp a2 a1 a4])
  have e20 : a1 * (2 • (a4 * br a2 a3)) - (a1 * (br (a4 * a2) a3 + br a2 (a4 * a3))) = 0 := sub_eq_zero.mpr (by rw [htp a2 a3 a4])
  have e21 : 2 • ((a1 * a3) * br a2 a4) - (br ((a1 * a3) * a2) a4 + br a2 ((a1 * a3) * a4)) = 0 := sub_eq_zero.mpr (htp a2 a4 (a1 * a3))
  have e22 : 2 • ((a1 * a3) * br a4 a2) - (br ((a1 * a3) * a4) a2 + br a4 ((a1 * a3) * a2)) = 0 := sub_eq_zero.mpr (htp a4 a2 (a1 * a3))
  have e23 : 2 • ((a2 * a3) * br a1 a4) - (br ((a2 * a3) * a1) a4 + br a1 ((a2 * a3) * a4)) = 0 := sub_eq_zero.mpr (htp a1 a4 (a2 * a3))
  have e24 : 2 • ((a2 * a3) * br a4 a1) - (br ((a2 * a3) * a4) a1 + br a4 ((a2 * a3) * a1)) = 0 := sub_eq_zero.mpr (htp a4 a1 (a2 * a3))
  have e25 : 2 • ((a3 * a4) * br a1 a2) - (br ((a3 * a4) * a1) a2 + br a1 ((a3 * a4) * a2)) = 0 := sub_eq_zero.mpr (htp a1 a2 (a3 * a4))
  have e26 : (a3 * a4) * (br a1 a2 + br a2 a1) = 0 := by rw [anti, mul_zero]
  have key : (4 : ℤ) • D = (1 : ℤ) • (a3 * (2 • (a1 * br a2 a4)) - (a3 * (br (a1 * a2) a4 + br a2 (a1 * a4)))) +
      (-1 : ℤ) • (2 • (a1 * br a2 (a3 * a4)) - (br (a1 * a2) (a3 * a4) + br a2 (a1 * (a3 * a4)))) +
      (3 : ℤ) • (a3 * (2 • (a1 * br a4 a2)) - (a3 * (br (a1 * a4) a2 + br a4 (a1 * a2)))) +
      (2 : ℤ) • (a2 * (2 • (a1 * br a4 a3)) - (a2 * (br (a1 * a4) a3 + br a4 (a1 * a3)))) +
      (-2 : ℤ) • (2 • (a1 * br a4 (a2 * a3)) - (br (a1 * a4) (a2 * a3) + br a4 (a1 * (a2 * a3)))) +
      (-1 : ℤ) • (2 • (a1 * br (a3 * a4) a2) - (br (a1 * (a3 * a4)) a2 + br (a3 * a4) (a1 * a2))) +
      (4 : ℤ) • (a4 * (2 • (a2 * br a1 a3)) - (a4 * (br (a2 * a1) a3 + br a1 (a2 * a3)))) +
      (3 : ℤ) • (a3 * (2 • (a2 * br a1 a4)) - (a3 * (br (a2 * a1) a4 + br a1 (a2 * a4)))) +
      (-3 : ℤ) • (2 • (a2 * br a1 (a3 * a4)) - (br (a2 * a1) (a3 * a4) + br a1 (a2 * (a3 * a4)))) +
      (1 : ℤ) • (a3 * (2 • (a2 * br a4 a1)) - (a3 * (br (a2 * a4) a1 + br a4 (a2 * a1)))) +
      (-2 : ℤ) • (a1 * (2 • (a2 * br a4 a3)) - (a1 * (br (a2 * a4) a3 + br a4 (a2 * a3)))) +
      (-1 : ℤ) • (2 • (a2 * br (a3 * a4) a1) - (br (a2 * (a3 * a4)) a1 + br (a3 * a4) (a2 * a1))) +
      (-2 : ℤ) • (a2 * (2 • (a3 * br a4 a1)) - (a2 * (br (a3 * a4) a1 + br a4 (a3 * a1)))) +
      (-2 : ℤ) • (a1 * (2 • (a3 * br a4 a2)) - (a1 * (br (a3 * a4) a2 + br a4 (a3 * a2)))) +
      (2 : ℤ) • (2 • (a3 * br a4 (a1 * a2)) - (br (a3 * a4) (a1 * a2) + br a4 (a3 * (a1 * a2)))) +
      (-3 : ℤ) • (a3 * (2 • (a4 * br a1 a2)) - (a3 * (br (a4 * a1) a2 + br a1 (a4 * a2)))) +
      (-2 : ℤ) • (a2 * (2 • (a4 * br a1 a3)) - (a2 * (br (a4 * a1) a3 + br a1 (a4 * a3)))) +
      (2 : ℤ) • (2 • (a4 * br a1 (a2 * a3)) - (br (a4 * a1) (a2 * a3) + br a1 (a4 * (a2 * a3)))) +
      (-1 : ℤ) • (a3 * (2 • (a4 * br a2 a1)) - (a3 * (br (a4 * a2) a1 + br a2 (a4 * a1)))) +
      (2 : ℤ) • (a1 * (2 • (a4 * br a2 a3)) - (a1 * (br (a4 * a2) a3 + br a2 (a4 * a3)))) +
      (1 : ℤ) • (2 • ((a1 * a3) * br a2 a4) - (br ((a1 * a3) * a2) a4 + br a2 ((a1 * a3) * a4))) +
      (-1 : ℤ) • (2 • ((a1 * a3) * br a4 a2) - (br ((a1 * a3) * a4) a2 + br a4 ((a1 * a3) * a2))) +
      (-1 : ℤ) • (2 • ((a2 * a3) * br a1 a4) - (br ((a2 * a3) * a1) a4 + br a1 ((a2 * a3) * a4))) +
      (1 : ℤ) • (2 • ((a2 * a3) * br a4 a1) - (br ((a2 * a3) * a4) a1 + br a4 ((a2 * a3) * a1))) +
      (2 : ℤ) • (2 • ((a3 * a4) * br a1 a2) - (br ((a3 * a4) * a1) a2 + br a1 ((a3 * a4) * a2))) +
      (2 : ℤ) • ((a3 * a4) * (br a1 a2 + br a2 a1)) := by
    simp only [D, two_nsmul, smul_sub, smul_add, mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm,
      smul_mul_assoc, mul_assoc, mul_comm, mul_left_comm]
    abel
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26] at key
  have k2 : ((4 : ℤ) : K) • D = 0 := by
    rw [Int.cast_smul_eq_zsmul]
    simpa using key
  rcases smul_eq_zero.mp k2 with h | h
  · norm_num at h
  · exact sub_eq_zero.mp h
