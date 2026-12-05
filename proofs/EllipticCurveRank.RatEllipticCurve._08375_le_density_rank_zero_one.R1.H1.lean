import OMAReductions.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1

open Filter EllipticCurveRank EllipticCurveRank.RatEllipticCurve

private def baseCurve : RatEllipticCurve where
  A := 1
  B := 0
  reduced p hp := by
    rintro ⟨hA, -⟩
    have := Nat.le_of_dvd (by norm_num) (by simpa using Int.natAbs_dvd_natAbs.mpr hA : p ^ 4 ∣ 1)
    nlinarith [pow_le_pow_left₀ (by norm_num) hp.two_le 4]
  Δ_ne_zero := by norm_num

private lemma heightLE_finite (H : ℕ) : (heightLE H).Finite := by
  refine (((Set.finite_Icc (-(H : ℤ)) H).prod (Set.finite_Icc (-(H : ℤ)) H)).preimage
    (f := fun E : RatEllipticCurve => (E.A, E.B)) ?_).subset fun E hE => ?_
  · rintro ⟨_, _, _, _⟩ - ⟨_, _, _, _⟩ - h
    simp_all
  · simp only [heightLE, Set.mem_setOf_eq, naiveHeight, max_le_iff] at hE
    have := Nat.le_self_pow (n := 3) (by norm_num) E.A.natAbs
    have := Nat.le_self_pow (n := 2) (by norm_num) E.B.natAbs
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Icc]
    omega

theorem OMA.solution :
    OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1.H1 :=
  Filter.eventually_atTop.mpr ⟨4, fun H hH => ⟨heightLE_finite H, baseCurve, by
    show baseCurve.naiveHeight ≤ H
    have : baseCurve.naiveHeight = 4 := by decide
    omega⟩⟩
