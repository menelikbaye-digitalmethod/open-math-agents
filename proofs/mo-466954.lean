import OMAStatements.S_mo_466954

-- Problem: is the splitting field of x^(2m) - p^(2(m-1)) over Q_p totally ramified? (MathOverflow 466954)
-- Upstream: formal-conjectures statements/mo-466954.lean (declaration OMA.S_mo_466954.main)
-- Credit: @yhay81
-- Disproof at p = 3, m = 2: x^4 - 9 = (x^2 - 3)(x^2 + 3), so the splitting field contains
-- i = sqrt(-3)/sqrt(3) with i^2 = -1. If i = x mod P for some x in Z_3, then 1 + x^2 lies in P,
-- but 1 + x^2 is a unit of Z_3 since -1 is not a square mod 3.

namespace OMA.P466954

open Polynomial OMA.S_mo_466954

instance fact3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩

theorem unit_sq_add_one (x : ℤ_[3]) : IsUnit (1 + x ^ 2) := by
  by_contra hn
  have hm : 1 + x ^ 2 ∈ IsLocalRing.maximalIdeal ℤ_[3] := hn
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker] at hm
  have key : ∀ y : ZMod 3, 1 + y ^ 2 ≠ 0 := by decide
  exact key (PadicInt.toZMod x) (by simpa using hm)

theorem not_tr (L : Type) [Field L] [Algebra ℚ_[3] L] (i : L) (hi : i ^ 2 = -1) :
    ¬ IsTotallyRamified 3 L := by
  intro h
  letI : Algebra ℤ_[3] L := ((algebraMap ℚ_[3] L).comp (algebraMap ℤ_[3] ℚ_[3])).toAlgebra
  obtain ⟨P, hP, hs⟩ := h
  have hint : IsIntegral ℤ_[3] i := by
    refine ⟨X ^ 2 + 1, by monicity!, ?_⟩
    simp [hi]
  let I : integralClosure ℤ_[3] L := ⟨i, hint⟩
  obtain ⟨x, hx⟩ := hs (Ideal.Quotient.mk P I)
  have hmem : I - algebraMap ℤ_[3] _ x ∈ P := by
    rw [← Ideal.Quotient.eq]
    exact hx.symm
  have hprod : -(algebraMap ℤ_[3] (integralClosure ℤ_[3] L) (1 + x ^ 2)) =
      (I - algebraMap ℤ_[3] _ x) * (I + algebraMap ℤ_[3] _ x) := by
    have hI : I * I = -1 := by
      apply Subtype.ext
      simp [I, ← pow_two, hi]
    rw [map_add, map_one, map_pow]
    linear_combination -hI
  have h1 : algebraMap ℤ_[3] (integralClosure ℤ_[3] L) (1 + x ^ 2) ∈ P := by
    rw [← neg_neg (algebraMap ℤ_[3] _ (1 + x ^ 2)), hprod]
    exact P.neg_mem (P.mul_mem_right _ hmem)
  exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P h1 ((unit_sq_add_one x).map _))

theorem map_f (L : Type) [Field L] [Algebra ℚ_[3] L] :
    (X ^ (2 * 2) - C (((3 : ℕ) : ℚ_[3]) ^ (2 * (2 - 1))) : ℚ_[3][X]).map (algebraMap ℚ_[3] L) =
      (X ^ 2 - C 3) * (X ^ 2 + C 3) := by
  rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, map_pow, map_natCast]
  have hc : (C (((3 : ℕ) : L) ^ (2 * (2 - 1))) : L[X]) = C 3 * C 3 := by
    rw [← C_mul]; norm_num
  rw [hc]
  ring

end OMA.P466954

open OMA.S_mo_466954 OMA.P466954 Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_466954.main) := by
  intro h
  have h2 := h 3 2 le_rfl
  set f : ℚ_[3][X] := X ^ (2 * 2) - C (((3 : ℕ) : ℚ_[3]) ^ (2 * (2 - 1))) with hf
  have hsp := SplittingField.splits f
  have hg : f.map (algebraMap ℚ_[3] f.SplittingField) =
      (X ^ 2 - C 3) * (X ^ 2 + C 3) := by
    rw [hf]; exact map_f _
  have hg0 : f.map (algebraMap ℚ_[3] f.SplittingField) ≠ 0 := by
    rw [hg]
    apply mul_ne_zero
    · apply X_pow_sub_C_ne_zero; norm_num
    · intro h0
      have := congrArg natDegree h0
      rw [natDegree_X_pow_add_C] at this
      simp at this
  have s1 : (X ^ 2 - C (3 : f.SplittingField)).Splits :=
    hsp.of_dvd hg0 (by rw [hg]; exact dvd_mul_right _ _)
  have s2 : (X ^ 2 + C (3 : f.SplittingField)).Splits :=
    hsp.of_dvd hg0 (by rw [hg]; exact dvd_mul_left _ _)
  obtain ⟨r, hr⟩ := s1.exists_eval_eq_zero (by rw [degree_X_pow_sub_C (by norm_num)]; norm_num)
  obtain ⟨s, hs⟩ := s2.exists_eval_eq_zero (by rw [degree_X_pow_add_C (by norm_num)]; norm_num)
  simp only [eval_sub, eval_add, eval_pow, eval_X, eval_C] at hr hs
  have hr0 : r ≠ 0 := by
    rintro rfl
    norm_num at hr
  apply not_tr _ (s / r) _ h2
  rw [div_pow]
  rw [div_eq_iff (pow_ne_zero 2 hr0)]
  linear_combination hs + hr
