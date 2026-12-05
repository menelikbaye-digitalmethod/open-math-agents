import OMAStatements.S_mo_208850

open Polynomial IntermediateField Module

theorem OMA.solution : type_of% @OMA.S_mo_208850.main := by
  intro a n _ hn hirr x hx hxn E
  let K := ℚ⟮x⟯
  let z : K := AdjoinSimple.gen ℚ x
  have hev : aeval x ((X : ℚ[X]) ^ n - C a) = 0 := by simp [hxn]
  have hmon := Polynomial.monic_X_pow_sub_C a hn.ne'
  have hint : IsIntegral ℚ x := ⟨_, hmon, hev⟩
  letI : FiniteDimensional ℚ K := adjoin.finiteDimensional hint
  have hnK : finrank ℚ K = n := by
    rw [show finrank ℚ K = _ from adjoin.finrank hint,
      ← minpoly.eq_of_irreducible_of_monic hirr hev hmon, natDegree_X_pow_sub_C]
  let r := finrank E K
  let d := finrank ℚ E
  have hdr : d * r = n := (finrank_mul_finrank ℚ E K).trans hnK
  have hz : z ^ n = (a : K) := Subtype.ext hxn
  let u : E := Algebra.norm E z
  have hu : u ^ n = (a : E) ^ r := by
    calc
      u ^ n = Algebra.norm E (z ^ n) := (map_pow _ _ _).symm
      _ = Algebra.norm E (algebraMap E K (a : E)) := by
        apply congrArg (Algebra.norm E)
        simpa only [map_ratCast] using hz
      _ = _ := Algebra.norm_algebraMap ..
  have hreal : ((u : K) : ℝ) ^ n = (a : ℝ) ^ r := by
    exact_mod_cast congrArg (fun b : E => ((b : K) : ℝ)) hu
  have hmag : |((u : K) : ℝ)| = x ^ r := by
    apply (pow_left_inj₀ (abs_nonneg _) (pow_nonneg hx.le _) hn.ne').mp
    rw [← abs_pow, hreal, ← hxn, abs_of_nonneg (by positivity), ← pow_mul, ← pow_mul, Nat.mul_comm]
  have hmem : z ^ r ∈ E := by
    rcases abs_choice ((u : K) : ℝ) with h | h
    · have heq : z ^ r = (u : K) := Subtype.ext (hmag.symm.trans h)
      exact heq ▸ u.property
    · have heq : z ^ r = -(u : K) := Subtype.ext (hmag.symm.trans h)
      exact heq ▸ E.neg_mem u.property
  refine ⟨d, ⟨r, hdr.symm⟩, z ^ r, pow_pos hx _, ?_, ?_⟩
  · rw [← pow_mul, Nat.mul_comm, hdr, hz]
  · let F := ℚ⟮z ^ r⟯
    have hFK : F ≤ E := adjoin_simple_le_iff.mpr hmem
    apply Eq.symm
    apply eq_of_le_of_finrank_le' hFK
    have hgen : ℚ⟮z⟯ = ⊤ := by
      apply (adjoin_simple_eq_top_iff_of_isAlgebraic (IsIntegral.of_finite ℚ z).isAlgebraic).mpr
      exact (adjoin.powerBasis hint).adjoin_gen_eq_top
    have hgenF : F⟮z⟯ = ⊤ := adjoin_eq_top_of_adjoin_eq_top ℚ hgen
    have hrank := adjoin.finrank (IsIntegral.of_finite F z)
    rw [hgenF, finrank_top'] at hrank
    let b : F := ⟨z ^ r, mem_adjoin_simple_self ℚ _⟩
    have heval : aeval z ((X : F[X]) ^ r - C b) = 0 := by simp [b]
    have hr : 0 < r := finrank_pos
    rw [hrank]
    exact (natDegree_le_of_dvd (minpoly.dvd F z heval)
      (monic_X_pow_sub_C b hr.ne').ne_zero).trans_eq natDegree_X_pow_sub_C
