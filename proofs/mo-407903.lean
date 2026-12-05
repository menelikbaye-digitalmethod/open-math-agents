import OMAStatements.S_mo_407903
import Mathlib

-- Question 1. Extreme h: h +- (1 - h^2)/2 lie in SAC(M) and average to h, so h^2 = 1. For an
-- involution τ = s a + t b, compressing by 1 +- τ gives (1 - a)(1 + τ) = 0 = (1 + a)(1 - τ): a = τ.
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_407903
open OMA.S_mo_407903

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma real_smul_mem (M : VonNeumannAlgebra H) (r : ℝ) {x : H →L[ℂ] H} (hx : x ∈ M) :
    r • x ∈ M := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  exact M.toStarSubalgebra.smul_mem hx _

omit [CompleteSpace H] in
lemma half_smul_two {x : H →L[ℂ] H} : (1 / 2 : ℝ) • ((2 : ℝ) • x) = x := by
  rw [smul_smul]; norm_num

/-- If `c ≥ 0`, `P` is self-adjoint and `P c P = 0`, then `c P = 0`. -/
lemma mul_eq_zero_of_conj {c P : H →L[ℂ] H} (hc : 0 ≤ c) (hP : IsSelfAdjoint P)
    (h : P * c * P = 0) : c * P = 0 := by
  obtain ⟨d, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hc
  have h1 : star (d * P) * (d * P) = 0 := by
    rw [star_mul, hP.star_eq]; simpa [mul_assoc] using h
  have h2 : d * P = 0 := (CStarRing.star_mul_self_eq_zero_iff _).mp h1
  rw [mul_assoc, h2, mul_zero]

lemma eq_zero_of_add_eq_zero {X Y : H →L[ℂ] H} (hX : 0 ≤ X) (hY : 0 ≤ Y) (h : X + Y = 0) :
    X = 0 :=
  le_antisymm (by have := le_add_of_nonneg_right (a := X) hY; rwa [h] at this) hX

lemma one_sub_mul_self_nonneg {h : H →L[ℂ] H} (hsa : IsSelfAdjoint h) (h1 : -1 ≤ h)
    (h2 : h ≤ 1) : 0 ≤ 1 - h * h := by
  have ha : 0 ≤ 1 - h := sub_nonneg.mpr h2
  have hb : 0 ≤ 1 + h := by
    have := sub_nonneg.mpr h1
    rwa [sub_neg_eq_add, add_comm] at this
  have hs1 : IsSelfAdjoint (1 - h) := (IsSelfAdjoint.one (H →L[ℂ] H)).sub hsa
  have hs2 : IsSelfAdjoint (1 + h) := (IsSelfAdjoint.one (H →L[ℂ] H)).add hsa
  have e1 := hs1.conjugate_nonneg hb
  have e2 := hs2.conjugate_nonneg ha
  have hs : (1 - h) * (1 + h) * (1 - h) + (1 + h) * (1 - h) * (1 + h) = (2 : ℝ) • (1 - h * h) := by
    rw [two_smul]; noncomm_ring
  have := smul_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) (add_nonneg e1 e2)
  rwa [hs, half_smul_two] at this

/-- Compressing a positive combination of nonnegative elements to zero kills each of them. -/
lemma compress {P x y : H →L[ℂ] H} {s t : ℝ} (hP : IsSelfAdjoint P) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : 0 < s) (ht : 0 < t) (h : P * (s • x + t • y) * P = 0) : x * P = 0 := by
  have hsum : s • (P * x * P) + t • (P * y * P) = 0 := by
    simpa [mul_add, add_mul, mul_smul_comm, smul_mul_assoc] using h
  have h0 := eq_zero_of_add_eq_zero (smul_nonneg hs.le (hP.conjugate_nonneg hx))
    (smul_nonneg ht.le (hP.conjugate_nonneg hy)) hsum
  rcases smul_eq_zero.mp h0 with h' | h'
  · exact absurd h' hs.ne'
  · exact mul_eq_zero_of_conj hx hP h'

lemma one_add_nonneg {a : H →L[ℂ] H} (ha : -1 ≤ a) : 0 ≤ 1 + a := by
  have := sub_nonneg.mpr ha
  rwa [sub_neg_eq_add, add_comm] at this

/-- An extreme point of `SAC(M)` is an involution. -/
lemma ext_imp_inv (M : VonNeumannAlgebra H) {h : H →L[ℂ] H}
    (hh : h ∈ Set.extremePoints ℝ (sac M)) : h ∈ involutions M := by
  rw [mem_extremePoints_iff_left] at hh
  obtain ⟨⟨hM, h1, h2⟩, hext⟩ := hh
  have hs1 : IsSelfAdjoint (1 - h) := IsSelfAdjoint.of_nonneg (sub_nonneg.mpr h2)
  have hsa : IsSelfAdjoint h := by
    simpa using (IsSelfAdjoint.one (H →L[ℂ] H)).sub hs1
  have hs2 : IsSelfAdjoint (1 + h) := (IsSelfAdjoint.one (H →L[ℂ] H)).add hsa
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hb : 0 ≤ 1 + h := one_add_nonneg h1
  have hn1 : 0 ≤ (1 - h) * (1 - h) := by
    simpa [hs1.star_eq] using star_mul_self_nonneg (1 - h)
  have hn2 : 0 ≤ (1 + h) * (1 + h) := by
    simpa [hs2.star_eq] using star_mul_self_nonneg (1 + h)
  obtain ⟨k, hk⟩ : ∃ k : H →L[ℂ] H, k = 1 - h * h := ⟨_, rfl⟩
  have hk0 : 0 ≤ k := hk ▸ one_sub_mul_self_nonneg hsa h1 h2
  have hkM : k ∈ M := hk ▸ sub_mem (one_mem _) (mul_mem hM hM)
  have hsq1 : (1 - h) * (1 - h) = (2 : ℝ) • (1 - h) - k := by
    rw [hk, two_smul]; noncomm_ring
  have hsq2 : (1 + h) * (1 + h) = (2 : ℝ) • (1 + h) - k := by
    rw [hk, two_smul]; noncomm_ring
  have haS : h + (1 / 2 : ℝ) • k ∈ sac M := by
    refine ⟨add_mem hM (real_smul_mem M _ hkM), ?_, ?_⟩
    · rw [← sub_nonneg]
      have : h + (1 / 2 : ℝ) • k - -1 = (1 + h) + (1 / 2 : ℝ) • k := by abel
      rw [this]; exact add_nonneg hb (smul_nonneg hhalf hk0)
    · rw [← sub_nonneg]
      have : 1 - (h + (1 / 2 : ℝ) • k) = (1 / 2 : ℝ) • ((1 - h) * (1 - h)) := by
        rw [hsq1]; module
      rw [this]; exact smul_nonneg hhalf hn1
  have hbS : h - (1 / 2 : ℝ) • k ∈ sac M := by
    refine ⟨sub_mem hM (real_smul_mem M _ hkM), ?_, ?_⟩
    · rw [← sub_nonneg]
      have : h - (1 / 2 : ℝ) • k - -1 = (1 / 2 : ℝ) • ((1 + h) * (1 + h)) := by
        rw [hsq2]; module
      rw [this]; exact smul_nonneg hhalf hn2
    · rw [← sub_nonneg]
      have : 1 - (h - (1 / 2 : ℝ) • k) = (1 - h) + (1 / 2 : ℝ) • k := by abel
      rw [this]; exact add_nonneg (sub_nonneg.mpr h2) (smul_nonneg hhalf hk0)
  have hseg : h ∈ openSegment ℝ (h + (1 / 2 : ℝ) • k) (h - (1 / 2 : ℝ) • k) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  have hEq := hext _ haS _ hbS hseg
  have hk2 : (1 / 2 : ℝ) • k = 0 := by
    have := congrArg (fun x => x - h) hEq
    simpa using this
  have hk3 : k = 0 := by
    rcases smul_eq_zero.mp hk2 with h0 | h0
    · norm_num at h0
    · exact h0
  rw [hk] at hk3
  exact ⟨hM, hsa.star_eq, (sub_eq_zero.mp hk3).symm⟩

/-- An involution of `M` is an extreme point of `SAC(M)`. -/
lemma inv_imp_ext (M : VonNeumannAlgebra H) {h : H →L[ℂ] H}
    (hh : h ∈ involutions M) : h ∈ Set.extremePoints ℝ (sac M) := by
  obtain ⟨hM, hst, hsq⟩ := hh
  have hsa : IsSelfAdjoint h := hst
  have hsP : IsSelfAdjoint (1 + h) := (IsSelfAdjoint.one (H →L[ℂ] H)).add hsa
  have hsQ : IsSelfAdjoint (1 - h) := (IsSelfAdjoint.one (H →L[ℂ] H)).sub hsa
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hP0 : 0 ≤ 1 + h := by
    have e : (1 + h) * (1 + h) = (2 : ℝ) • (1 + h) := by
      rw [two_smul]
      calc (1 + h) * (1 + h) = 1 + h + h + h * h := by noncomm_ring
        _ = 1 + h + (1 + h) := by rw [hsq]; abel
    have := smul_nonneg hhalf (show 0 ≤ (1 + h) * (1 + h) by
      simpa [hsP.star_eq] using star_mul_self_nonneg (1 + h))
    rwa [e, half_smul_two] at this
  have hQ0 : 0 ≤ 1 - h := by
    have e : (1 - h) * (1 - h) = (2 : ℝ) • (1 - h) := by
      rw [two_smul]
      calc (1 - h) * (1 - h) = 1 - h - h + h * h := by noncomm_ring
        _ = 1 - h + (1 - h) := by rw [hsq]; abel
    have := smul_nonneg hhalf (show 0 ≤ (1 - h) * (1 - h) by
      simpa [hsQ.star_eq] using star_mul_self_nonneg (1 - h))
    rwa [e, half_smul_two] at this
  have hS : h ∈ sac M := by
    refine ⟨hM, ?_, sub_nonneg.mp hQ0⟩
    rw [← sub_nonneg, sub_neg_eq_add, add_comm]; exact hP0
  rw [mem_extremePoints_iff_left]
  refine ⟨hS, ?_⟩
  rintro a ⟨-, ha1, ha2⟩ b ⟨-, hb1, hb2⟩ ⟨s, t, hs, ht, hst1, hlin⟩
  have hPQ : (1 + h) * (1 - h) = 0 := by
    calc (1 + h) * (1 - h) = 1 - h * h := by noncomm_ring
      _ = 0 := by rw [hsq, sub_self]
  have hQP : (1 - h) * (1 + h) = 0 := by
    calc (1 - h) * (1 + h) = 1 - h * h := by noncomm_ring
      _ = 0 := by rw [hsq, sub_self]
  have hQd : s • (1 - a) + t • (1 - b) = 1 - h := by
    rw [← hlin]
    calc s • (1 - a) + t • (1 - b) = (s + t) • (1 : H →L[ℂ] H) - (s • a + t • b) := by module
      _ = 1 - (s • a + t • b) := by rw [hst1, one_smul]
  have hPd : s • (1 + a) + t • (1 + b) = 1 + h := by
    rw [← hlin]
    calc s • (1 + a) + t • (1 + b) = (s + t) • (1 : H →L[ℂ] H) + (s • a + t • b) := by module
      _ = 1 + (s • a + t • b) := by rw [hst1, one_smul]
  have k1 : (1 - a) * (1 + h) = 0 :=
    compress hsP (sub_nonneg.mpr ha2) (sub_nonneg.mpr hb2) hs ht (by rw [hQd, hPQ, zero_mul])
  have k2 : (1 + a) * (1 - h) = 0 :=
    compress hsQ (one_add_nonneg ha1) (one_add_nonneg hb1) hs ht (by rw [hPd, hQP, zero_mul])
  have e2 : (1 - a) * (1 + h) - (1 + a) * (1 - h) = (2 : ℝ) • (h - a) := by
    rw [two_smul]; noncomm_ring
  rw [k1, k2, sub_zero] at e2
  have e3 : h - a = 0 := by
    have := congrArg (fun x => (1 / 2 : ℝ) • x) e2
    simpa [half_smul_two] using this.symm
  exact (sub_eq_zero.mp e3).symm

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) : Set.extremePoints ℝ (sac M) = involutions M :=
  Set.ext fun _ => ⟨ext_imp_inv M, inv_imp_ext M⟩

end OMA.P_mo_407903

theorem OMA.solution : type_of% @OMA.S_mo_407903.main := OMA.P_mo_407903.solution
