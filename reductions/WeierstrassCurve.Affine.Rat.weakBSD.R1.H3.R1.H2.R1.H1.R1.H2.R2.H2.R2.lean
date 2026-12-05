import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R1.H2.R2.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R1.H2.R2.H2
-- Credit: @qu1r0ra
--
-- A CM split of rational cusp decay. The target asks, for every elliptic curve E over Q, every
-- rational 0 <= r < 1 and every N, that F(y) = sum_n a_n e(n (r + i y)) is O(y ^ N) as y -> 0+.
-- H1: modularity in coefficient form (a weight-two cusp form on Gamma0(N) whose q-expansion
--     coefficients are the a_n), only for the curves whose j-invariant is one of the thirteen
--     CM j-invariants over Q (the class-number-one discriminants).
-- H2: the target statement for all other curves (j-invariant outside that list).
-- Proved here: if a weight-two cusp form f on Gamma0(N) has coefficients a_n, then F(y) =
-- f(r + i y), and f decays faster than any power of y at every rational cusp. Write r = a / c in
-- lowest terms and pick delta in SL(2, Z) with bottom row (-c, a); then w = delta (r + i y) has
-- imaginary part 1 / (c^2 y), f(r + i y) = (f | delta^-1)(w) * denom(delta^-1, w)^2, the slashed
-- form decays like exp(-k Im w) at the cusp at infinity, and |denom|^2 = 1 / (c^2 y^2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2

open Complex Filter Asymptotics Topology UpperHalfPlane ModularForm Matrix MatrixGroups
open Matrix.SpecialLinearGroup Matrix.GeneralLinearGroup

/-- Modularity in coefficient form for the elliptic curves over `ℚ` with complex
multiplication, i.e. whose `j`-invariant is one of the thirteen CM `j`-invariants. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.j ∈ ({0, 1728, -3375, 8000, -32768, 54000, 287496, -884736, -12288000, 16581375,
      -884736000, -147197952000, -262537412640768000} : Set ℚ) →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

/-- Rapid decay at each rational cusp, for the elliptic curves over `ℚ` whose `j`-invariant is
not one of the thirteen CM `j`-invariants. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.j ∉ ({0, 1728, -3375, 8000, -32768, 54000, 287496, -884736, -12288000, 16581375,
      -884736000, -147197952000, -262537412640768000} : Set ℚ) →
    ∀ r : ℚ, 0 ≤ r → r < 1 → ∀ N : ℕ,
      (fun y : ℝ => ∑' n : ℕ, (E.LFunction n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * n * (((r : ℝ) : ℂ) + Complex.I * y)))
        =O[𝓝[>] 0] fun t : ℝ => t ^ (N : ℝ)

open ConjAct Pointwise in
lemma arith_conj (N : ℕ) [NeZero N] (g : SL(2, ℤ)) :
    ((toConjAct (g : GL (Fin 2) ℝ)⁻¹) •
      ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ))).IsArithmetic := by
  simpa [(show Rat.castHom ℝ = algebraMap ℚ ℝ by rfl), map_inv, map_mapGL]
    using! Subgroup.IsArithmetic.conj
      ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) (mapGL ℚ g)⁻¹

lemma slash_decay (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (g : SL(2, ℤ)) :
    ∃ κ > 0, (⇑f ∣[(2 : ℤ)] g) =O[atImInfty] fun τ ↦ Real.exp (-κ * τ.im) := by
  have := arith_conj N g
  obtain ⟨κ, hκ, h⟩ := CuspFormClass.exp_decay_atImInfty' (CuspForm.translate f g)
  rw [CuspForm.coe_translate] at h
  exact ⟨κ, hκ, h⟩

lemma qexp_eq (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (a : ℕ → ℂ) (ha0 : a 0 = 0)
    (ha : ∀ n : ℕ, 1 ≤ n → (qExpansion 1 f).coeff n = a n) (x y : ℝ) (hy : 0 < y) :
    ∑' n : ℕ, a n * Complex.exp (2 * Real.pi * Complex.I * n * ((x : ℂ) + Complex.I * y)) =
      f (ofComplex ((x : ℂ) + Complex.I * y)) := by
  have hw : ((CongruenceSubgroup.Gamma0 N).map
      (Matrix.SpecialLinearGroup.mapGL ℝ)).strictWidthInfty = 1 :=
    CongruenceSubgroup.strictWidthInfty_Gamma0 N
  have hΓ : (1 : ℝ) ∈ ((CongruenceSubgroup.Gamma0 N).map
      (Matrix.SpecialLinearGroup.mapGL ℝ)).strictPeriods :=
    hw ▸ Subgroup.strictWidthInfty_mem_strictPeriods _
  have h := ModularForm.hasSum_qExpansion f one_pos hΓ (ofComplex ((x : ℂ) + Complex.I * y))
  refine HasSum.tsum_eq ?_
  convert h using 1
  funext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ha0, CuspFormClass.qExpansion_coeff_zero f one_pos hΓ]
  · rw [ha n hn]
    congr 1
    rw [Function.Periodic.qParam, ofComplex_apply_of_im_pos (by simpa using hy),
      ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring

lemma cusp_decay_aux (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (x : ℝ) (a c u v : ℤ) (hc : 0 < c) (hx : x * c = a) (hdet : u * a + v * c = 1) (M : ℕ) :
    (fun y : ℝ => f (ofComplex ((x : ℂ) + Complex.I * y))) =O[𝓝[>] 0]
      fun t : ℝ => t ^ (M : ℝ) := by
  let δ : SL(2, ℤ) := ⟨!![u, v; -c, a], by rw [Matrix.det_fin_two_of]; linear_combination hdet⟩
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hc2 : (0 : ℝ) < (c : ℝ) ^ 2 := pow_pos hcR 2
  have hxC : (x : ℂ) * (c : ℂ) = (a : ℂ) := by
    have := congrArg (fun t : ℝ => (t : ℂ)) hx
    push_cast at this
    exact this
  set z : ℝ → ℍ := fun y => ofComplex ((x : ℂ) + Complex.I * y) with hz_def
  have hz : ∀ y : ℝ, 0 < y → ((z y : ℍ) : ℂ) = (x : ℂ) + Complex.I * y := fun y hy => by
    have h : 0 < ((x : ℂ) + Complex.I * y).im := by simpa using hy
    simp only [z]
    rw [ofComplex_apply_of_im_pos h]
  have hzim : ∀ y : ℝ, 0 < y → (z y).im = y := fun y hy => by
    rw [← UpperHalfPlane.coe_im, hz y hy]; simp
  have hden : ∀ y : ℝ, 0 < y → denom δ (z y) = ((-(c * y) : ℝ) : ℂ) * Complex.I :=
    fun y hy => by
      rw [ModularGroup.denom_apply, hz y hy]
      simp [δ]
      linear_combination (-1 : ℂ) * hxC
  have hnsq : ∀ y : ℝ, 0 < y → Complex.normSq (denom δ (z y)) = (c * y) ^ 2 := fun y hy => by
    rw [hden y hy, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_I]; ring
  set w : ℝ → ℍ := fun y => δ • z y with hw_def
  have hzw : ∀ y : ℝ, δ⁻¹ • w y = z y := fun y => inv_smul_smul δ (z y)
  have hwim : ∀ y : ℝ, 0 < y → (w y).im = ((c : ℝ) ^ 2)⁻¹ * y⁻¹ := fun y hy => by
    have h1 := ModularGroup.im_smul_eq_div_normSq δ (z y)
    rw [hnsq y hy, hzim y hy] at h1
    rw [show w y = δ • z y from rfl, h1]
    have := hy.ne'
    have := hcR.ne'
    field_simp
    try ring
  have hwt : Tendsto w (𝓝[>] 0) atImInfty := by
    rw [UpperHalfPlane.atImInfty, tendsto_comap_iff]
    have h1 : Tendsto (fun y : ℝ => ((c : ℝ) ^ 2)⁻¹ * y⁻¹) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.const_mul_atTop (inv_pos.mpr hc2)
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hwim y hy).symm
  obtain ⟨κ, hκ, hdec⟩ := slash_decay N f δ⁻¹
  have hA : (fun y : ℝ => (⇑f ∣[(2 : ℤ)] δ⁻¹) (w y)) =O[𝓝[>] 0]
      fun y : ℝ => y ^ ((M : ℝ) + 2) := by
    have h1 := hdec.comp_tendsto hwt
    have h3 := ((isLittleO_exp_neg_mul_rpow_atTop (mul_pos hκ (inv_pos.mpr hc2))
      (-((M : ℝ) + 2))).comp_tendsto tendsto_inv_nhdsGT_zero).isBigO
    have h2 : (fun y : ℝ => Real.exp (-(κ * ((c : ℝ) ^ 2)⁻¹) * y⁻¹)) =O[𝓝[>] 0]
        fun y : ℝ => y ^ ((M : ℝ) + 2) := by
      refine h3.congr' (Eventually.of_forall fun _ => rfl) ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hy' : (0 : ℝ) < y := hy
      simp only [Function.comp_apply, Real.inv_rpow hy'.le, Real.rpow_neg hy'.le, inv_inv]
    refine (h1.trans_eventuallyEq ?_).trans h2
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp only [Function.comp_apply, hwim y hy]
    congr 1
    ring
  have hF : ∀ y : ℝ, 0 < y →
      f (z y) = (⇑f ∣[(2 : ℤ)] δ⁻¹) (w y) *
        denom ((δ⁻¹ : SL(2, ℤ)) : GL (Fin 2) ℝ) (w y) ^ 2 := fun y hy => by
    have hD : denom ((δ⁻¹ : SL(2, ℤ)) : GL (Fin 2) ℝ) (w y) ≠ 0 :=
      UpperHalfPlane.denom_ne_zero _ _
    rw [SL_slash_apply, hzw y, _root_.zpow_neg, zpow_two, pow_two]
    field_simp
  have hB : (fun y : ℝ => denom ((δ⁻¹ : SL(2, ℤ)) : GL (Fin 2) ℝ) (w y) ^ 2) =O[𝓝[>] 0]
      fun y : ℝ => y ^ (-2 : ℝ) := by
    refine IsBigO.of_bound ((c : ℝ) ^ 2)⁻¹ ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : (0 : ℝ) < y := hy
    have him := ModularGroup.im_smul_eq_div_normSq δ⁻¹ (w y)
    rw [hzw y, hzim y hy'] at him
    have hns : Complex.normSq (denom ((δ⁻¹ : SL(2, ℤ)) : GL (Fin 2) ℝ) (w y)) =
        (w y).im / y := by
      calc Complex.normSq (denom ((δ⁻¹ : SL(2, ℤ)) : GL (Fin 2) ℝ) (w y))
          = (w y).im / ((w y).im /
              Complex.normSq (denom ((δ⁻¹ : SL(2, ℤ)) : GL (Fin 2) ℝ) (w y))) :=
            (div_div_cancel₀ (w y).im_pos.ne').symm
        _ = (w y).im / y := by rw [← him]
    rw [norm_pow, ← Complex.normSq_eq_norm_sq, hns, hwim y hy',
      Real.norm_of_nonneg (Real.rpow_nonneg hy'.le _), Real.rpow_neg hy'.le, Real.rpow_two]
    exact le_of_eq (by ring)
  refine (hA.mul hB).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hF y hy).symm
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : (0 : ℝ) < y := hy
    rw [← Real.rpow_add hy']
    congr 1
    ring

lemma cusp_decay (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (r : ℚ) (M : ℕ) :
    (fun y : ℝ => f (ofComplex (((r : ℝ) : ℂ) + Complex.I * y))) =O[𝓝[>] 0]
      fun t : ℝ => t ^ (M : ℝ) := by
  have hg : Int.gcd r.num (r.den : ℤ) = 1 := r.reduced
  have hb := Int.gcd_eq_gcd_ab r.num (r.den : ℤ)
  rw [hg, Nat.cast_one] at hb
  refine cusp_decay_aux N f (r : ℝ) r.num r.den (Int.gcdA r.num r.den) (Int.gcdB r.num r.den)
    (by exact_mod_cast r.den_pos) ?_ ?_ M
  · have := Rat.mul_den_eq_num r
    exact_mod_cast this
  · linear_combination (-1 : ℤ) * hb

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2.H2 := by
  intro h1 h2 E _ r hr0 hr1 M
  by_cases hj : E.j ∈ ({0, 1728, -3375, 8000, -32768, 54000, 287496, -884736, -12288000,
      16581375, -884736000, -147197952000, -262537412640768000} : Set ℚ)
  · obtain ⟨N, hN, f, hf⟩ := h1 E hj
    have : NeZero N := ⟨hN.ne'⟩
    refine (cusp_decay N f r M).congr' ?_ (EventuallyEq.refl _ _)
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (qexp_eq N f (fun n => (E.LFunction n : ℂ)) (by simp) hf (r : ℝ) y hy).symm
  · exact h2 E hj r hr0 hr1 M

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2
