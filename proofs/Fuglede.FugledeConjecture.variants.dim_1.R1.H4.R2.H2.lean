import OMAReductions.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R2
import Mathlib

/-!
# A common finite real spectrum has commensurate differences

Finite-spectrum rigidity and roots of unity follow Fu and Song,
arXiv:2607.19858v1, Theorems 1.1 and 1.2. We extract a common denominator for
all differences of the original real frequencies and prove the exact
incommensurate case of AlfredMelson's merged reduction (PR #34672).
-/

section HyperbolicKernel

/- The expansion of `1 / cosh (x - y)` as a geometric series in
`tanh x * tanh y` expresses its matrix as a sum of positive rank-one matrices.
The addition formula for `sinh` then gives midpoint closure in the numerator parameter. -/

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Filter Set Matrix

namespace KnownAnalysis.Fuglede

noncomputable def hyperbolicRatio (t T x : ℝ) : ℝ :=
  if x = 0 then t / T else Real.sinh (t * x) / Real.sinh (T * x)

private theorem isClosed_posSemidef {ι : Type*} [Fintype ι] :
    IsClosed {M : Matrix ι ι ℂ | M.PosSemidef} := by
  classical
  simp only [← Matrix.nonneg_iff_posSemidef]
  exact isClosed_le continuous_const continuous_id

private theorem hasSum_sech (x y : ℝ) :
    HasSum (fun n : ℕ ↦ ((Real.tanh x ^ n / Real.cosh x) *
      (Real.tanh y ^ n / Real.cosh y) : ℝ)) ((Real.cosh (x - y))⁻¹) := by
  have hlt : ‖Real.tanh x * Real.tanh y‖ < 1 := by
    rw [Real.norm_eq_abs, abs_mul]
    simpa using mul_lt_mul' (Real.abs_tanh_lt_one x).le (Real.abs_tanh_lt_one y)
      (abs_nonneg _) zero_lt_one
  have hsum := (hasSum_geometric_of_norm_lt_one hlt).div_const (Real.cosh x * Real.cosh y)
  have hden : 1 - Real.tanh x * Real.tanh y =
      Real.cosh (x - y) / (Real.cosh x * Real.cosh y) := by
    rw [Real.cosh_sub, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
    field_simp [ne_of_gt (Real.cosh_pos x), ne_of_gt (Real.cosh_pos y)]
  have hval : (1 - Real.tanh x * Real.tanh y)⁻¹ / (Real.cosh x * Real.cosh y) =
      (Real.cosh (x - y))⁻¹ := by
    rw [hden]
    field_simp [(Real.cosh_pos _).ne']
  rw [hval] at hsum
  simpa only [div_mul_div_comm, mul_pow] using hsum

private theorem sech_posSemidef {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    (Matrix.of fun i j : ι ↦ ((Real.cosh (a i - a j))⁻¹ : ℝ) : Matrix ι ι ℝ).map
      Complex.ofReal |>.PosSemidef := by
  classical
  let v (n : ℕ) (i : ι) : ℂ := (Real.tanh (a i) ^ n / Real.cosh (a i) : ℝ)
  let P (n : ℕ) := Matrix.vecMulVec (v n) (star (v n))
  have hP (n : ℕ) : (P n).PosSemidef := Matrix.posSemidef_vecMulVec_self_star (v n)
  have hsum : HasSum P ((Matrix.of fun i j : ι ↦ (Real.cosh (a i - a j))⁻¹).map
      Complex.ofReal) := by
    apply Pi.hasSum.mpr
    intro i
    apply Pi.hasSum.mpr
    intro j
    simpa only [P, v, Matrix.map_apply, Matrix.of_apply, Matrix.vecMulVec, Pi.star_apply,
      Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul] using
      Complex.hasSum_ofReal.mpr (hasSum_sech (a i) (a j))
  exact isClosed_posSemidef.mem_of_tendsto hsum <| Eventually.of_forall
    fun s ↦ Matrix.posSemidef_sum s fun n _ ↦ hP n

private theorem interval_of_closed_midpoint {s : Set ℝ} (hs : IsClosed s)
    (hm : ∀ x ∈ s, ∀ y ∈ s, (x + y) / 2 ∈ s) {u v t : ℝ}
    (hu : u ∈ s) (hv : v ∈ s) (hut : u ≤ t) (htv : t ≤ v) : t ∈ s := by
  let l := s ∩ Iic t
  let r := s ∩ Ici t
  have hlb : BddAbove l := ⟨t, fun _ h ↦ h.2⟩
  have hrb : BddBelow r := ⟨t, fun _ h ↦ h.2⟩
  have hl : sSup l ∈ l := (hs.inter isClosed_Iic).csSup_mem ⟨u, hu, hut⟩ hlb
  have hr : sInf r ∈ r := (hs.inter isClosed_Ici).csInf_mem ⟨v, hv, htv⟩ hrb
  have hl₁ : sSup l ∈ s := hl.1
  have hr₁ : sInf r ∈ s := hr.1
  have hl₂ : sSup l ≤ t := hl.2
  have hr₂ : t ≤ sInf r := hr.2
  by_contra h
  have hl₃ : sSup l < t := lt_of_le_of_ne hl₂ fun e ↦ h (e ▸ hl₁)
  have hr₃ : t < sInf r := lt_of_le_of_ne hr₂ fun e ↦ h (e ▸ hr₁)
  have hmid := hm _ hl₁ _ hr₁
  by_cases hmle : (sSup l + sInf r) / 2 ≤ t
  · have := le_csSup hlb (show _ ∈ l from ⟨hmid, hmle⟩)
    linarith
  · have := csInf_le hrb (show _ ∈ r from ⟨hmid, le_of_not_ge hmle⟩)
    linarith

private theorem sinh_midpoint_identity (s t x : ℝ) :
    Real.sinh (((s + t) / 2) * x) * (2 * Real.cosh (((s - t) / 2) * x)) =
      Real.sinh (s * x) + Real.sinh (t * x) := by
  have hs : s * x = (s + t) / 2 * x + (s - t) / 2 * x := by ring
  have ht : t * x = (s + t) / 2 * x - (s - t) / 2 * x := by ring
  conv_rhs => rw [hs, ht, Real.sinh_add, Real.sinh_sub]
  ring

private theorem hyperbolicRatio_midpoint (s t T x : ℝ) :
    hyperbolicRatio ((s + t) / 2) T x =
      (1 / 2 : ℝ) * ((hyperbolicRatio s T x + hyperbolicRatio t T x) *
        (Real.cosh (((s - t) / 2) * x))⁻¹) := by
  by_cases hx : x = 0
  · subst x
    simp [hyperbolicRatio]
    ring
  · simp only [hyperbolicRatio, if_neg hx]
    have h := sinh_midpoint_identity s t x
    have hc := (Real.cosh_pos (((s - t) / 2) * x)).ne'
    rw [← add_div, ← h]
    field_simp [hc]

theorem hyperbolicRatio_posSemidef {ι : Type*} [Fintype ι] (a : ι → ℝ) {t T : ℝ}
    (hT : 0 < T) (ht : 0 ≤ t) (htT : t ≤ T) :
    (Matrix.of fun i j : ι => (hyperbolicRatio t T (a i - a j) : ℂ)).PosSemidef := by
  classical
  let K (u : ℝ) := Matrix.of fun i j : ι => (hyperbolicRatio u T (a i - a j) : ℂ)
  let s := {u : ℝ | (K u).PosSemidef}
  apply interval_of_closed_midpoint (s := s) (u := 0) (v := T) (t := t) _ _ _ _ ht htT
  · apply isClosed_posSemidef.preimage (f := K)
    apply continuous_matrix
    intro i j
    by_cases h : a i - a j = 0
    · simp only [K, Matrix.of_apply, hyperbolicRatio, if_pos h]
      fun_prop
    · simp only [K, Matrix.of_apply, hyperbolicRatio, if_neg h]
      fun_prop
  · intro u hu v hv
    change (K u).PosSemidef at hu
    change (K v).PosSemidef at hv
    let c := (u - v) / 2
    let S := (Matrix.of fun i j : ι ↦ (Real.cosh (c * a i - c * a j))⁻¹).map Complex.ofReal
    have hS : S.PosSemidef := sech_posSemidef fun i ↦ c * a i
    have heq : K ((u + v) / 2) = (1 / 2 : ℂ) • ((K u + K v) ⊙ S) := by
      ext i j
      simp only [K, S, Matrix.smul_apply, Matrix.hadamard_apply, Matrix.add_apply,
        Matrix.map_apply, Matrix.of_apply, smul_eq_mul, hyperbolicRatio_midpoint u v T,
        Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_ofNat, ← mul_sub, c]
    change (K ((u + v) / 2)).PosSemidef
    rw [heq]
    have hhalf : 0 ≤ (1 / 2 : ℂ) := by
      simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
        Complex.zero_le_real.mpr (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    exact ((hu.add hv).hadamard hS).smul hhalf
  · have heq : K 0 = 0 := by
      ext i j
      simp [K, hyperbolicRatio]
    change (K 0).PosSemidef
    rw [heq]
    exact Matrix.PosSemidef.zero
  · let v : ι → ℂ := fun _ ↦ 1
    have heq : K T = Matrix.vecMulVec v (star v) := by
      ext i j
      by_cases hx : a i - a j = 0
      · simp [K, v, hyperbolicRatio, hx, hT.ne', Matrix.vecMulVec]
      · have h := Real.sinh_ne_zero.mpr (mul_ne_zero hT.ne' hx)
        simp [K, v, hyperbolicRatio, hx, h, Matrix.vecMulVec]
    change (K T).PosSemidef
    rw [heq]
    exact Matrix.posSemidef_vecMulVec_self_star v


end KnownAnalysis.Fuglede

end HyperbolicKernel

section ModulusRigidity

namespace KnownAnalysis.Fuglede

open scoped ComplexOrder
open ComplexConjugate

noncomputable section

private lemma row_moment_of_inverse_orthogonal {I J : Type} [Fintype I] [Fintype J]
    [Nonempty I] (hcard : Fintype.card I = Fintype.card J) (a : I → ℤ) (w : J → ℂ)
    (hw : ∀ j, w j ≠ 0) (horth : ∀ i j : J, i ≠ j → ∑ l : I, (w i / w j) ^ a l = 0)
    (i k : I) (hik : i ≠ k) : ∑ j : J, w j ^ (a i - a k) = 0 := by
  classical
  let n : ℂ := Fintype.card I
  have hn : n ≠ 0 := by
    dsimp [n]
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card I ≠ 0)
  let A : Matrix J I ℂ := Matrix.of fun j l => w j ^ a l
  let B : Matrix I J ℂ := Matrix.of fun l j => (w j ^ a l)⁻¹
  have hAB : A * B = n • (1 : Matrix J J ℂ) := by
    ext p q
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, A, B, Matrix.of_apply,
      ← div_eq_mul_inv, ← div_zpow]
    by_cases h : p = q
    · subst q
      simp [hw, n]
    · simp [Matrix.one_apply_ne h, horth p q h]
  have hA' : A * (n⁻¹ • B) = 1 := by
    rw [Matrix.mul_smul, hAB, smul_smul, inv_mul_cancel₀ hn, one_smul]
  have hB' := (Matrix.mul_eq_one_comm_of_card_eq J I ℂ hcard.symm).mp hA'
  rw [Matrix.smul_mul] at hB'
  have hBA : B * A = n • (1 : Matrix I I ℂ) := by
    rw [← hB', smul_smul, mul_inv_cancel₀ hn, one_smul]
  have he := congrArg (fun M : Matrix I I ℂ => M k i) hBA
  simpa [Matrix.mul_apply, A, B, Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm hik),
    zpow_sub₀, hw, div_eq_mul_inv, mul_comm] using he

private lemma rexp_mul_intCast (x : ℝ) (d : ℤ) :
    ((Real.exp (x * d) : ℝ) : ℂ) = ((Real.exp x : ℝ) : ℂ) ^ d := by
  rw [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_intCast, mul_comm,
    Complex.exp_int_mul, Complex.ofReal_exp]

private lemma sinh_phase_moment {J : Type} [Fintype J]
    (t : J → ℝ) (u : J → ℂ) (hu : ∀ j, conj (u j) = (u j)⁻¹) (d : ℤ)
    (hpos : ∑ j, (((Real.exp (t j) : ℝ) : ℂ) * u j) ^ d = 0)
    (hneg : ∑ j, (((Real.exp (t j) : ℝ) : ℂ) * u j) ^ (-d) = 0) :
    ∑ j, (Real.sinh (t j * d) : ℂ) * u j ^ d = 0 := by
  have h₁ : ∑ j, (Real.exp (t j * d) : ℂ) * u j ^ d = 0 := by
    simpa only [rexp_mul_intCast, mul_zpow] using hpos
  have h₂ : ∑ j, (Real.exp (-(t j * d)) : ℂ) * u j ^ d = 0 := by
    have hc := congrArg (⇑(conj : ℂ →+* ℂ)) hneg
    simpa only [map_sum, map_zpow₀, map_inv₀, map_mul, Complex.conj_ofReal, hu, map_zero,
      _root_.inv_zpow, _root_.zpow_neg, inv_inv, Real.exp_neg, Complex.ofReal_inv, rexp_mul_intCast,
      mul_zpow, _root_.mul_inv_rev, mul_comm] using hc
  calc
    _ = (∑ j, (Real.exp (t j * d) : ℂ) * u j ^ d -
          ∑ j, (Real.exp (-(t j * d)) : ℂ) * u j ^ d) / 2 := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      rw [Real.sinh_eq]
      push_cast
      ring
    _ = 0 := by rw [h₁, h₂]; simp

private lemma no_positive_outer_layer {I J : Type} [Fintype I] [Fintype J] [Nonempty I]
    (hcard : Fintype.card I = Fintype.card J) (a : I → ℤ) (ha : Function.Injective a)
    (t : J → ℝ) (u : J → ℂ) (hu₀ : ∀ j, u j ≠ 0) (hu : ∀ j, conj (u j) = (u j)⁻¹)
    (p q : J) (hp : u p = 1) (hq : t q = 0) (hT : 0 < t p) (hbound : ∀ j, t j ≤ t p)
    (hmoment : ∀ i k, i ≠ k →
      ∑ j, (Real.sinh (t j * ((a i - a k : ℤ) : ℝ)) : ℂ) * u j ^ (a i - a k) = 0)
    (hK : ∀ j, (Matrix.of fun i k : I =>
      ((if (a i : ℝ) - a k = 0 then t j / t p
        else Real.sinh (t j * ((a i : ℝ) - a k)) / Real.sinh (t p * ((a i : ℝ) - a k)) : ℝ)
          : ℂ)).PosSemidef) : False := by
  classical
  let K (j : J) : Matrix I I ℂ := Matrix.of fun i k =>
    ((if (a i : ℝ) - a k = 0 then t j / t p
      else Real.sinh (t j * ((a i : ℝ) - a k)) / Real.sinh (t p * ((a i : ℝ) - a k)) : ℝ)
      : ℂ)
  let g (j : J) (i k : I) := K j i k * u j ^ (a i - a k)
  let Q (j : J) := ∑ i : I, ∑ k : I, g j i k
  have hQ (j : J) : 0 ≤ Q j := by
    let v (i : I) := u j ^ (-a i)
    have hpsd : (K j).PosSemidef := hK j
    apply (hpsd.dotProduct_mulVec_nonneg v).trans_eq
    simp only [Matrix.mulVec, dotProduct, Pi.star_apply, Finset.mul_sum, v, Complex.star_def,
      map_zpow₀, map_inv₀, hu, _root_.zpow_neg, _root_.inv_zpow, inv_inv, Q, g,
      zpow_sub₀ (hu₀ j), div_eq_mul_inv]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hentries (i k : I) : ∑ j, g j i k =
      if i = k then ((∑ j, t j / t p : ℝ) : ℂ) else 0 := by
    by_cases hik : i = k
    · subst k
      simp [g, K]
    · have hd : (a i : ℝ) - a k ≠ 0 := by exact_mod_cast sub_ne_zero.mpr (ha.ne hik)
      simp only [g, K, Matrix.of_apply, if_neg hik, if_neg hd, Complex.ofReal_div]
      calc
        _ = (∑ j, (Real.sinh (t j * ((a i : ℝ) - a k)) : ℂ) * u j ^ (a i - a k)) /
            (Real.sinh (t p * ((a i : ℝ) - a k)) : ℂ) := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = 0 := by rw [← Int.cast_sub, hmoment i k hik, zero_div]
  have houter (i k : I) : K p i k = 1 := by
    by_cases hd : (a i : ℝ) - a k = 0
    · simp [K, hd, hT.ne']
    · have hs : Real.sinh (t p * ((a i : ℝ) - a k)) ≠ 0 :=
        Real.sinh_eq_zero.not.mpr (mul_ne_zero hT.ne' hd)
      simp [K, hd, hs]
  have hQp : Q p = (Fintype.card I : ℂ) * (Fintype.card I : ℂ) := by
    simp [Q, g, houter, hp]
  have hsum : ∑ j, Q j = (Fintype.card I : ℂ) * ((∑ j, t j / t p : ℝ) : ℂ) := by
    calc
      _ = ∑ i : I, ∑ k : I, ∑ j : J, g j i k := by
        dsimp only [Q]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
      _ = _ := by simp [hentries]
  have hle := Finset.single_le_sum (s := Finset.univ) (f := Q) (fun j _ => hQ j)
    (Finset.mem_univ p)
  rw [hQp, hsum] at hle
  have hre := (Complex.le_def.mp hle).1
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hre
  have hlt : (∑ j, t j / t p) < (Fintype.card J : ℝ) := by
    calc
      _ < ∑ _ : J, (1 : ℝ) := Finset.sum_lt_sum (fun j _ => (div_le_one hT).mpr (hbound j))
        ⟨q, Finset.mem_univ _, by simp [hq]⟩
      _ = _ := by simp
  rw [← hcard] at hlt
  have hn : 0 < (Fintype.card I : ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card I)
  exact (not_lt_of_ge hre) (mul_lt_mul_of_pos_left hlt hn)

/-- The finite modulus rigidity theorem of Fu and Song, assuming their positive
semidefinite sinh-ratio kernel. -/
theorem norm_eq_of_inverse_orthogonal {I J : Type} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] (hcard : Fintype.card I = Fintype.card J)
    (a : I → ℤ) (ha : Function.Injective a) (w : J → ℂ) (hw : ∀ j, w j ≠ 0)
    (horth : ∀ i j : J, i ≠ j → ∑ l : I, (w i / w j) ^ a l = 0)
    (hkernel : ∀ {ι : Type} [Fintype ι] (a : ι → ℝ) {t T : ℝ},
      0 < T → 0 ≤ t → t ≤ T → (Matrix.of fun i j : ι =>
        ((if a i - a j = 0 then t / T else
          Real.sinh (t * (a i - a j)) / Real.sinh (T * (a i - a j)) : ℝ) : ℂ)).PosSemidef) :
    ∀ i j, ‖w i‖ = ‖w j‖ := by
  obtain ⟨p, hmax⟩ := Finite.exists_max (fun j => ‖w j‖)
  obtain ⟨q, hmin⟩ := Finite.exists_min (fun j => ‖w j‖)
  suffices h : ‖w p‖ ≤ ‖w q‖ by
    intro i j
    exact le_antisymm ((hmax i).trans (h.trans (hmin j))) ((hmax j).trans (h.trans (hmin i)))
  by_contra! hlt
  have hwpos (j : J) : 0 < ‖w j‖ := norm_pos_iff.mpr (hw j)
  let R := ‖w p‖ / ‖w q‖
  have hR : 1 < R := (one_lt_div (hwpos q)).mpr hlt
  have hRpos : 0 < R := zero_lt_one.trans hR
  let c : ℂ := (R : ℂ) / w p
  have hc : c ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr hRpos.ne') (hw p)
  let v (j : J) := c * w j
  have hv (j : J) : v j ≠ 0 := mul_ne_zero hc (hw j)
  have hvp : v p = (R : ℂ) := div_mul_cancel₀ _ (hw p)
  have hvnorm (j : J) : ‖v j‖ = ‖w j‖ / ‖w q‖ := by
    simp only [v, c, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRpos]
    dsimp only [R]
    field_simp [(hwpos p).ne', (hwpos q).ne']
  let t (j : J) := Real.log ‖v j‖
  let u (j : J) := v j / (‖v j‖ : ℂ)
  have hunit (j : J) : ‖u j‖ = 1 := by
    simp [u, hv j]
  have hu₀ (j : J) : u j ≠ 0 := norm_ne_zero_iff.mp (by rw [hunit j]; exact one_ne_zero)
  have hu (j : J) : conj (u j) = (u j)⁻¹ := (Complex.inv_eq_conj (hunit j)).symm
  have hup : u p = 1 := by
    simp [u, hvp, Real.norm_eq_abs, abs_of_pos hRpos, hRpos.ne']
  have htq : t q = 0 := by simp [t, hvnorm]
  have hT : 0 < t p := by
    dsimp only [t]
    rw [hvnorm]
    exact Real.log_pos hR
  have ht (j : J) : 0 ≤ t j := Real.log_nonneg (by
    rw [hvnorm]
    exact (one_le_div (hwpos q)).mpr (hmin j))
  have hbound (j : J) : t j ≤ t p := Real.log_le_log (norm_pos_iff.mpr (hv j)) (by
    rw [hvnorm, hvnorm]
    exact div_le_div_of_nonneg_right (hmax j) (hwpos q).le)
  have hdecomp (j : J) : ((Real.exp (t j) : ℝ) : ℂ) * u j = v j := by
    dsimp only [t, u]
    rw [Real.exp_log (norm_pos_iff.mpr (hv j))]
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hv j)))
  have hvorth (i j : J) (hij : i ≠ j) : ∑ l : I, (v i / v j) ^ a l = 0 := by
    simpa only [v, mul_div_mul_left _ _ hc] using horth i j hij
  have hrows := row_moment_of_inverse_orthogonal hcard a v hv hvorth
  apply no_positive_outer_layer hcard a ha t u hu₀ hu p q hup htq hT hbound
  · intro i k hik
    apply sinh_phase_moment t u hu
    · simpa only [hdecomp] using hrows i k hik
    · simpa only [hdecomp, neg_sub] using hrows k i hik.symm
  · intro j
    exact hkernel (fun i => (a i : ℝ)) hT (ht j) (hbound j)

end

end KnownAnalysis.Fuglede

end ModulusRigidity

section NormalizedNodes

namespace KnownAnalysis.Fuglede

open scoped BigOperators

private theorem integral_of_zpow_sum_eq_zero {I : Type*} [Fintype I] [Nonempty I]
    (a : I → ℤ) (ha : Function.Injective a) {z : ℂ} (hz : z ≠ 0)
    (hsum : ∑ l : I, z ^ a l = 0) : IsIntegral ℤ z := by
  classical
  obtain ⟨imin, -, hmin⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  let n : I → ℕ := fun l => (a l - a imin).toNat
  have hn_cast (l : I) : (n l : ℤ) = a l - a imin :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hmin l (Finset.mem_univ l)))
  have hn : Function.Injective n := by
    intro i j hij
    apply ha
    have h : (n i : ℤ) = (n j : ℤ) := congrArg Int.ofNat hij
    simp only [hn_cast] at h
    exact sub_left_inj.mp h
  obtain ⟨imax, -, hmax⟩ := Finset.exists_max_image Finset.univ n Finset.univ_nonempty
  let P : Polynomial ℤ := ∑ l : I, Polynomial.X ^ n l
  have hmonic : P.Monic := by
    apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one (n imax)
    · apply Polynomial.natDegree_sum_le_of_forall_le
      intro l hl
      exact (Polynomial.natDegree_X_pow_le (n l)).trans (hmax l hl)
    · change (∑ l : I, (Polynomial.X : Polynomial ℤ) ^ n l).coeff (n imax) = 1
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single imax]
      · exact Polynomial.coeff_X_pow_self _
      · intro l _ hl
        simp [Polynomial.coeff_X_pow, hn.ne hl.symm]
      · simp
  refine ⟨P, hmonic, ?_⟩
  change Polynomial.aeval z P = 0
  have hpow (l : I) : z ^ n l = z ^ a l / z ^ a imin := by
    rw [← zpow_natCast, hn_cast, zpow_sub₀ hz]
  simp only [P, map_sum, map_pow, Polynomial.aeval_X, hpow, ← Finset.sum_div, hsum, zero_div]

/-- The arithmetic step of Fu and Song's Theorem 1.2 (arXiv:2607.19858v1).
The common-modulus property, applied to every embedding, gives roots of unity. -/
theorem normalized_nodes_torsion {I J : Type*} [Fintype I] [Fintype J] [Nonempty I]
    (a : I → ℤ) (ha : Function.Injective a) (w : J → ℂ) (hw : ∀ j, w j ≠ 0)
    (j₀ : J) (hw0 : w j₀ = 1)
    (hortho : ∀ i j : J, i ≠ j → ∑ l : I, (w i / w j) ^ a l = 0)
    (hrigid : ∀ v : J → ℂ, (∀ j, v j ≠ 0) →
      (∀ i j : J, i ≠ j → ∑ l : I, (v i / v j) ^ a l = 0) →
      ∀ i j, ‖v i‖ = ‖v j‖) : ∀ j, ∃ q : ℕ, 0 < q ∧ w j ^ q = 1 := by
  classical
  have hw_int (j : J) : IsIntegral ℤ (w j) := by
    by_cases h : j = j₀
    · rw [h, hw0]
      exact isIntegral_one
    · apply integral_of_zpow_sum_eq_zero a ha (hw j)
      simpa only [hw0, div_one] using hortho j j₀ h
  let K := IntermediateField.adjoin ℚ (Set.range w)
  let node (j : J) : K :=
    ⟨w j, IntermediateField.subset_adjoin ℚ (Set.range w) (Set.mem_range_self j)⟩
  let incl : K →+* ℂ := algebraMap K ℂ
  have hnode (j : J) : incl (node j) = w j := rfl
  have hnode_int (j : J) : IsIntegral ℤ (node j) := by
    apply (isIntegral_algebraMap_iff incl.injective).mp
    change IsIntegral ℤ (incl (node j))
    rw [hnode]
    exact hw_int j
  let : NumberField K := {
    to_charZero := K.charZero
    to_finiteDimensional := IntermediateField.finiteDimensional_adjoin
      (K := ℚ) (S := Set.range w) (by
        rintro _ ⟨j, rfl⟩
        exact (hw_int j).tower_top) }
  have hnode_zero (j : J) : node j ≠ 0 := by
    intro h
    exact hw j (by rw [← hnode, h, map_zero])
  have hnode_one : node j₀ = 1 := incl.injective (by simpa only [hnode, map_one] using hw0)
  have hnode_ortho (i j : J) (hij : i ≠ j) : ∑ l : I, (node i / node j) ^ a l = 0 := by
    apply incl.injective
    simpa only [map_sum, map_zpow₀, map_div₀, hnode, map_zero] using hortho i j hij
  intro j
  have hnorm (φ : K →+* ℂ) : ‖φ (node j)‖ = 1 := by
    have hφ := hrigid (fun k => φ (node k))
      (fun k => (map_ne_zero φ).mpr (hnode_zero k)) (by
        intro i k hik
        simpa only [map_sum, map_zpow₀, map_div₀, map_zero] using
          congrArg φ (hnode_ortho i k hik)) j j₀
    simpa only [hnode_one, map_one, norm_one] using hφ
  obtain ⟨q, hq, hpow⟩ := NumberField.Embeddings.pow_eq_one_of_norm_eq_one K ℂ (hnode_int j) hnorm
  refine ⟨q, hq, ?_⟩
  simpa only [map_pow, hnode, map_one] using congrArg incl hpow

end KnownAnalysis.Fuglede

end NormalizedNodes

namespace KnownAnalysis.Fuglede

open scoped BigOperators

def IncommensurateSpectrumCase : Prop := ∀ (p : ℕ), 0 < p → ∀ (Γ : Finset ℝ) (A : Finset (Finset ℤ)),
  Γ.card = p → (∀ S ∈ A, S.card = p ∧ ∀ g ∈ Γ, ∀ h ∈ Γ, g ≠ h →
    ∑ k ∈ S, Complex.exp (2 * Real.pi * Complex.I * (g-h) * (k : ℝ)) = 0) →
  3 < p →
  ¬(∃ (α δ : ℝ) (f : Fin p ≃ Γ) (n : Fin p → ℤ),
    ∀ i, (f i).val = α + (i.val : ℝ)*δ + n i) →
  ¬(∃ N : ℕ, 0 < N ∧ ∀ x ∈ Γ, ∀ y ∈ Γ, ∃ n : ℤ, (N : ℝ)*(x-y) = n) →
  (∃ T : Set ℤ, ∀ S ∈ A, ∀ m : ℤ, ∃! q : {k // k ∈ S} × {t // t ∈ T}, q.1.1 + q.2.1 = m)

def Commensurate (Γ : Finset ℝ) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∀ x ∈ Γ, ∀ y ∈ Γ, ∃ n : ℤ, (N : ℝ) * (x - y) = n

def FiniteSpectrumCommensurate : Prop :=
  ∀ (Γ : Finset ℝ) (S : Finset ℤ), Γ.Nonempty → S.card = Γ.card →
    (∀ g ∈ Γ, ∀ h ∈ Γ, g ≠ h →
      ∑ k ∈ S, Complex.exp (2 * Real.pi * Complex.I * (g - h) * (k : ℝ)) = 0) →
    Commensurate Γ

theorem commensurate_of_base {Γ : Finset ℝ} {γ₀ : ℝ} {N : ℕ} (hN : 0 < N)
    (hnum : ∀ x ∈ Γ, ∃ n : ℤ, (N : ℝ) * (x - γ₀) = n) : Commensurate Γ := by
  refine ⟨N, hN, ?_⟩
  intro x hx y hy
  obtain ⟨i, hi⟩ := hnum x hx
  obtain ⟨j, hj⟩ := hnum y hy
  refine ⟨i - j, ?_⟩
  rw [Int.cast_sub, ← hi, ← hj, ← mul_sub, sub_sub_sub_cancel_right]

theorem exact_of_commensurability (hcomm : FiniteSpectrumCommensurate) :
    IncommensurateSpectrumCase := by
  classical
  intro p hp Γ A hΓ hA _ _ hincommensurate
  by_cases hf : A.Nonempty
  · obtain ⟨S, hS⟩ := hf
    exact (hincommensurate (hcomm Γ S (Finset.card_pos.mp (hΓ.symm ▸ hp))
      ((hA S hS).1.trans hΓ.symm) (hA S hS).2)).elim
  · exact ⟨∅, fun S hS => (hf ⟨S, hS⟩).elim⟩

private noncomputable def phase (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

private lemma phase_ne_zero (x : ℝ) : phase x ≠ 0 := Complex.exp_ne_zero _

private lemma phase_zero : phase 0 = 1 := by simp [phase]

private lemma phase_sub (x y : ℝ) : phase (x - y) = phase x / phase y := by
  rw [phase, phase, phase, Complex.ofReal_sub, mul_sub, Complex.exp_sub]

private lemma phase_zpow (x : ℝ) (k : ℤ) : phase (x * (k : ℝ)) = phase x ^ k := by
  rw [phase, phase, ← Complex.exp_int_mul, Complex.ofReal_mul, Complex.ofReal_intCast]
  congr 1
  ring

private lemma phase_mul (x y : ℝ) :
    phase (x * y) = Complex.exp (2 * Real.pi * Complex.I * x * y) := by
  rw [phase, Complex.ofReal_mul, ← mul_assoc]

private lemma phase_eq_one_iff (x : ℝ) : phase x = 1 ↔ ∃ n : ℤ, x = n := by
  rw [phase, Complex.exp_eq_one_iff]
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hc : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hπ) Complex.I_ne_zero
  constructor
  · rintro ⟨n, hn⟩
    have hcast : (x : ℂ) = (n : ℂ) :=
      mul_left_cancel₀ hc (hn.trans (mul_comm _ _))
    exact ⟨n, by exact_mod_cast hcast⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, by rw [Complex.ofReal_intCast, mul_comm]⟩

theorem finiteSpectrumCommensurate : FiniteSpectrumCommensurate := by
  classical
  intro Γ S hΓ hcard hortho
  have hS : S.Nonempty := Finset.card_pos.mp (hcard.symm ▸ Finset.card_pos.mpr hΓ)
  obtain ⟨γ₀, hγ₀⟩ := hΓ
  let i₀ : Γ := ⟨γ₀, hγ₀⟩
  let : Nonempty Γ := ⟨i₀⟩
  let : Nonempty S := ⟨⟨hS.choose, hS.choose_spec⟩⟩
  let w : Γ → ℂ := fun i => phase ((i : ℝ) - γ₀)
  have hw0 : w i₀ = 1 := by simp [w, i₀, phase_zero]
  have hsum (i j : Γ) (hij : i ≠ j) : ∑ k : S, (w i / w j) ^ (k : ℤ) = 0 := by
    simp only [w, ← phase_sub, ← phase_zpow, sub_sub_sub_cancel_right]
    rw [Finset.sum_coe_sort S (fun k => phase (((i : ℝ) - (j : ℝ)) * (k : ℝ)))]
    simpa only [phase_mul, Complex.ofReal_sub] using
      hortho i i.property j j.property (fun h => hij (Subtype.ext h))
  have hsize : Fintype.card S = Fintype.card Γ := by simpa using hcard
  have htorsion := normalized_nodes_torsion (fun k : S => (k : ℤ)) Subtype.val_injective
    w (fun _ => phase_ne_zero _) i₀ hw0 hsum (by
      intro v hv hs
      apply norm_eq_of_inverse_orthogonal hsize (fun k : S => (k : ℤ))
        Subtype.val_injective v hv hs
      intro ι _ a t T hT ht htT
      simpa only [hyperbolicRatio] using hyperbolicRatio_posSemidef a hT ht htT)
  choose q hq hqpow using htorsion
  let N : ℕ := ∏ i : Γ, q i
  have hN : 0 < N := Finset.prod_pos (fun i _ => hq i)
  have hwN (i : Γ) : w i ^ N = 1 := by
    have hd : q i ∣ N := Finset.dvd_prod_of_mem q (Finset.mem_univ i)
    obtain ⟨m, hm⟩ := hd
    rw [hm, pow_mul, hqpow i, one_pow]
  apply commensurate_of_base (γ₀ := γ₀) hN
  intro x hx
  apply (phase_eq_one_iff _).1
  rw [mul_comm, ← Int.cast_natCast, phase_zpow, zpow_natCast]
  exact hwN ⟨x, hx⟩

theorem incommensurateSpectrumCase : IncommensurateSpectrumCase :=
  exact_of_commensurability finiteSpectrumCommensurate

end KnownAnalysis.Fuglede

theorem OMA.solution : OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R2.H2 :=
  KnownAnalysis.Fuglede.incommensurateSpectrumCase
