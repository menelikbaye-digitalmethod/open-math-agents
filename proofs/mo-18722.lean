import OMAStatements.S_mo_18722
import Mathlib

open TensorProduct Quaternion

namespace OMA.P_mo_18722

/-! ## Step 1: The quadratic field Q(sqrt 2) -/

structure QSqrt2 : Type where
  re : ℚ
  im : ℚ
  deriving DecidableEq

namespace QSqrt2

lemma ext {x y : QSqrt2} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x
  cases y
  cases h1
  cases h2
  rfl

instance : Zero QSqrt2 := ⟨⟨0, 0⟩⟩
instance : One QSqrt2 := ⟨⟨1, 0⟩⟩
instance : Add QSqrt2 := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg QSqrt2 := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub QSqrt2 := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul QSqrt2 :=
  ⟨fun x y => ⟨x.re * y.re + 2 * x.im * y.im, x.re * y.im + x.im * y.re⟩⟩

@[simp] lemma re_zero : (0 : QSqrt2).re = 0 := rfl
@[simp] lemma im_zero : (0 : QSqrt2).im = 0 := rfl
@[simp] lemma re_one : (1 : QSqrt2).re = 1 := rfl
@[simp] lemma im_one : (1 : QSqrt2).im = 0 := rfl
@[simp] lemma re_add (x y : QSqrt2) : (x + y).re = x.re + y.re := rfl
@[simp] lemma im_add (x y : QSqrt2) : (x + y).im = x.im + y.im := rfl
@[simp] lemma re_neg (x : QSqrt2) : (-x).re = -x.re := rfl
@[simp] lemma im_neg (x : QSqrt2) : (-x).im = -x.im := rfl
@[simp] lemma re_sub (x y : QSqrt2) : (x - y).re = x.re - y.re := rfl
@[simp] lemma im_sub (x y : QSqrt2) : (x - y).im = x.im - y.im := rfl
@[simp] lemma re_mul (x y : QSqrt2) : (x * y).re = x.re * y.re + 2 * x.im * y.im := rfl
@[simp] lemma im_mul (x y : QSqrt2) : (x * y).im = x.re * y.im + x.im * y.re := rfl

instance : CommRing QSqrt2 where
  add_assoc a b c := by apply ext <;> simp <;> ring
  zero_add a := by apply ext <;> simp
  add_zero a := by apply ext <;> simp
  add_comm a b := by apply ext <;> simp <;> ring
  neg_add_cancel a := by apply ext <;> simp
  sub_eq_add_neg a b := by apply ext <;> simp <;> ring
  mul_assoc a b c := by apply ext <;> simp <;> ring
  one_mul a := by apply ext <;> simp
  mul_one a := by apply ext <;> simp
  mul_comm a b := by apply ext <;> simp <;> ring
  left_distrib a b c := by apply ext <;> simp <;> ring
  right_distrib a b c := by apply ext <;> simp <;> ring
  zero_mul a := by apply ext <;> simp
  mul_zero a := by apply ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Nontrivial QSqrt2 :=
  ⟨⟨0, 1, fun h => by have := congrArg QSqrt2.re h; norm_num at this⟩⟩

noncomputable def toReal : QSqrt2 →+* ℝ where
  toFun x := (x.re : ℝ) + (x.im : ℝ) * Real.sqrt 2
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by simp; ring
  map_mul' x y := by
    simp only [re_mul, im_mul, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    linear_combination -((x.im : ℝ) * (y.im : ℝ) * hsq)

lemma toReal_injective : Function.Injective toReal := by
  intro x y h
  have h0 : toReal (x - y) = 0 := by rw [map_sub, h, sub_self]
  simp only [toReal, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, re_sub, im_sub] at h0
  by_cases him : x.im - y.im = 0
  · have hre : x.re - y.re = 0 := by
      have himR : ((x.im - y.im : ℚ) : ℝ) = 0 := by exact_mod_cast him
      rw [himR, zero_mul, add_zero] at h0
      exact_mod_cast h0
    apply ext <;> linarith
  · exfalso
    have hsqrt : Real.sqrt 2 = (((-(x.re - y.re) / (x.im - y.im) : ℚ)) : ℝ) := by
      have himR : (x.im : ℝ) - (y.im : ℝ) ≠ 0 := by exact_mod_cast him
      push_cast at h0 ⊢
      field_simp [himR]
      linarith
    exact absurd hsqrt (irrational_sqrt_two.ne_rat _)

lemma norm_ne_zero {x : QSqrt2} (hx : x ≠ 0) : x.re ^ 2 - 2 * x.im ^ 2 ≠ 0 := by
  intro h
  have hreal : toReal x * toReal ⟨x.re, -x.im⟩ = 0 := by
    have hre : ((x.re : ℝ) ^ 2 - 2 * (x.im : ℝ) ^ 2) = 0 := by exact_mod_cast h
    simp only [toReal, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_neg]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination hre - (x.im : ℝ) ^ 2 * hsq
  rcases mul_eq_zero.mp hreal with h1 | h2
  · exact hx (toReal_injective (by simpa using h1))
  · have hconj : (⟨x.re, -x.im⟩ : QSqrt2) = 0 := toReal_injective (by simpa using h2)
    have hre : x.re = 0 := congrArg QSqrt2.re hconj
    have him : -x.im = 0 := congrArg QSqrt2.im hconj
    exact hx (ext hre (neg_eq_zero.mp him))

noncomputable instance : Inv QSqrt2 :=
  ⟨fun x => let n := x.re ^ 2 - 2 * x.im ^ 2; ⟨x.re / n, -x.im / n⟩⟩

noncomputable instance : Field QSqrt2 where
  inv_zero := by apply ext <;> simp [Inv.inv]
  mul_inv_cancel x hx := by
    have hn := norm_ne_zero hx
    apply ext <;> simp [Inv.inv] <;> field_simp [hn] <;> ring
  nnqsmul := _
  nnqsmul_def _ _ := rfl
  qsmul := _
  qsmul_def _ _ := rfl

instance : CharZero QSqrt2 :=
  ⟨fun m n h => by have := congrArg toReal h; simpa using this⟩

lemma sum_four_squares_eq_zero {a b c d : QSqrt2}
    (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have hr : (toReal a) ^ 2 + (toReal b) ^ 2 + (toReal c) ^ 2 + (toReal d) ^ 2 = 0 := by
    have := congrArg toReal h
    simpa [map_add, map_pow, map_zero] using this
  have hsa := sq_nonneg (toReal a)
  have hsb := sq_nonneg (toReal b)
  have hsc := sq_nonneg (toReal c)
  have hsd := sq_nonneg (toReal d)
  have ha : toReal a = 0 := by nlinarith
  have hb : toReal b = 0 := by nlinarith
  have hc : toReal c = 0 := by nlinarith
  have hd : toReal d = 0 := by nlinarith
  refine ⟨toReal_injective (by simpa using ha), toReal_injective (by simpa using hb),
    toReal_injective (by simpa using hc), toReal_injective (by simpa using hd)⟩

def inclQ : ℚ →+* QSqrt2 where
  toFun q := ⟨q, 0⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := by apply ext <;> simp
  map_mul' _ _ := by apply ext <;> simp

lemma inclQ_injective : Function.Injective inclQ := by
  intro a b h
  exact congrArg QSqrt2.re h

def sigmaQ : QSqrt2 ≃+* QSqrt2 where
  toFun x := ⟨x.re, -x.im⟩
  invFun x := ⟨x.re, -x.im⟩
  left_inv x := by apply ext <;> simp
  right_inv x := by apply ext <;> simp
  map_mul' x y := by apply ext <;> simp; ring
  map_add' x y := by apply ext <;> simp; ring

@[simp] lemma sigmaQ_sigmaQ (x : QSqrt2) : sigmaQ (sigmaQ x) = x := by
  apply ext <;> simp [sigmaQ]

@[simp] lemma sigmaQ_inclQ (q : ℚ) : sigmaQ (inclQ q) = inclQ q := by
  apply ext <;> simp [sigmaQ, inclQ]

@[simp] lemma sigmaQ_sqrt2 : sigmaQ ⟨0, 1⟩ = -⟨0, 1⟩ := by
  apply ext <;> simp [sigmaQ]

end QSqrt2

/-! ## Step 2: Rational function fields Z = Q(t) and F2 = Q(sqrt 2)(t) -/

abbrev Z : Type := RatFunc ℚ
abbrev F2 : Type := RatFunc QSqrt2

section Fields

open scoped nonZeroDivisors Polynomial

noncomputable def inclF : Z →+* F2 :=
  RatFunc.mapRingHom (Polynomial.mapRingHom QSqrt2.inclQ) (by
    intro p hp
    rw [Submonoid.mem_comap]
    rw [mem_nonZeroDivisors_iff_ne_zero] at hp ⊢
    intro h0
    apply hp
    exact Polynomial.map_injective QSqrt2.inclQ QSqrt2.inclQ_injective (by simpa using h0))

lemma inclF_injective : Function.Injective inclF := by
  intro a b h
  induction a using RatFunc.induction_on with | f p1 q1 hq1 =>
  induction b using RatFunc.induction_on with | f p2 q2 hq2 =>
  simp only [inclF, RatFunc.coe_mapRingHom_eq_coe_map, RatFunc.map_apply_div_ne_zero _ _ _ _ hq1,
    RatFunc.map_apply_div_ne_zero _ _ _ _ hq2] at h
  have hq1' : Polynomial.map QSqrt2.inclQ q1 ≠ 0 :=
    fun h0 => hq1 (Polynomial.map_injective _ QSqrt2.inclQ_injective (by simpa using h0))
  have hq2' : Polynomial.map QSqrt2.inclQ q2 ≠ 0 :=
    fun h0 => hq2 (Polynomial.map_injective _ QSqrt2.inclQ_injective (by simpa using h0))
  have h1 := (div_eq_div_iff (RatFunc.algebraMap_ne_zero hq1') (RatFunc.algebraMap_ne_zero hq2')).mp h
  rw [← map_mul, ← map_mul] at h1
  have h2 := RatFunc.algebraMap_injective QSqrt2 h1
  simp only [Polynomial.coe_mapRingHom, ← Polynomial.map_mul] at h2
  have h3 := Polynomial.map_injective _ QSqrt2.inclQ_injective h2
  rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero hq1) (RatFunc.algebraMap_ne_zero hq2)]
  rw [← map_mul, ← map_mul, h3]

noncomputable def sigmaP : Polynomial QSqrt2 ≃+* Polynomial QSqrt2 :=
  Polynomial.mapEquiv QSqrt2.sigmaQ

@[simp] lemma sigmaP_sigmaP (p : Polynomial QSqrt2) : sigmaP (sigmaP p) = p := by
  simp only [sigmaP, Polynomial.mapEquiv_apply, Polynomial.map_map]
  rw [show (QSqrt2.sigmaQ : QSqrt2 →+* QSqrt2).comp (QSqrt2.sigmaQ : QSqrt2 →+* QSqrt2) =
      RingHom.id _ from RingHom.ext (fun x => by simp)]
  simp

@[simp] lemma sigmaP_X : sigmaP Polynomial.X = Polynomial.X := by
  simp [sigmaP]

@[simp] lemma sigmaP_C (c : QSqrt2) : sigmaP (Polynomial.C c) = Polynomial.C (QSqrt2.sigmaQ c) := by
  simp [sigmaP]

noncomputable def sigmaFHom : F2 →+* F2 :=
  RatFunc.mapRingHom sigmaP.toRingHom (by
    intro p hp
    rw [Submonoid.mem_comap]
    rw [mem_nonZeroDivisors_iff_ne_zero] at hp ⊢
    intro h0
    apply hp
    exact sigmaP.injective (by simpa using h0))

lemma sigmaFHom_invol (x : F2) : sigmaFHom (sigmaFHom x) = x := by
  induction x using RatFunc.induction_on with | f p q hq =>
  have hq' : sigmaP q ≠ 0 := fun h => hq (sigmaP.injective (by simpa using h))
  simp only [sigmaFHom, RatFunc.coe_mapRingHom_eq_coe_map, RingEquiv.toRingHom_eq_coe,
    RatFunc.map_apply_div_ne_zero _ _ _ _ hq, RatFunc.map_apply_div_ne_zero _ _ _ _ hq',
    RingHom.coe_coe, sigmaP_sigmaP]

noncomputable def sigmaF : F2 ≃+* F2 where
  toFun := sigmaFHom
  invFun := sigmaFHom
  left_inv := sigmaFHom_invol
  right_inv := sigmaFHom_invol
  map_mul' := sigmaFHom.map_mul
  map_add' := sigmaFHom.map_add

@[simp] lemma sigmaF_sigmaF (x : F2) : sigmaF (sigmaF x) = x := sigmaFHom_invol x

@[simp] lemma sigmaF_X : sigmaF RatFunc.X = RatFunc.X := by
  change sigmaFHom (algebraMap (Polynomial QSqrt2) F2 Polynomial.X) = _
  rw [← div_one (algebraMap (Polynomial QSqrt2) F2 Polynomial.X),
    ← map_one (algebraMap (Polynomial QSqrt2) F2),
    sigmaFHom, RatFunc.coe_mapRingHom_eq_coe_map,
    RatFunc.map_apply_div_ne_zero _ _ _ _ (one_ne_zero : (1 : Polynomial QSqrt2) ≠ 0)]
  simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, sigmaP_X, map_one, div_one]
  rfl

@[simp] lemma sigmaF_C (c : QSqrt2) : sigmaF (RatFunc.C c) = RatFunc.C (QSqrt2.sigmaQ c) := by
  change sigmaFHom (algebraMap (Polynomial QSqrt2) F2 (Polynomial.C c)) = _
  rw [← div_one (algebraMap (Polynomial QSqrt2) F2 (Polynomial.C c)),
    ← map_one (algebraMap (Polynomial QSqrt2) F2),
    sigmaFHom, RatFunc.coe_mapRingHom_eq_coe_map,
    RatFunc.map_apply_div_ne_zero _ _ _ _ (one_ne_zero : (1 : Polynomial QSqrt2) ≠ 0)]
  simp [sigmaP_C]

@[simp] lemma sigmaF_algebraMap (p : Polynomial QSqrt2) :
    sigmaF (algebraMap (Polynomial QSqrt2) F2 p) = algebraMap (Polynomial QSqrt2) F2 (sigmaP p) := by
  rw [← div_one (algebraMap (Polynomial QSqrt2) F2 p),
    ← map_one (algebraMap (Polynomial QSqrt2) F2)]
  change sigmaFHom _ = _
  rw [sigmaFHom, RatFunc.coe_mapRingHom_eq_coe_map,
    RatFunc.map_apply_div_ne_zero _ _ _ _ (one_ne_zero : (1 : Polynomial QSqrt2) ≠ 0)]
  simp

@[simp] lemma sigmaP_map_inclQ (r : Polynomial ℚ) :
    sigmaP (Polynomial.map QSqrt2.inclQ r) = Polynomial.map QSqrt2.inclQ r := by
  simp only [sigmaP, Polynomial.mapEquiv_apply, Polynomial.map_map]
  rw [show (QSqrt2.sigmaQ : QSqrt2 →+* QSqrt2).comp QSqrt2.inclQ = QSqrt2.inclQ from
    RingHom.ext (fun x => by simp)]

@[simp] lemma sigmaF_inclF (z : Z) : sigmaF (inclF z) = inclF z := by
  induction z using RatFunc.induction_on with | f p q hq =>
  have h1 : inclF (algebraMap (Polynomial ℚ) Z p / algebraMap (Polynomial ℚ) Z q) =
      algebraMap (Polynomial QSqrt2) F2 (Polynomial.map QSqrt2.inclQ p) /
        algebraMap (Polynomial QSqrt2) F2 (Polynomial.map QSqrt2.inclQ q) := by
    rw [inclF, RatFunc.coe_mapRingHom_eq_coe_map, RatFunc.map_apply_div_ne_zero _ _ _ _ hq]
    rfl
  rw [h1, map_div₀, sigmaF_algebraMap, sigmaF_algebraMap, sigmaP_map_inclQ, sigmaP_map_inclQ]

lemma poly_eq_decomp (p : Polynomial QSqrt2) :
    ∃ p1 p2 : Polynomial ℚ,
      p = Polynomial.map QSqrt2.inclQ p1 + Polynomial.C ⟨0, 1⟩ * Polynomial.map QSqrt2.inclQ p2 := by
  refine ⟨∑ k ∈ p.support, Polynomial.monomial k (p.coeff k).re,
    ∑ k ∈ p.support, Polynomial.monomial k (p.coeff k).im, ?_⟩
  ext n
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.map_sum, Polynomial.map_monomial, Polynomial.coeff_monomial, Finset.sum_ite_eq']
  by_cases hn : n ∈ p.support
  · simp only [hn, ↓reduceIte]
    dsimp [QSqrt2.inclQ]
    apply QSqrt2.ext <;> simp only [QSqrt2.re_add, QSqrt2.im_add, QSqrt2.re_mul, QSqrt2.im_mul] <;> ring
  · simp only [hn, ↓reduceIte, mul_zero, add_zero]
    rw [Polynomial.notMem_support_iff] at hn
    exact hn

lemma poly_fixed_by_sigma {p : Polynomial QSqrt2} (hp : sigmaP p = p) :
    ∃ p0 : Polynomial ℚ, p = Polynomial.map QSqrt2.inclQ p0 := by
  rcases poly_eq_decomp p with ⟨p1, p2, rfl⟩
  refine ⟨p1, ?_⟩
  have hsig : sigmaP (Polynomial.map QSqrt2.inclQ p1 +
      Polynomial.C ⟨0, 1⟩ * Polynomial.map QSqrt2.inclQ p2) =
      Polynomial.map QSqrt2.inclQ p1 -
        Polynomial.C ⟨0, 1⟩ * Polynomial.map QSqrt2.inclQ p2 := by
    simp only [map_add, map_mul, sigmaP_C, QSqrt2.sigmaQ_sqrt2, Polynomial.C_neg,
      sigmaP_map_inclQ]
    ring
  rw [hsig] at hp
  have hzero : 2 * (Polynomial.C (⟨0, 1⟩ : QSqrt2) * Polynomial.map QSqrt2.inclQ p2) = 0 := by
    linear_combination -hp
  have hc2 : (2 : Polynomial QSqrt2) ≠ 0 := two_ne_zero
  have hcs : Polynomial.C (⟨0, 1⟩ : QSqrt2) ≠ 0 := by
    intro h
    have := congrArg (fun q : Polynomial QSqrt2 => q.coeff 0) h
    simp only [Polynomial.coeff_C_zero, Polynomial.coeff_zero] at this
    exact one_ne_zero (congrArg QSqrt2.im this)
  have hm0 : Polynomial.map QSqrt2.inclQ p2 = 0 := by
    rcases mul_eq_zero.mp hzero with h2 | hrest
    · exact absurd h2 hc2
    · rcases mul_eq_zero.mp hrest with hs | hm
      · exact absurd hs hcs
      · exact hm
  simp [hm0]

lemma f2_fixed_by_sigma {x : F2} (hx : sigmaF x = x) :
    ∃ z : Z, inclF z = x := by
  let d : Polynomial QSqrt2 := x.denom * sigmaP x.denom
  have hd_ne : d ≠ 0 := mul_ne_zero (RatFunc.denom_ne_zero x)
    (fun h => RatFunc.denom_ne_zero x (sigmaP.injective (by simpa using h)))
  have hd_fix : sigmaP d = d := by
    simp [d, map_mul, mul_comm]
  let n : Polynomial QSqrt2 := x.num * sigmaP x.denom
  have hx_eq : x = algebraMap _ F2 n / algebraMap _ F2 d := by
    rw [← RatFunc.num_div_denom x]
    have hs_ne : algebraMap (Polynomial QSqrt2) F2 (sigmaP x.denom) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (fun h => RatFunc.denom_ne_zero x (sigmaP.injective (by simpa using h)))
    simp only [n, d, map_mul]
    field_simp [hs_ne, RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero x)]
  have hn_fix : sigmaP n = n := by
    have hsig : sigmaF x = algebraMap _ F2 (sigmaP n) / algebraMap _ F2 d := by
      conv_lhs => rw [hx_eq, map_div₀, sigmaF_algebraMap, sigmaF_algebraMap, hd_fix]
    rw [hx, hx_eq] at hsig
    have hda : algebraMap (Polynomial QSqrt2) F2 d ≠ 0 := RatFunc.algebraMap_ne_zero hd_ne
    exact RatFunc.algebraMap_injective QSqrt2 ((div_eq_div_iff hda hda).mp hsig.symm |> fun h =>
      mul_right_cancel₀ hda h)
  rcases poly_fixed_by_sigma hn_fix with ⟨n0, hn0⟩
  rcases poly_fixed_by_sigma hd_fix with ⟨d0, hd0⟩
  have hd0_ne : d0 ≠ 0 := fun h => hd_ne (by simp [hd0, h])
  refine ⟨algebraMap (Polynomial ℚ) Z n0 / algebraMap (Polynomial ℚ) Z d0, ?_⟩
  simp only [inclF, RatFunc.coe_mapRingHom_eq_coe_map, RatFunc.map_apply_div_ne_zero _ _ _ _ hd0_ne,
    Polynomial.coe_mapRingHom, ← hn0, ← hd0, hx_eq]

lemma f2_decomp (x : F2) :
    ∃ z1 z2 : Z, x = inclF z1 + RatFunc.C ⟨0, 1⟩ * inclF z2 := by
  let y1 : F2 := (x + sigmaF x) / 2
  let y2 : F2 := (x - sigmaF x) / (2 * RatFunc.C ⟨0, 1⟩)
  have hy1 : sigmaF y1 = y1 := by
    simp [y1, map_div₀, map_add, map_ofNat, add_comm]
  have hy2 : sigmaF y2 = y2 := by
    simp only [y2, map_div₀, map_sub, map_mul, map_ofNat, sigmaF_C, QSqrt2.sigmaQ_sqrt2,
      map_neg, sigmaF_sigmaF]
    have hc : (RatFunc.C (⟨0, 1⟩ : QSqrt2)) ≠ 0 := by
      rw [← map_zero RatFunc.C]
      exact RatFunc.C_injective.ne (fun h => one_ne_zero (congrArg QSqrt2.im h))
    field_simp [hc]
    ring
  rcases f2_fixed_by_sigma hy1 with ⟨z1, hz1⟩
  rcases f2_fixed_by_sigma hy2 with ⟨z2, hz2⟩
  refine ⟨z1, z2, ?_⟩
  rw [hz1, hz2]
  have hc : (RatFunc.C (⟨0, 1⟩ : QSqrt2)) ≠ 0 := by
    rw [← map_zero RatFunc.C]
    exact RatFunc.C_injective.ne (fun h => one_ne_zero (congrArg QSqrt2.im h))
  dsimp [y1, y2]
  field_simp [hc]
  ring

lemma f2_decomp_unique {z1 z2 : Z}
    (h : inclF z1 + RatFunc.C ⟨0, 1⟩ * inclF z2 = 0) : z1 = 0 ∧ z2 = 0 := by
  have hs := congrArg sigmaF h
  simp only [map_add, map_mul, sigmaF_inclF, sigmaF_C, QSqrt2.sigmaQ_sqrt2, map_neg, map_zero] at hs
  have h1 : 2 * inclF z1 = 0 := by linear_combination h + hs
  have hz1 : z1 = 0 := inclF_injective (by
    rcases mul_eq_zero.mp h1 with h2 | hz
    · exact absurd h2 two_ne_zero
    · simpa using hz)
  rw [hz1, map_zero, zero_add] at h
  have hc : (RatFunc.C (⟨0, 1⟩ : QSqrt2)) ≠ 0 := by
    rw [← map_zero RatFunc.C]
    exact RatFunc.C_injective.ne (fun h => one_ne_zero (congrArg QSqrt2.im h))
  have hz2 : z2 = 0 := inclF_injective (by
    rcases mul_eq_zero.mp h with hc0 | hz
    · exact absurd hc0 hc
    · simpa using hz)
  exact ⟨hz1, hz2⟩

lemma poly_sum_four_squares_eq_zero {p0 p1 p2 p3 : Polynomial QSqrt2}
    (h : p0 ^ 2 + p1 ^ 2 + p2 ^ 2 + p3 ^ 2 = 0) :
    p0 = 0 ∧ p1 = 0 ∧ p2 = 0 ∧ p3 = 0 := by
  by_contra hne
  let N := max (max p0.natDegree p1.natDegree) (max p2.natDegree p3.natDegree)
  have hcoeff := congrArg (fun p : Polynomial QSqrt2 => p.coeff (N + N)) h
  have hsq : ∀ p : Polynomial QSqrt2, p.natDegree ≤ N →
      (p ^ 2).coeff (N + N) = (p.coeff N) ^ 2 := by
    intro p hp
    rw [sq, sq, Polynomial.coeff_mul]
    rw [Finset.sum_eq_single (N, N)]
    · intro ⟨i, j⟩ hij hne_ij
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      by_cases hi : N < i
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hi), zero_mul]
      · have hne' : i ≠ N ∨ j ≠ N := by contrapose! hne_ij; exact Prod.ext hne_ij.1 hne_ij.2
        have hj : N < j := by rcases hne' with h | h <;> omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hj), mul_zero]
    · simp
  have hc0 : (p0.coeff N) ^ 2 + (p1.coeff N) ^ 2 + (p2.coeff N) ^ 2 + (p3.coeff N) ^ 2 = 0 := by
    simp only [Polynomial.coeff_add, Polynomial.coeff_zero] at hcoeff
    rw [hsq p0 (le_trans (le_max_left _ _) (le_max_left _ _)),
      hsq p1 (le_trans (le_max_right _ _) (le_max_left _ _)),
      hsq p2 (le_trans (le_max_left _ _) (le_max_right _ _)),
      hsq p3 (le_trans (le_max_right _ _) (le_max_right _ _))] at hcoeff
    exact hcoeff
  obtain ⟨c0, c1, c2, c3⟩ := QSqrt2.sum_four_squares_eq_zero hc0
  have hzero_of : ∀ p : Polynomial QSqrt2, p.natDegree = N → p.coeff N = 0 → p = 0 := by
    intro p hdeg hcz
    by_contra hp0
    rw [← hdeg] at hcz
    exact Polynomial.leadingCoeff_ne_zero.mpr hp0 hcz
  by_cases hN : N = 0
  · have hd0 : p0.natDegree = N := by dsimp [N] at hN ⊢; omega
    have hd1 : p1.natDegree = N := by dsimp [N] at hN ⊢; omega
    have hd2 : p2.natDegree = N := by dsimp [N] at hN ⊢; omega
    have hd3 : p3.natDegree = N := by dsimp [N] at hN ⊢; omega
    exact hne ⟨hzero_of p0 hd0 c0, hzero_of p1 hd1 c1,
      hzero_of p2 hd2 c2, hzero_of p3 hd3 c3⟩
  · have hpos : p0.natDegree = N ∨ p1.natDegree = N ∨ p2.natDegree = N ∨ p3.natDegree = N := by
      dsimp [N]; omega
    rcases hpos with hp | hp | hp | hp
    · exact absurd (hzero_of p0 hp c0) (fun h0 => by simp [h0] at hp; exact hN hp.symm)
    · exact absurd (hzero_of p1 hp c1) (fun h0 => by simp [h0] at hp; exact hN hp.symm)
    · exact absurd (hzero_of p2 hp c2) (fun h0 => by simp [h0] at hp; exact hN hp.symm)
    · exact absurd (hzero_of p3 hp c3) (fun h0 => by simp [h0] at hp; exact hN hp.symm)

lemma f2_sum_four_squares_eq_zero {a b c d : F2}
    (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  let D := a.denom * b.denom * c.denom * d.denom
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero
    (RatFunc.denom_ne_zero a) (RatFunc.denom_ne_zero b))
    (RatFunc.denom_ne_zero c)) (RatFunc.denom_ne_zero d)
  have hDa : algebraMap (Polynomial QSqrt2) F2 D ≠ 0 := RatFunc.algebraMap_ne_zero hD
  have hmul : (D * (a.num * (b.denom * c.denom * d.denom))) = 0 ∨ True := Or.inr trivial
  let pa := a.num * (b.denom * c.denom * d.denom)
  let pb := b.num * (a.denom * c.denom * d.denom)
  let pc := c.num * (a.denom * b.denom * d.denom)
  let pd := d.num * (a.denom * b.denom * c.denom)
  have ha_eq : algebraMap (Polynomial QSqrt2) F2 D * a = algebraMap _ F2 pa := by
    conv_lhs => rw [← RatFunc.num_div_denom a]
    simp only [D, pa, map_mul]
    field_simp [RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero a)]
  have hb_eq : algebraMap (Polynomial QSqrt2) F2 D * b = algebraMap _ F2 pb := by
    conv_lhs => rw [← RatFunc.num_div_denom b]
    simp only [D, pb, map_mul]
    field_simp [RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero b)]
  have hc_eq : algebraMap (Polynomial QSqrt2) F2 D * c = algebraMap _ F2 pc := by
    conv_lhs => rw [← RatFunc.num_div_denom c]
    simp only [D, pc, map_mul]
    field_simp [RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero c)]
  have hd_eq : algebraMap (Polynomial QSqrt2) F2 D * d = algebraMap _ F2 pd := by
    conv_lhs => rw [← RatFunc.num_div_denom d]
    simp only [D, pd, map_mul]
    field_simp [RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero d)]
  have hsumF : algebraMap (Polynomial QSqrt2) F2 (pa ^ 2 + pb ^ 2 + pc ^ 2 + pd ^ 2) = 0 := by
    simp only [map_add, map_pow, ← ha_eq, ← hb_eq, ← hc_eq, ← hd_eq]
    linear_combination (algebraMap (Polynomial QSqrt2) F2 D) ^ 2 * h
  have hsumP : pa ^ 2 + pb ^ 2 + pc ^ 2 + pd ^ 2 = 0 :=
    RatFunc.algebraMap_injective QSqrt2 (by simpa using hsumF)
  obtain ⟨hpa, hpb, hpc, hpd⟩ := poly_sum_four_squares_eq_zero hsumP
  have ha0 : a = 0 := mul_left_cancel₀ hDa (by rw [ha_eq, hpa, map_zero, mul_zero])
  have hb0 : b = 0 := mul_left_cancel₀ hDa (by rw [hb_eq, hpb, map_zero, mul_zero])
  have hc0 : c = 0 := mul_left_cancel₀ hDa (by rw [hc_eq, hpc, map_zero, mul_zero])
  have hd0 : d = 0 := mul_left_cancel₀ hDa (by rw [hd_eq, hpd, map_zero, mul_zero])
  exact ⟨ha0, hb0, hc0, hd0⟩

end Fields

/-! ## Step 3: Quaternion algebras and the twisted algebra DAlg -/

abbrev Q : Type := Quaternion F2
abbrev QP : Type := Quaternion (Polynomial QSqrt2)

noncomputable def mapQ {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    Quaternion R →+* Quaternion S where
  toFun q := ⟨f q.re, f q.imI, f q.imJ, f q.imK⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp <;> rfl
  map_mul' x y := by
    ext
    · simp only [Quaternion.re_mul, map_sub, map_mul]
      erw [Quaternion.re_mul]
    · simp only [Quaternion.imI_mul, map_sub, map_add, map_mul]
      erw [Quaternion.imI_mul]
    · simp only [Quaternion.imJ_mul, map_sub, map_add, map_mul]
      erw [Quaternion.imJ_mul]
    · simp only [Quaternion.imK_mul, map_sub, map_add, map_mul]
      erw [Quaternion.imK_mul]

@[simp] lemma re_mapQ {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (q : Quaternion R) :
    (mapQ f q).re = f q.re := rfl
@[simp] lemma imI_mapQ {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (q : Quaternion R) :
    (mapQ f q).imI = f q.imI := rfl
@[simp] lemma imJ_mapQ {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (q : Quaternion R) :
    (mapQ f q).imJ = f q.imJ := rfl
@[simp] lemma imK_mapQ {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (q : Quaternion R) :
    (mapQ f q).imK = f q.imK := rfl

lemma mapQ_smul {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (r : R) (q : Quaternion R) :
    mapQ f (r • q) = f r • mapQ f q := by
  ext <;> simp

lemma mapQ_algebraMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (r : R) :
    mapQ f (algebraMap R (Quaternion R) r) = algebraMap S (Quaternion S) (f r) := by
  ext <;> simp

noncomputable def sigmaQuat : Q ≃+* Q where
  toFun := mapQ sigmaF.toRingHom
  invFun := mapQ sigmaF.toRingHom
  left_inv q := by ext <;> simp
  right_inv q := by ext <;> simp
  map_mul' := (mapQ sigmaF.toRingHom).map_mul
  map_add' := (mapQ sigmaF.toRingHom).map_add

@[simp] lemma re_sigmaQuat (q : Q) : (sigmaQuat q).re = sigmaF q.re := rfl
@[simp] lemma imI_sigmaQuat (q : Q) : (sigmaQuat q).imI = sigmaF q.imI := rfl
@[simp] lemma imJ_sigmaQuat (q : Q) : (sigmaQuat q).imJ = sigmaF q.imJ := rfl
@[simp] lemma imK_sigmaQuat (q : Q) : (sigmaQuat q).imK = sigmaF q.imK := rfl

lemma sigmaQuat_apply (q : Q) :
    sigmaQuat q = ⟨sigmaF q.re, sigmaF q.imI, sigmaF q.imJ, sigmaF q.imK⟩ := rfl

@[simp] lemma sigmaQuat_sigmaQuat (q : Q) : sigmaQuat (sigmaQuat q) = q := by
  ext <;> simp

@[simp] lemma sigmaQuat_smul (f : F2) (q : Q) :
    sigmaQuat (f • q) = sigmaF f • sigmaQuat q := by
  ext <;> simp

@[simp] lemma sigmaQuat_algebraMap (f : F2) :
    sigmaQuat (algebraMap F2 Q f) = algebraMap F2 Q (sigmaF f) := by
  ext <;> simp

structure DAlg : Type where
  fst : Q
  snd : Q

namespace DAlg

lemma ext {x y : DAlg} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x
  cases y
  cases h1
  cases h2
  rfl

noncomputable instance : Zero DAlg := ⟨⟨0, 0⟩⟩
noncomputable instance : One DAlg := ⟨⟨1, 0⟩⟩
noncomputable instance : Add DAlg := ⟨fun x y => ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
noncomputable instance : Neg DAlg := ⟨fun x => ⟨-x.fst, -x.snd⟩⟩
noncomputable instance : Sub DAlg := ⟨fun x y => ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
noncomputable instance : Mul DAlg :=
  ⟨fun x y => ⟨x.fst * y.fst + (RatFunc.X : F2) • (x.snd * sigmaQuat y.snd),
    x.fst * y.snd + x.snd * sigmaQuat y.fst⟩⟩

@[simp] lemma fst_zero : (0 : DAlg).fst = 0 := rfl
@[simp] lemma snd_zero : (0 : DAlg).snd = 0 := rfl
@[simp] lemma fst_one : (1 : DAlg).fst = 1 := rfl
@[simp] lemma snd_one : (1 : DAlg).snd = 0 := rfl
@[simp] lemma fst_add (x y : DAlg) : (x + y).fst = x.fst + y.fst := rfl
@[simp] lemma snd_add (x y : DAlg) : (x + y).snd = x.snd + y.snd := rfl
@[simp] lemma fst_neg (x : DAlg) : (-x).fst = -x.fst := rfl
@[simp] lemma snd_neg (x : DAlg) : (-x).snd = -x.snd := rfl
@[simp] lemma fst_sub (x y : DAlg) : (x - y).fst = x.fst - y.fst := rfl
@[simp] lemma snd_sub (x y : DAlg) : (x - y).snd = x.snd - y.snd := rfl
@[simp] lemma fst_mul (x y : DAlg) :
    (x * y).fst = x.fst * y.fst + (RatFunc.X : F2) • (x.snd * sigmaQuat y.snd) := rfl
@[simp] lemma snd_mul (x y : DAlg) :
    (x * y).snd = x.fst * y.snd + x.snd * sigmaQuat y.fst := rfl

noncomputable instance : Ring DAlg where
  add_assoc a b c := by apply ext <;> simp [add_assoc]
  zero_add a := by apply ext <;> simp
  add_zero a := by apply ext <;> simp
  add_comm a b := by apply ext <;> simp [add_comm]
  neg_add_cancel a := by apply ext <;> simp
  sub_eq_add_neg a b := by apply ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by
    have q_smul_mul : ∀ (r : F2) (p q : Q), (r • p) * q = r • (p * q) := by
      intro r p q
      ext <;> simp <;> ring
    have q_mul_smul : ∀ (r : F2) (p q : Q), p * (r • q) = r • (p * q) := by
      intro r p q
      ext <;> simp <;> ring
    apply ext
    · simp only [fst_mul, snd_mul, map_add, map_mul,
        sigmaQuat_sigmaQuat, add_mul, mul_add, smul_add, q_smul_mul, q_mul_smul, mul_assoc]
      abel
    · simp only [fst_mul, snd_mul, map_add, map_mul, sigmaQuat_smul, sigmaF_X,
        sigmaQuat_sigmaQuat, add_mul, mul_add, q_smul_mul, q_mul_smul, mul_assoc]
      abel
  one_mul a := by apply ext <;> simp
  mul_one a := by apply ext <;> simp
  left_distrib a b c := by
    apply ext <;> simp only [fst_mul, snd_mul, fst_add, snd_add, map_add, mul_add, smul_add] <;> abel
  right_distrib a b c := by
    apply ext <;> simp only [fst_mul, snd_mul, fst_add, snd_add, add_mul, smul_add] <;> abel
  zero_mul a := by apply ext <;> simp
  mul_zero a := by apply ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Nontrivial DAlg :=
  ⟨⟨0, 1, fun h => zero_ne_one (congrArg DAlg.fst h)⟩⟩

noncomputable instance : SMul Z DAlg :=
  ⟨fun z x => ⟨(inclF z) • x.fst, (inclF z) • x.snd⟩⟩

@[simp] lemma fst_smul (z : Z) (x : DAlg) : (z • x).fst = (inclF z) • x.fst := rfl
@[simp] lemma snd_smul (z : Z) (x : DAlg) : (z • x).snd = (inclF z) • x.snd := rfl

noncomputable instance : Algebra Z DAlg where
  algebraMap :=
    { toFun := fun z => ⟨algebraMap F2 Q (inclF z), 0⟩
      map_one' := by apply ext <;> simp
      map_zero' := by apply ext <;> simp
      map_add' := fun x y => by apply ext <;> simp
      map_mul' := fun x y => by apply ext <;> simp }
  commutes' z x := by
    apply ext
    · simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, fst_mul, mul_zero,
        map_zero, smul_zero, add_zero, zero_mul]
      exact Algebra.commutes _ _
    · simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, snd_mul, mul_zero,
        zero_mul, add_zero, zero_add, sigmaQuat_algebraMap, sigmaF_inclF]
      exact Algebra.commutes _ _
  smul_def' z x := by
    have hsm : ∀ (r : F2) (q : Q), r • q = algebraMap F2 Q r * q := by
      intro r q
      ext <;> simp
    apply ext
    · simpa [fst_mul, map_zero, mul_zero, smul_zero, add_zero] using hsm (inclF z) x.fst
    · simpa [snd_mul, map_zero, zero_mul, add_zero] using hsm (inclF z) x.snd

/-! ## Step 4: No zero divisors and DivisionRing DAlg -/

lemma quatSqrt2_mul_ne_zero {a b : Quaternion QSqrt2} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  have hnorm : a.normSq * b.normSq = 0 := by
    rw [← map_mul Quaternion.normSq a b, h, map_zero]
  have hn_nz : ∀ q : Quaternion QSqrt2, q ≠ 0 → q.normSq ≠ 0 := by
    intro q hq hqz
    have hsum : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 0 := by
      simpa [Quaternion.normSq_def', sq] using hqz
    obtain ⟨h1, h2, h3, h4⟩ := QSqrt2.sum_four_squares_eq_zero hsum
    exact hq (QuaternionAlgebra.ext h1 h2 h3 h4)
  rcases mul_eq_zero.mp hnorm with hna | hnb
  · exact hn_nz a ha hna
  · exact hn_nz b hb hnb

structure DPoly : Type where
  fst : QP
  snd : QP

lemma DPoly.ext {x y : DPoly} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x; cases y; cases h1; cases h2; rfl

noncomputable def sigmaQP : QP →+* QP := mapQ sigmaP.toRingHom

noncomputable def mulDP (x y : DPoly) : DPoly :=
  ⟨x.fst * y.fst + (Polynomial.X : Polynomial QSqrt2) • (x.snd * sigmaQP y.snd),
    x.fst * y.snd + x.snd * sigmaQP y.fst⟩

noncomputable def toDAlg (x : DPoly) : DAlg :=
  ⟨mapQ (algebraMap (Polynomial QSqrt2) F2) x.fst,
    mapQ (algebraMap (Polynomial QSqrt2) F2) x.snd⟩

lemma toDAlg_mul (x y : DPoly) : toDAlg (mulDP x y) = toDAlg x * toDAlg y := by
  have hsig : ∀ q : QP,
      mapQ (algebraMap (Polynomial QSqrt2) F2) (sigmaQP q) =
        sigmaQuat (mapQ (algebraMap (Polynomial QSqrt2) F2) q) := by
    intro q
    rw [sigmaQuat_apply]
    exact QuaternionAlgebra.ext
      (by simp [sigmaQP]) (by simp [sigmaQP]) (by simp [sigmaQP]) (by simp [sigmaQP])
  apply ext
  · simp only [toDAlg, mulDP, map_add, map_mul, mapQ_smul, RatFunc.algebraMap_X, fst_mul, hsig]
  · simp only [toDAlg, mulDP, map_add, map_mul, snd_mul, hsig]

lemma toDAlg_eq_zero_iff (x : DPoly) : toDAlg x = 0 ↔ x = ⟨0, 0⟩ := by
  constructor
  · intro h
    have h1 := congrArg DAlg.fst h
    have h2 := congrArg DAlg.snd h
    apply DPoly.ext
    · exact QuaternionAlgebra.ext
        (RatFunc.algebraMap_injective QSqrt2 (by simpa [toDAlg] using congrArg QuaternionAlgebra.re h1))
        (RatFunc.algebraMap_injective QSqrt2 (by simpa [toDAlg] using congrArg QuaternionAlgebra.imI h1))
        (RatFunc.algebraMap_injective QSqrt2 (by simpa [toDAlg] using congrArg QuaternionAlgebra.imJ h1))
        (RatFunc.algebraMap_injective QSqrt2 (by simpa [toDAlg] using congrArg QuaternionAlgebra.imK h1))
    · exact QuaternionAlgebra.ext
        (RatFunc.algebraMap_injective QSqrt2 (by simpa [toDAlg] using congrArg QuaternionAlgebra.re h2))
        (RatFunc.algebraMap_injective QSqrt2 (by simpa [toDAlg] using congrArg QuaternionAlgebra.imI h2))
        (RatFunc.algebraMap_injective QSqrt2 (by simpa [toDAlg] using congrArg QuaternionAlgebra.imJ h2))
        (RatFunc.algebraMap_injective QSqrt2 (by simpa [toDAlg] using congrArg QuaternionAlgebra.imK h2))
  · intro h
    subst h
    apply ext <;> exact QuaternionAlgebra.ext (by simp [toDAlg]) (by simp [toDAlg])
      (by simp [toDAlg]) (by simp [toDAlg])

noncomputable def qdeg (q : QP) : ℕ :=
  max (max q.re.natDegree q.imI.natDegree) (max q.imJ.natDegree q.imK.natDegree)

noncomputable def qcoeff (q : QP) (n : ℕ) : Quaternion QSqrt2 :=
  ⟨q.re.coeff n, q.imI.coeff n, q.imJ.coeff n, q.imK.coeff n⟩

lemma qdeg_re_le (q : QP) : q.re.natDegree ≤ qdeg q := le_trans (le_max_left _ _) (le_max_left _ _)
lemma qdeg_imI_le (q : QP) : q.imI.natDegree ≤ qdeg q := le_trans (le_max_right _ _) (le_max_left _ _)
lemma qdeg_imJ_le (q : QP) : q.imJ.natDegree ≤ qdeg q := le_trans (le_max_left _ _) (le_max_right _ _)
lemma qdeg_imK_le (q : QP) : q.imK.natDegree ≤ qdeg q := le_trans (le_max_right _ _) (le_max_right _ _)

lemma qcoeff_zero (n : ℕ) : qcoeff 0 n = 0 :=
  QuaternionAlgebra.ext rfl rfl rfl rfl

lemma qcoeff_add (p q : QP) (n : ℕ) : qcoeff (p + q) n = qcoeff p n + qcoeff q n := by
  have h1 : (qcoeff (p + q) n).re = (qcoeff p n + qcoeff q n).re := by
    rw [Quaternion.re_add]; rfl
  have h2 : (qcoeff (p + q) n).imI = (qcoeff p n + qcoeff q n).imI := by
    rw [Quaternion.imI_add]; rfl
  have h3 : (qcoeff (p + q) n).imJ = (qcoeff p n + qcoeff q n).imJ := by
    rw [Quaternion.imJ_add]; rfl
  have h4 : (qcoeff (p + q) n).imK = (qcoeff p n + qcoeff q n).imK := by
    rw [Quaternion.imK_add]; rfl
  exact QuaternionAlgebra.ext h1 h2 h3 h4

lemma qcoeff_X_smul (q : QP) (n : ℕ) :
    qcoeff ((Polynomial.X : Polynomial QSqrt2) • q) (n + 1) = qcoeff q n := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_
  · change ((Polynomial.X : Polynomial QSqrt2) * q.re).coeff (n + 1) = q.re.coeff n
    exact Polynomial.coeff_X_mul q.re n
  · change ((Polynomial.X : Polynomial QSqrt2) * q.imI).coeff (n + 1) = q.imI.coeff n
    exact Polynomial.coeff_X_mul q.imI n
  · change ((Polynomial.X : Polynomial QSqrt2) * q.imJ).coeff (n + 1) = q.imJ.coeff n
    exact Polynomial.coeff_X_mul q.imJ n
  · change ((Polynomial.X : Polynomial QSqrt2) * q.imK).coeff (n + 1) = q.imK.coeff n
    exact Polynomial.coeff_X_mul q.imK n

lemma qcoeff_X_smul_zero (q : QP) :
    qcoeff ((Polynomial.X : Polynomial QSqrt2) • q) 0 = 0 := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_
  · change ((Polynomial.X : Polynomial QSqrt2) * q.re).coeff 0 = 0
    exact Polynomial.coeff_X_mul_zero q.re
  · change ((Polynomial.X : Polynomial QSqrt2) * q.imI).coeff 0 = 0
    exact Polynomial.coeff_X_mul_zero q.imI
  · change ((Polynomial.X : Polynomial QSqrt2) * q.imJ).coeff 0 = 0
    exact Polynomial.coeff_X_mul_zero q.imJ
  · change ((Polynomial.X : Polynomial QSqrt2) * q.imK).coeff 0 = 0
    exact Polynomial.coeff_X_mul_zero q.imK

lemma qcoeff_gt (q : QP) {n : ℕ} (hn : qdeg q < n) : qcoeff q n = 0 := by
  exact QuaternionAlgebra.ext
    (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (qdeg_re_le q) hn))
    (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (qdeg_imI_le q) hn))
    (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (qdeg_imJ_le q) hn))
    (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (qdeg_imK_le q) hn))

lemma qcoeff_X_smul_gt (q : QP) {n : ℕ} (hn : qdeg q + 1 < n) :
    qcoeff ((Polynomial.X : Polynomial QSqrt2) • q) n = 0 := by
  cases n with
  | zero => exact qcoeff_X_smul_zero q
  | succ m =>
    rw [qcoeff_X_smul]
    exact qcoeff_gt q (by omega)

lemma qcoeff_sigmaQP (q : QP) (n : ℕ) :
    qcoeff (sigmaQP q) n = mapQ QSqrt2.sigmaQ.toRingHom (qcoeff q n) := by
  have h1 : (qcoeff (sigmaQP q) n).re = (mapQ QSqrt2.sigmaQ.toRingHom (qcoeff q n)).re := by
    rw [re_mapQ]; simp [qcoeff, sigmaQP, sigmaP, Polynomial.coeff_map]
  have h2 : (qcoeff (sigmaQP q) n).imI = (mapQ QSqrt2.sigmaQ.toRingHom (qcoeff q n)).imI := by
    rw [imI_mapQ]; simp [qcoeff, sigmaQP, sigmaP, Polynomial.coeff_map]
  have h3 : (qcoeff (sigmaQP q) n).imJ = (mapQ QSqrt2.sigmaQ.toRingHom (qcoeff q n)).imJ := by
    rw [imJ_mapQ]; simp [qcoeff, sigmaQP, sigmaP, Polynomial.coeff_map]
  have h4 : (qcoeff (sigmaQP q) n).imK = (mapQ QSqrt2.sigmaQ.toRingHom (qcoeff q n)).imK := by
    rw [imK_mapQ]; simp [qcoeff, sigmaQP, sigmaP, Polynomial.coeff_map]
  exact QuaternionAlgebra.ext h1 h2 h3 h4

lemma qdeg_sigmaQP (q : QP) : qdeg (sigmaQP q) = qdeg q := by
  simp only [qdeg, sigmaQP, re_mapQ, imI_mapQ, imJ_mapQ, imK_mapQ, RingEquiv.toRingHom_eq_coe]
  have hnd : ∀ p : Polynomial QSqrt2, (sigmaP p).natDegree = p.natDegree := fun p =>
    Polynomial.natDegree_map_eq_of_injective QSqrt2.sigmaQ.injective p
  simp [hnd]

lemma sigmaQP_ne_zero {q : QP} (hq : q ≠ 0) : sigmaQP q ≠ 0 := by
  intro h
  apply hq
  exact QuaternionAlgebra.ext
    (sigmaP.injective (by simpa [sigmaQP] using congrArg QuaternionAlgebra.re h))
    (sigmaP.injective (by simpa [sigmaQP] using congrArg QuaternionAlgebra.imI h))
    (sigmaP.injective (by simpa [sigmaQP] using congrArg QuaternionAlgebra.imJ h))
    (sigmaP.injective (by simpa [sigmaQP] using congrArg QuaternionAlgebra.imK h))

private lemma poly_mul_coeff_eq {a b : Polynomial QSqrt2} {N1 N2 : ℕ}
    (ha : a.natDegree ≤ N1) (hb : b.natDegree ≤ N2) :
    (a * b).coeff (N1 + N2) = a.coeff N1 * b.coeff N2 := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (N1, N2)]
  · intro ⟨i, j⟩ hij hne
    have hij' : i + j = N1 + N2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    have hne' : ¬ (i = N1 ∧ j = N2) := fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)
    by_cases hi : N1 < i
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ha hi), zero_mul]
    · have hj : N2 < j := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hb hj), mul_zero]
  · simp

private lemma poly_mul_coeff_gt {a b : Polynomial QSqrt2} {N1 N2 n : ℕ}
    (ha : a.natDegree ≤ N1) (hb : b.natDegree ≤ N2) (hn : N1 + N2 < n) :
    (a * b).coeff n = 0 := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_zero]
  intro ⟨i, j⟩ hij
  have hij' : i + j = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  by_cases hi : N1 < i
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ha hi), zero_mul]
  · have hj : N2 < j := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hb hj), mul_zero]

lemma qcoeff_mul_eq (p q : QP) :
    qcoeff (p * q) (qdeg p + qdeg q) = qcoeff p (qdeg p) * qcoeff q (qdeg q) := by
  have h1 : (qcoeff (p * q) (qdeg p + qdeg q)).re = (qcoeff p (qdeg p) * qcoeff q (qdeg q)).re := by
    rw [Quaternion.re_mul (qcoeff p (qdeg p)) (qcoeff q (qdeg q))]
    dsimp [qcoeff]
    rw [Quaternion.re_mul p q]
    simp [poly_mul_coeff_eq (qdeg_re_le p) (qdeg_re_le q),
      poly_mul_coeff_eq (qdeg_imI_le p) (qdeg_imI_le q),
      poly_mul_coeff_eq (qdeg_imJ_le p) (qdeg_imJ_le q),
      poly_mul_coeff_eq (qdeg_imK_le p) (qdeg_imK_le q)]
  have h2 : (qcoeff (p * q) (qdeg p + qdeg q)).imI = (qcoeff p (qdeg p) * qcoeff q (qdeg q)).imI := by
    rw [Quaternion.imI_mul (qcoeff p (qdeg p)) (qcoeff q (qdeg q))]
    dsimp [qcoeff]
    rw [Quaternion.imI_mul p q]
    simp [poly_mul_coeff_eq (qdeg_re_le p) (qdeg_imI_le q),
      poly_mul_coeff_eq (qdeg_imI_le p) (qdeg_re_le q),
      poly_mul_coeff_eq (qdeg_imJ_le p) (qdeg_imK_le q),
      poly_mul_coeff_eq (qdeg_imK_le p) (qdeg_imJ_le q)]
  have h3 : (qcoeff (p * q) (qdeg p + qdeg q)).imJ = (qcoeff p (qdeg p) * qcoeff q (qdeg q)).imJ := by
    rw [Quaternion.imJ_mul (qcoeff p (qdeg p)) (qcoeff q (qdeg q))]
    dsimp [qcoeff]
    rw [Quaternion.imJ_mul p q]
    simp [poly_mul_coeff_eq (qdeg_re_le p) (qdeg_imJ_le q),
      poly_mul_coeff_eq (qdeg_imI_le p) (qdeg_imK_le q),
      poly_mul_coeff_eq (qdeg_imJ_le p) (qdeg_re_le q),
      poly_mul_coeff_eq (qdeg_imK_le p) (qdeg_imI_le q)]
  have h4 : (qcoeff (p * q) (qdeg p + qdeg q)).imK = (qcoeff p (qdeg p) * qcoeff q (qdeg q)).imK := by
    rw [Quaternion.imK_mul (qcoeff p (qdeg p)) (qcoeff q (qdeg q))]
    dsimp [qcoeff]
    rw [Quaternion.imK_mul p q]
    simp [poly_mul_coeff_eq (qdeg_re_le p) (qdeg_imK_le q),
      poly_mul_coeff_eq (qdeg_imI_le p) (qdeg_imJ_le q),
      poly_mul_coeff_eq (qdeg_imJ_le p) (qdeg_imI_le q),
      poly_mul_coeff_eq (qdeg_imK_le p) (qdeg_re_le q)]
  exact QuaternionAlgebra.ext h1 h2 h3 h4

lemma qcoeff_mul_gt (p q : QP) {n : ℕ} (hn : qdeg p + qdeg q < n) :
    qcoeff (p * q) n = 0 := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_
  · dsimp [qcoeff]
    rw [Quaternion.re_mul p q]
    simp [poly_mul_coeff_gt (qdeg_re_le p) (qdeg_re_le q) hn,
      poly_mul_coeff_gt (qdeg_imI_le p) (qdeg_imI_le q) hn,
      poly_mul_coeff_gt (qdeg_imJ_le p) (qdeg_imJ_le q) hn,
      poly_mul_coeff_gt (qdeg_imK_le p) (qdeg_imK_le q) hn]
  · dsimp [qcoeff]
    rw [Quaternion.imI_mul p q]
    simp [poly_mul_coeff_gt (qdeg_re_le p) (qdeg_imI_le q) hn,
      poly_mul_coeff_gt (qdeg_imI_le p) (qdeg_re_le q) hn,
      poly_mul_coeff_gt (qdeg_imJ_le p) (qdeg_imK_le q) hn,
      poly_mul_coeff_gt (qdeg_imK_le p) (qdeg_imJ_le q) hn]
  · dsimp [qcoeff]
    rw [Quaternion.imJ_mul p q]
    simp [poly_mul_coeff_gt (qdeg_re_le p) (qdeg_imJ_le q) hn,
      poly_mul_coeff_gt (qdeg_imI_le p) (qdeg_imK_le q) hn,
      poly_mul_coeff_gt (qdeg_imJ_le p) (qdeg_re_le q) hn,
      poly_mul_coeff_gt (qdeg_imK_le p) (qdeg_imI_le q) hn]
  · dsimp [qcoeff]
    rw [Quaternion.imK_mul p q]
    simp [poly_mul_coeff_gt (qdeg_re_le p) (qdeg_imK_le q) hn,
      poly_mul_coeff_gt (qdeg_imI_le p) (qdeg_imJ_le q) hn,
      poly_mul_coeff_gt (qdeg_imJ_le p) (qdeg_imI_le q) hn,
      poly_mul_coeff_gt (qdeg_imK_le p) (qdeg_re_le q) hn]

lemma qdeg_mul_le (p q : QP) : qdeg (p * q) ≤ qdeg p + qdeg q := by
  have hle : ∀ a : Polynomial QSqrt2,
      (∀ n, qdeg p + qdeg q < n → a.coeff n = 0) → a.natDegree ≤ qdeg p + qdeg q := by
    intro a ha
    by_contra hlt
    have hgt : qdeg p + qdeg q < a.natDegree := by omega
    by_cases ha0 : a = 0
    · simp [ha0] at hgt
    · exact Polynomial.leadingCoeff_ne_zero.mpr ha0 (ha a.natDegree hgt)
  refine max_le (max_le (hle _ ?_) (hle _ ?_)) (max_le (hle _ ?_) (hle _ ?_))
  · intro n hn; exact congrArg QuaternionAlgebra.re (qcoeff_mul_gt p q hn)
  · intro n hn; exact congrArg QuaternionAlgebra.imI (qcoeff_mul_gt p q hn)
  · intro n hn; exact congrArg QuaternionAlgebra.imJ (qcoeff_mul_gt p q hn)
  · intro n hn; exact congrArg QuaternionAlgebra.imK (qcoeff_mul_gt p q hn)

lemma qcoeff_qdeg_ne_zero {q : QP} (hq : q ≠ 0) : qcoeff q (qdeg q) ≠ 0 := by
  intro hcz
  have hzero_of : ∀ p : Polynomial QSqrt2, p.natDegree = qdeg q → p.coeff (qdeg q) = 0 → p = 0 := by
    intro p hp hpc
    by_contra hp0
    rw [← hp] at hpc
    exact Polynomial.leadingCoeff_ne_zero.mpr hp0 hpc
  have c0 : q.re.coeff (qdeg q) = 0 := congrArg QuaternionAlgebra.re hcz
  have c1 : q.imI.coeff (qdeg q) = 0 := congrArg QuaternionAlgebra.imI hcz
  have c2 : q.imJ.coeff (qdeg q) = 0 := congrArg QuaternionAlgebra.imJ hcz
  have c3 : q.imK.coeff (qdeg q) = 0 := congrArg QuaternionAlgebra.imK hcz
  by_cases hN : qdeg q = 0
  · apply hq
    exact QuaternionAlgebra.ext
      (hzero_of q.re (by have := qdeg_re_le q; omega) c0)
      (hzero_of q.imI (by have := qdeg_imI_le q; omega) c1)
      (hzero_of q.imJ (by have := qdeg_imJ_le q; omega) c2)
      (hzero_of q.imK (by have := qdeg_imK_le q; omega) c3)
  · have hpos : q.re.natDegree = qdeg q ∨ q.imI.natDegree = qdeg q ∨
        q.imJ.natDegree = qdeg q ∨ q.imK.natDegree = qdeg q := by
      dsimp [qdeg]; omega
    rcases hpos with hp | hp | hp | hp
    · exact absurd (hzero_of q.re hp c0) (fun h0 => by simp [h0] at hp; exact hN hp.symm)
    · exact absurd (hzero_of q.imI hp c1) (fun h0 => by simp [h0] at hp; exact hN hp.symm)
    · exact absurd (hzero_of q.imJ hp c2) (fun h0 => by simp [h0] at hp; exact hN hp.symm)
    · exact absurd (hzero_of q.imK hp c3) (fun h0 => by simp [h0] at hp; exact hN hp.symm)

lemma mulDP_ne_zero {x y : DPoly} (hx : x ≠ ⟨0, 0⟩) (hy : y ≠ ⟨0, 0⟩) :
    mulDP x y ≠ ⟨0, 0⟩ := by
  classical
  intro hmul
  have hf := congrArg DPoly.fst hmul
  have hs := congrArg DPoly.snd hmul
  have hfc : x.fst * y.fst + (Polynomial.X : Polynomial QSqrt2) • (x.snd * sigmaQP y.snd) = 0 := hf
  have hsc : x.fst * y.snd + x.snd * sigmaQP y.fst = 0 := hs
  let wx1 : ℕ := if x.fst = 0 then 0 else 2 * qdeg x.fst + 1
  let wx2 : ℕ := if x.snd = 0 then 0 else 2 * qdeg x.snd + 2
  let wy1 : ℕ := if y.fst = 0 then 0 else 2 * qdeg y.fst + 1
  let wy2 : ℕ := if y.snd = 0 then 0 else 2 * qdeg y.snd + 2
  have hx1_or_2 : x.fst ≠ 0 ∨ x.snd ≠ 0 := by
    by_contra h; push Not at h; exact hx (DPoly.ext h.1 h.2)
  have hy1_or_2 : y.fst ≠ 0 ∨ y.snd ≠ 0 := by
    by_contra h; push Not at h; exact hy (DPoly.ext h.1 h.2)
  by_cases hxf : wx2 < wx1 <;> by_cases hyf : wy2 < wy1
  · -- Both first-dominant (odd + odd -> fst at qdeg x.fst + qdeg y.fst)
    have hxf0 : x.fst ≠ 0 := by intro h0; dsimp [wx1] at hxf; rw [if_pos h0] at hxf; omega
    have hyf0 : y.fst ≠ 0 := by intro h0; dsimp [wy1] at hyf; rw [if_pos h0] at hyf; omega
    have hc := congrArg (fun q => qcoeff q (qdeg x.fst + qdeg y.fst)) hfc
    rw [qcoeff_add, qcoeff_mul_eq] at hc
    have hvan : qcoeff ((Polynomial.X : Polynomial QSqrt2) • (x.snd * sigmaQP y.snd))
        (qdeg x.fst + qdeg y.fst) = 0 := by
      by_cases hxs0 : x.snd = 0
      · rw [hxs0, zero_mul, smul_zero, qcoeff_zero]
      · by_cases hys0 : y.snd = 0
        · rw [hys0, map_zero, mul_zero, smul_zero, qcoeff_zero]
        · have hxdeg : qdeg x.snd + 1 ≤ qdeg x.fst := by
            dsimp [wx1, wx2] at hxf; rw [if_neg hxf0, if_neg hxs0] at hxf; omega
          have hydeg : qdeg y.snd + 1 ≤ qdeg y.fst := by
            dsimp [wy1, wy2] at hyf; rw [if_neg hyf0, if_neg hys0] at hyf; omega
          apply qcoeff_X_smul_gt
          have := qdeg_mul_le x.snd (sigmaQP y.snd)
          rw [qdeg_sigmaQP] at this
          omega
    rw [hvan, add_zero, qcoeff_zero] at hc
    exact quatSqrt2_mul_ne_zero (qcoeff_qdeg_ne_zero hxf0) (qcoeff_qdeg_ne_zero hyf0) hc
  · -- x first-dominant, y second-dominant (odd + even -> snd at qdeg x.fst + qdeg y.snd)
    have hxf0 : x.fst ≠ 0 := by intro h0; dsimp [wx1] at hxf; rw [if_pos h0] at hxf; omega
    have hys0 : y.snd ≠ 0 := by
      intro h0
      dsimp [wy1, wy2] at hyf
      rw [if_pos h0] at hyf
      rcases hy1_or_2 with h | h
      · rw [if_neg h] at hyf; omega
      · exact h h0
    have hydeg : qdeg y.fst < qdeg y.snd + 1 := by
      by_cases hyf0 : y.fst = 0
      · simp [hyf0, qdeg]
      · dsimp [wy1, wy2] at hyf; rw [if_neg hyf0, if_neg hys0] at hyf; omega
    have hc := congrArg (fun q => qcoeff q (qdeg x.fst + qdeg y.snd)) hsc
    rw [qcoeff_add, qcoeff_mul_eq] at hc
    have hvan : qcoeff (x.snd * sigmaQP y.fst) (qdeg x.fst + qdeg y.snd) = 0 := by
      by_cases hxs0 : x.snd = 0
      · rw [hxs0, zero_mul, qcoeff_zero]
      · have hxdeg : qdeg x.snd + 1 ≤ qdeg x.fst := by
          dsimp [wx1, wx2] at hxf; rw [if_neg hxf0, if_neg hxs0] at hxf; omega
        apply qcoeff_mul_gt
        rw [qdeg_sigmaQP]
        omega
    rw [hvan, add_zero, qcoeff_zero] at hc
    exact quatSqrt2_mul_ne_zero (qcoeff_qdeg_ne_zero hxf0) (qcoeff_qdeg_ne_zero hys0) hc
  · -- x second-dominant, y first-dominant (even + odd -> snd at qdeg x.snd + qdeg y.fst)
    have hxs0 : x.snd ≠ 0 := by
      intro h0
      dsimp [wx1, wx2] at hxf
      rw [if_pos h0] at hxf
      rcases hx1_or_2 with h | h
      · rw [if_neg h] at hxf; omega
      · exact h h0
    have hyf0 : y.fst ≠ 0 := by intro h0; dsimp [wy1] at hyf; rw [if_pos h0] at hyf; omega
    have hxdeg : qdeg x.fst < qdeg x.snd + 1 := by
      by_cases hxf0 : x.fst = 0
      · simp [hxf0, qdeg]
      · dsimp [wx1, wx2] at hxf; rw [if_neg hxf0, if_neg hxs0] at hxf; omega
    have hc := congrArg (fun q => qcoeff q (qdeg x.snd + qdeg y.fst)) hsc
    have hq := qcoeff_mul_eq x.snd (sigmaQP y.fst)
    rw [qdeg_sigmaQP] at hq
    rw [qcoeff_add, hq] at hc
    have hvan : qcoeff (x.fst * y.snd) (qdeg x.snd + qdeg y.fst) = 0 := by
      by_cases hys0 : y.snd = 0
      · rw [hys0, mul_zero, qcoeff_zero]
      · have hydeg : qdeg y.snd + 1 ≤ qdeg y.fst := by
          dsimp [wy1, wy2] at hyf; rw [if_neg hyf0, if_neg hys0] at hyf; omega
        apply qcoeff_mul_gt
        omega
    rw [hvan, zero_add, qcoeff_zero] at hc
    have hsig : qcoeff (sigmaQP y.fst) (qdeg (sigmaQP y.fst)) ≠ 0 :=
      qcoeff_qdeg_ne_zero (sigmaQP_ne_zero hyf0)
    rw [qdeg_sigmaQP] at hsig
    exact quatSqrt2_mul_ne_zero (qcoeff_qdeg_ne_zero hxs0) hsig hc
  · -- Both second-dominant (even + even -> fst at qdeg x.snd + qdeg y.snd + 1)
    have hxs0 : x.snd ≠ 0 := by
      intro h0
      dsimp [wx1, wx2] at hxf
      rw [if_pos h0] at hxf
      rcases hx1_or_2 with h | h
      · rw [if_neg h] at hxf; omega
      · exact h h0
    have hys0 : y.snd ≠ 0 := by
      intro h0
      dsimp [wy1, wy2] at hyf
      rw [if_pos h0] at hyf
      rcases hy1_or_2 with h | h
      · rw [if_neg h] at hyf; omega
      · exact h h0
    have hxdeg : qdeg x.fst < qdeg x.snd + 1 := by
      by_cases hxf0 : x.fst = 0
      · simp [hxf0, qdeg]
      · dsimp [wx1, wx2] at hxf; rw [if_neg hxf0, if_neg hxs0] at hxf; omega
    have hydeg : qdeg y.fst < qdeg y.snd + 1 := by
      by_cases hyf0 : y.fst = 0
      · simp [hyf0, qdeg]
      · dsimp [wy1, wy2] at hyf; rw [if_neg hyf0, if_neg hys0] at hyf; omega
    have hc := congrArg (fun q => qcoeff q (qdeg x.snd + qdeg y.snd + 1)) hfc
    have hq := qcoeff_mul_eq x.snd (sigmaQP y.snd)
    rw [qdeg_sigmaQP] at hq
    rw [qcoeff_add, qcoeff_X_smul, hq] at hc
    have hvan : qcoeff (x.fst * y.fst) (qdeg x.snd + qdeg y.snd + 1) = 0 := by
      apply qcoeff_mul_gt
      omega
    rw [hvan, zero_add, qcoeff_zero] at hc
    have hsig : qcoeff (sigmaQP y.snd) (qdeg (sigmaQP y.snd)) ≠ 0 :=
      qcoeff_qdeg_ne_zero (sigmaQP_ne_zero hys0)
    rw [qdeg_sigmaQP] at hsig
    exact quatSqrt2_mul_ne_zero (qcoeff_qdeg_ne_zero hxs0) hsig hc

noncomputable def sd (f : F2) : Polynomial QSqrt2 := f.denom * sigmaP f.denom

lemma sd_ne_zero (f : F2) : sd f ≠ 0 :=
  mul_ne_zero (RatFunc.denom_ne_zero f) (fun h => RatFunc.denom_ne_zero f (sigmaP.injective (by simpa using h)))

lemma sd_fixed (f : F2) : sigmaP (sd f) = sd f := by
  simp [sd, map_mul, mul_comm]

lemma sd_clear (f : F2) (d : Polynomial QSqrt2) (hd : sd f ∣ d) :
    ∃ p : Polynomial QSqrt2, algebraMap (Polynomial QSqrt2) F2 d * f = algebraMap (Polynomial QSqrt2) F2 p := by
  rcases hd with ⟨m, hdm⟩
  refine ⟨m * f.num * sigmaP f.denom, ?_⟩
  have hfn : algebraMap (Polynomial QSqrt2) F2 f.denom * f = algebraMap (Polynomial QSqrt2) F2 f.num := by
    conv_lhs => arg 2; rw [← RatFunc.num_div_denom f]
    rw [mul_div_cancel₀ _ (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero f))]
  rw [hdm, sd]
  simp only [map_mul]
  calc algebraMap _ F2 f.denom * algebraMap _ F2 (sigmaP f.denom) * algebraMap _ F2 m * f
      = algebraMap _ F2 (sigmaP f.denom) * algebraMap _ F2 m * (algebraMap _ F2 f.denom * f) := by ring
    _ = algebraMap _ F2 (sigmaP f.denom) * algebraMap _ F2 m * algebraMap _ F2 f.num := by rw [hfn]
    _ = algebraMap _ F2 m * algebraMap _ F2 f.num * algebraMap _ F2 (sigmaP f.denom) := by ring

lemma clear_quat (q : Q) :
    ∃ (d : Polynomial QSqrt2) (qp : QP),
      d ≠ 0 ∧ sigmaP d = d ∧
      mapQ (algebraMap (Polynomial QSqrt2) F2) qp = algebraMap (Polynomial QSqrt2) F2 d • q := by
  refine ⟨sd q.re * sd q.imI * sd q.imJ * sd q.imK, ?_⟩
  have hd_ne : sd q.re * sd q.imI * sd q.imJ * sd q.imK ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (sd_ne_zero _) (sd_ne_zero _)) (sd_ne_zero _)) (sd_ne_zero _)
  have hd_fix : sigmaP (sd q.re * sd q.imI * sd q.imJ * sd q.imK) =
      sd q.re * sd q.imI * sd q.imJ * sd q.imK := by
    simp [map_mul, sd_fixed]
  rcases sd_clear q.re _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) with ⟨p1, hp1⟩
  rcases sd_clear q.imI _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) with ⟨p2, hp2⟩
  rcases sd_clear q.imJ _ (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) with ⟨p3, hp3⟩
  rcases sd_clear q.imK _ (dvd_mul_left _ _) with ⟨p4, hp4⟩
  refine ⟨⟨p1, p2, p3, p4⟩, hd_ne, hd_fix, ?_⟩
  ext
  · exact hp1.symm
  · exact hp2.symm
  · exact hp3.symm
  · exact hp4.symm

lemma clear_DAlg (x : DAlg) :
    ∃ (d : Polynomial QSqrt2) (xp : DPoly),
      d ≠ 0 ∧ sigmaP d = d ∧
      toDAlg xp = ⟨algebraMap (Polynomial QSqrt2) F2 d • x.fst,
        algebraMap (Polynomial QSqrt2) F2 d • x.snd⟩ := by
  rcases clear_quat x.fst with ⟨d1, qp1, hd1_ne, hd1_fix, hq1⟩
  rcases clear_quat x.snd with ⟨d2, qp2, hd2_ne, hd2_fix, hq2⟩
  refine ⟨d1 * d2, ⟨d2 • qp1, d1 • qp2⟩,
    mul_ne_zero hd1_ne hd2_ne, by simp [map_mul, hd1_fix, hd2_fix], ?_⟩
  apply ext
  · simp only [toDAlg, mapQ_smul, hq1, map_mul]
    rw [mul_comm (algebraMap _ F2 d1) (algebraMap _ F2 d2), mul_smul]
  · simp only [toDAlg, mapQ_smul, hq2, map_mul]
    rw [mul_smul]

lemma mul_eq_zero_iff (x y : DAlg) (h : x * y = 0) : x = 0 ∨ y = 0 := by
  by_contra hne
  push Not at hne
  rcases clear_DAlg x with ⟨dx, xp, hdx, hdx_fix, hxp⟩
  rcases clear_DAlg y with ⟨dy, yp, hdy, hdy_fix, hyp⟩
  have hxp0 : xp ≠ ⟨0, 0⟩ := by
    intro h0
    rw [h0] at hxp
    have h0' : toDAlg ⟨0, 0⟩ = 0 := (toDAlg_eq_zero_iff ⟨0, 0⟩).mpr rfl
    rw [h0'] at hxp
    have hda : algebraMap (Polynomial QSqrt2) F2 dx ≠ 0 := RatFunc.algebraMap_ne_zero hdx
    have hf0 : algebraMap (Polynomial QSqrt2) F2 dx • x.fst = 0 :=
      (congrArg DAlg.fst hxp).symm
    have hs0 : algebraMap (Polynomial QSqrt2) F2 dx • x.snd = 0 :=
      (congrArg DAlg.snd hxp).symm
    apply hne.1
    apply ext
    · exact smul_right_injective Q hda (hf0.trans (smul_zero _).symm)
    · exact smul_right_injective Q hda (hs0.trans (smul_zero _).symm)
  have hyp0 : yp ≠ ⟨0, 0⟩ := by
    intro h0
    rw [h0] at hyp
    have h0' : toDAlg ⟨0, 0⟩ = 0 := (toDAlg_eq_zero_iff ⟨0, 0⟩).mpr rfl
    rw [h0'] at hyp
    have hda : algebraMap (Polynomial QSqrt2) F2 dy ≠ 0 := RatFunc.algebraMap_ne_zero hdy
    have hf0 : algebraMap (Polynomial QSqrt2) F2 dy • y.fst = 0 :=
      (congrArg DAlg.fst hyp).symm
    have hs0 : algebraMap (Polynomial QSqrt2) F2 dy • y.snd = 0 :=
      (congrArg DAlg.snd hyp).symm
    apply hne.2
    apply ext
    · exact smul_right_injective Q hda (hf0.trans (smul_zero _).symm)
    · exact smul_right_injective Q hda (hs0.trans (smul_zero _).symm)
  have q_smul_mul : ∀ (r : F2) (a b : Q), (r • a) * b = r • (a * b) := by
    intro r a b; ext <;> simp <;> ring
  have q_mul_smul : ∀ (r : F2) (a b : Q), a * (r • b) = r • (a * b) := by
    intro r a b; ext <;> simp <;> ring
  have q_smul_comm : ∀ (r s : F2) (a : Q), r • (s • a) = s • (r • a) := by
    intro r s a; ext <;> simp <;> ring
  have q_smul_add : ∀ (r : F2) (a b : Q), r • a + r • b = r • (a + b) :=
    fun r a b => (smul_add r a b).symm
  have hprod0 : toDAlg (mulDP xp yp) = 0 := by
    rw [toDAlg_mul, hxp, hyp]
    have hdy_sig : sigmaF (algebraMap (Polynomial QSqrt2) F2 dy) = algebraMap _ F2 dy := by
      rw [sigmaF_algebraMap, hdy_fix]
    let dxf := algebraMap (Polynomial QSqrt2) F2 dx
    let dyf := algebraMap (Polynomial QSqrt2) F2 dy
    apply ext
    · have hf := congrArg DAlg.fst h
      simp only [fst_mul, fst_zero] at hf
      simp only [fst_mul, sigmaQuat_smul, hdy_sig]
      change (dxf • x.fst) * (dyf • y.fst) +
          (RatFunc.X : F2) • ((dxf • x.snd) * (dyf • sigmaQuat y.snd)) = 0
      rw [q_smul_mul, q_mul_smul, q_smul_mul, q_mul_smul,
        q_smul_comm (RatFunc.X : F2) dxf, q_smul_comm (RatFunc.X : F2) dyf,
        q_smul_add, q_smul_add, hf, smul_zero, smul_zero]
    · have hs := congrArg DAlg.snd h
      simp only [snd_mul, snd_zero] at hs
      simp only [snd_mul, sigmaQuat_smul, hdy_sig]
      change (dxf • x.fst) * (dyf • y.snd) + (dxf • x.snd) * (dyf • sigmaQuat y.fst) = 0
      rw [q_smul_mul, q_mul_smul, q_smul_mul, q_mul_smul, q_smul_add, q_smul_add,
        hs, smul_zero, smul_zero]
  exact mulDP_ne_zero hxp0 hyp0 ((toDAlg_eq_zero_iff _).mp hprod0)

instance : NoZeroDivisors DAlg where
  eq_zero_or_eq_zero_of_mul_eq_zero := mul_eq_zero_iff _ _

noncomputable local instance instAlgZF2 : Algebra Z F2 := RingHom.toAlgebra inclF

noncomputable def f2ToPair : (Z × Z) →ₗ[Z] F2 where
  toFun p := inclF p.1 + RatFunc.C ⟨0, 1⟩ * inclF p.2
  map_add' p q := by simp [map_add]; ring
  map_smul' z p := by
    simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_mul]
    change inclF z * inclF p.1 + RatFunc.C ⟨0, 1⟩ * (inclF z * inclF p.2) =
      inclF z * (inclF p.1 + RatFunc.C ⟨0, 1⟩ * inclF p.2)
    ring

noncomputable def f2EquivPair : (Z × Z) ≃ₗ[Z] F2 :=
  LinearEquiv.ofBijective f2ToPair
    ⟨fun p q hpq => by
      have h0 : f2ToPair (p - q) = 0 := by rw [map_sub, hpq, sub_self]
      obtain ⟨h1, h2⟩ := f2_decomp_unique h0
      exact sub_eq_zero.mp (Prod.ext h1 h2),
     fun x => by
      rcases f2_decomp x with ⟨z1, z2, rfl⟩
      exact ⟨(z1, z2), rfl⟩⟩

lemma finrank_F2 : Module.finrank Z F2 = 2 := by
  rw [← f2EquivPair.finrank_eq, Module.finrank_prod]
  norm_num

noncomputable def quatLinearEquiv : Q ≃ₗ[Z] (F2 × F2 × F2 × F2) where
  toFun q := (q.re, q.imI, q.imJ, q.imK)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv q := by ext <;> rfl
  right_inv t := by rfl
  map_add' x y := rfl
  map_smul' z x := rfl

noncomputable def dalgLinearEquiv : DAlg ≃ₗ[Z] (Q × Q) where
  toFun x := (x.fst, x.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv x := by apply ext <;> rfl
  right_inv p := by rfl
  map_add' x y := rfl
  map_smul' z x := rfl

lemma finite_F2 : Module.Finite Z F2 :=
  Module.Finite.equiv f2EquivPair

lemma finite_Q : Module.Finite Z Q := by
  have := finite_F2
  exact Module.Finite.equiv quatLinearEquiv.symm

lemma finite_DAlg : Module.Finite Z DAlg := by
  have := finite_Q
  exact Module.Finite.equiv dalgLinearEquiv.symm

lemma finrank_Q : Module.finrank Z Q = 8 := by
  have := finite_F2
  rw [quatLinearEquiv.finrank_eq, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_prod, finrank_F2]

lemma finrank_DAlg : Module.finrank Z DAlg = 16 := by
  have := finite_Q
  rw [dalgLinearEquiv.finrank_eq, Module.finrank_prod, finrank_Q]

lemma exists_right_inv {x : DAlg} (hx : x ≠ 0) : ∃ y : DAlg, x * y = 1 := by
  have := finite_DAlg
  let L : DAlg →ₗ[Z] DAlg :=
    { toFun := fun y => x * y
      map_add' := fun a b => mul_add x a b
      map_smul' := fun z a => by
        simp only [RingHom.id_apply, Algebra.smul_def, ← mul_assoc]
        rw [← Algebra.commutes z x] }
  have hinj : Function.Injective L := by
    intro a b hab
    have h0 : x * (a - b) = 0 := by rw [mul_sub, sub_eq_zero]; exact hab
    rcases eq_zero_or_eq_zero_of_mul_eq_zero h0 with h | h
    · exact absurd h hx
    · exact sub_eq_zero.mp h
  have hsurj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hinj
  exact hsurj 1

open scoped Classical in
noncomputable instance : Inv DAlg :=
  ⟨fun x => if hx : x = 0 then 0 else Classical.choose (exists_right_inv hx)⟩

open scoped Classical in
noncomputable instance : DivisionRing DAlg where
  inv_zero := by
    change (if hx : (0 : DAlg) = 0 then 0 else Classical.choose (exists_right_inv hx)) = 0
    exact dif_pos rfl
  mul_inv_cancel x hx := by
    change x * (if hx' : x = 0 then 0 else Classical.choose (exists_right_inv hx')) = 1
    rw [dif_neg hx]
    exact Classical.choose_spec (exists_right_inv hx)
  nnqsmul := _
  nnqsmul_def _ _ := rfl
  qsmul := _
  qsmul_def _ _ := rfl

/-! ## Step 5: Center, non-commutativity, K, u, L, K ∩ L = Z, and non-injectivity -/

noncomputable def qi : Q := ⟨0, 1, 0, 0⟩
noncomputable def qj : Q := ⟨0, 0, 1, 0⟩
noncomputable def qi2 : Q := ⟨RatFunc.C ⟨0, 1⟩, 0, 0, 0⟩

lemma Q_ext {a b : Q} (h1 : a.re = b.re) (h2 : a.imI = b.imI)
    (h3 : a.imJ = b.imJ) (h4 : a.imK = b.imK) : a = b :=
  QuaternionAlgebra.ext h1 h2 h3 h4

@[simp] lemma qi_re : qi.re = 0 := rfl
@[simp] lemma qi_imI : qi.imI = 1 := rfl
@[simp] lemma qi_imJ : qi.imJ = 0 := rfl
@[simp] lemma qi_imK : qi.imK = 0 := rfl
@[simp] lemma qj_re : qj.re = 0 := rfl
@[simp] lemma qj_imI : qj.imI = 0 := rfl
@[simp] lemma qj_imJ : qj.imJ = 1 := rfl
@[simp] lemma qj_imK : qj.imK = 0 := rfl

noncomputable def i1 : DAlg := ⟨qi, 0⟩
noncomputable def j1 : DAlg := ⟨qj, 0⟩
noncomputable def i2 : DAlg := ⟨qi2, 0⟩
noncomputable def j2 : DAlg := ⟨0, 1⟩

lemma two_ne_zero_F2 : (2 : F2) ≠ 0 := by
  intro h
  have h2q : (2 : QSqrt2) = ⟨2, 0⟩ := by
    rw [← one_add_one_eq_two]
    exact QSqrt2.ext (by simp; norm_num) (by simp)
  have h2c : RatFunc.C (2 : QSqrt2) = RatFunc.C 0 := by rw [map_ofNat, map_zero]; exact h
  have h20 : (2 : QSqrt2) = 0 := RatFunc.C_injective h2c
  rw [h2q] at h20
  have hre := congrArg QSqrt2.re h20
  norm_num at hre

lemma noncomm_DAlg : i1 * j1 ≠ j1 * i1 := by
  intro h
  have hk := congrArg (fun x : DAlg => x.fst.imK) h
  simp only [i1, j1, fst_mul, map_zero, mul_zero, smul_zero, add_zero] at hk
  rw [Quaternion.imK_mul qi qj, Quaternion.imK_mul qj qi] at hk
  simp only [qi_re, qi_imI, qi_imJ, qi_imK, qj_re, qj_imI, qj_imJ, qj_imK,
    mul_zero, mul_one, add_zero, zero_add, sub_zero, zero_sub] at hk
  have h2 : (2 : F2) = 0 := by linear_combination hk
  exact two_ne_zero_F2 h2

lemma commute_i1_iff (x : DAlg) :
    x * i1 = i1 * x ↔ x.fst.imJ = 0 ∧ x.fst.imK = 0 ∧ x.snd.imJ = 0 ∧ x.snd.imK = 0 := by
  have hsig : sigmaQuat qi = qi := by
    rw [sigmaQuat_apply]
    exact Q_ext (map_zero _) (map_one _) (map_zero _) (map_zero _)
  have h1 : x * i1 = i1 * x ↔ x.fst * qi = qi * x.fst ∧ x.snd * qi = qi * x.snd := by
    constructor
    · intro h
      have hf := congrArg DAlg.fst h
      have hs := congrArg DAlg.snd h
      simp only [i1, fst_mul, snd_mul, map_zero, mul_zero, smul_zero, add_zero, zero_mul, zero_add] at hf hs
      rw [hsig] at hs
      exact ⟨hf, hs⟩
    · intro ⟨hf, hs⟩
      apply ext
      · simpa [i1, fst_mul] using hf
      · simpa [i1, snd_mul, hsig] using hs
  rw [h1]
  have hq : ∀ q : Q, q * qi = qi * q ↔ q.imJ = 0 ∧ q.imK = 0 := by
    intro q
    constructor
    · intro h
      have hj := congrArg QuaternionAlgebra.imJ h
      have hk := congrArg QuaternionAlgebra.imK h
      rw [Quaternion.imJ_mul q qi, Quaternion.imJ_mul qi q] at hj
      rw [Quaternion.imK_mul q qi, Quaternion.imK_mul qi q] at hk
      simp only [qi_re, qi_imI, qi_imJ, qi_imK, mul_zero, sub_zero, add_zero, zero_add,
        mul_one, one_mul, zero_mul, zero_sub] at hj hk
      have hk2 : (2 : F2) * q.imJ = 0 := by linear_combination -hk
      have hj2 : (2 : F2) * q.imK = 0 := by linear_combination hj
      exact ⟨mul_eq_zero.mp hk2 |>.resolve_left two_ne_zero_F2,
        mul_eq_zero.mp hj2 |>.resolve_left two_ne_zero_F2⟩
    · intro ⟨hj, hk⟩
      exact Q_ext
        (by rw [Quaternion.re_mul q qi, Quaternion.re_mul qi q]; simp [hj, hk])
        (by rw [Quaternion.imI_mul q qi, Quaternion.imI_mul qi q]; simp [hj, hk])
        (by rw [Quaternion.imJ_mul q qi, Quaternion.imJ_mul qi q]; simp [hj, hk])
        (by rw [Quaternion.imK_mul q qi, Quaternion.imK_mul qi q]; simp [hj, hk])
  rw [hq x.fst, hq x.snd]
  tauto

lemma commute_i2_iff (x : DAlg) : x * i2 = i2 * x ↔ x.snd = 0 := by
  have hc : (RatFunc.C (⟨0, 1⟩ : QSqrt2)) ≠ 0 := by
    intro h
    have h0 := RatFunc.C_injective (by simpa using h : RatFunc.C (⟨0, 1⟩ : QSqrt2) = RatFunc.C 0)
    exact one_ne_zero (congrArg QSqrt2.im h0)
  have hq2 : qi2 = algebraMap F2 Q (RatFunc.C ⟨0, 1⟩) :=
    Q_ext rfl (by simp [qi2]) (by simp [qi2]) (by simp [qi2])
  have hsig : sigmaQuat qi2 = -(algebraMap F2 Q (RatFunc.C ⟨0, 1⟩)) := by
    rw [sigmaQuat_apply]
    exact Q_ext (by simp [qi2]) (by simp [qi2]) (by simp [qi2]) (by simp [qi2])
  constructor
  · intro h
    have hs := congrArg DAlg.snd h
    simp only [i2, snd_mul, mul_zero, add_zero, zero_mul, zero_add] at hs
    rw [hsig, hq2] at hs
    have hmn : ∀ a b : Q, a * (-b) = -(a * b) := fun a b => mul_neg a b
    have hcomm : ∀ (f : F2) (q : Q), q * algebraMap F2 Q f = algebraMap F2 Q f * q :=
      fun f q => (Algebra.commutes f q).symm
    rw [hmn, hcomm, ← Algebra.smul_def] at hs
    have hs' : (RatFunc.C (⟨0, 1⟩ : QSqrt2)) • x.snd + (RatFunc.C (⟨0, 1⟩ : QSqrt2)) • x.snd = 0 :=
      eq_neg_iff_add_eq_zero.mp hs.symm
    rw [← two_smul F2, ← mul_smul] at hs'
    exact smul_right_injective Q (mul_ne_zero two_ne_zero_F2 hc) (hs'.trans (smul_zero _).symm)
  · intro h
    apply ext
    · simp only [i2, fst_mul, h, map_zero, mul_zero, smul_zero, add_zero]
      rw [hq2]
      exact (Algebra.commutes _ _).symm
    · simp [i2, snd_mul, h]

lemma center_DAlg : ∀ x : DAlg, x ∈ Subring.center DAlg → x ∈ (⊥ : Subalgebra Z DAlg) := by
  intro x hx
  have hi1 : x * i1 = i1 * x := (Subring.mem_center_iff.mp hx i1).symm
  have hj1 : x * j1 = j1 * x := (Subring.mem_center_iff.mp hx j1).symm
  have hi2 : x * i2 = i2 * x := (Subring.mem_center_iff.mp hx i2).symm
  have hj2 : x * j2 = j2 * x := (Subring.mem_center_iff.mp hx j2).symm
  have hsnd : x.snd = 0 := (commute_i2_iff x).mp hi2
  obtain ⟨hJ, hK, _, _⟩ := (commute_i1_iff x).mp hi1
  have hI : x.fst.imI = 0 := by
    have hjf := congrArg DAlg.fst hj1
    simp only [j1, fst_mul, hsnd, map_zero, mul_zero, smul_zero, add_zero] at hjf
    have hk := congrArg QuaternionAlgebra.imK hjf
    rw [Quaternion.imK_mul x.fst qj, Quaternion.imK_mul qj x.fst] at hk
    simp only [qj_re, qj_imI, qj_imJ, qj_imK, mul_zero, zero_mul, add_zero, sub_zero,
      mul_one, one_mul, zero_sub] at hk
    rw [zero_add] at hk
    have h2 : (2 : F2) * x.fst.imI = 0 := by
      rw [two_mul]
      exact eq_neg_iff_add_eq_zero.mp hk
    exact mul_eq_zero.mp h2 |>.resolve_left two_ne_zero_F2
  have hfix : sigmaF x.fst.re = x.fst.re := by
    have hj2s := congrArg DAlg.snd hj2
    simp only [j2, snd_mul, hsnd, mul_one, zero_mul, add_zero, one_mul, zero_add] at hj2s
    have hr := congrArg QuaternionAlgebra.re hj2s
    rw [sigmaQuat_apply] at hr
    exact hr.symm
  rcases f2_fixed_by_sigma hfix with ⟨z, hz⟩
  rw [Algebra.mem_bot]
  refine ⟨z, ?_⟩
  apply ext
  · exact Q_ext (show (algebraMap F2 Q (inclF z)).re = x.fst.re by simpa using hz)
      (show (algebraMap F2 Q (inclF z)).imI = x.fst.imI by simpa using hI.symm)
      (show (algebraMap F2 Q (inclF z)).imJ = x.fst.imJ by simpa using hJ.symm)
      (show (algebraMap F2 Q (inclF z)).imK = x.fst.imK by simpa using hK.symm)
  · exact hsnd.symm

noncomputable def K : Subalgebra Z DAlg where
  carrier := {x : DAlg | x.snd = 0 ∧ x.fst.imJ = 0 ∧ x.fst.imK = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, fst_mul, snd_mul, ha.1, hb.1, map_zero, mul_zero,
      smul_zero, add_zero, zero_mul, true_and]
    rw [Quaternion.imJ_mul a.fst b.fst, Quaternion.imK_mul a.fst b.fst]
    simp [ha.2.1, ha.2.2, hb.2.1, hb.2.2]
  one_mem' := by simp
  add_mem' {a b} ha hb := by simp [ha.1, hb.1, ha.2.1, hb.2.1, ha.2.2, hb.2.2]
  zero_mem' := by simp
  algebraMap_mem' z := by simp [Algebra.algebraMap_eq_smul_one]

lemma isField_K : IsField K where
  exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩
  mul_comm a b := by
    apply Subtype.ext
    apply ext
    · refine Q_ext ?_ ?_ ?_ ?_
      · simp only [Subalgebra.coe_mul, fst_mul, a.2.1, b.2.1, map_zero, mul_zero, smul_zero, add_zero]
        rw [Quaternion.re_mul a.1.fst b.1.fst, Quaternion.re_mul b.1.fst a.1.fst]
        simp [a.2.2.1, a.2.2.2, b.2.2.1, b.2.2.2]; ring
      · simp only [Subalgebra.coe_mul, fst_mul, a.2.1, b.2.1, map_zero, mul_zero, smul_zero, add_zero]
        rw [Quaternion.imI_mul a.1.fst b.1.fst, Quaternion.imI_mul b.1.fst a.1.fst]
        simp [a.2.2.1, a.2.2.2, b.2.2.1, b.2.2.2]; ring
      · simp only [Subalgebra.coe_mul, fst_mul, a.2.1, b.2.1, map_zero, mul_zero, smul_zero, add_zero]
        rw [Quaternion.imJ_mul a.1.fst b.1.fst, Quaternion.imJ_mul b.1.fst a.1.fst]
        simp [a.2.2.1, a.2.2.2, b.2.2.1, b.2.2.2]
      · simp only [Subalgebra.coe_mul, fst_mul, a.2.1, b.2.1, map_zero, mul_zero, smul_zero, add_zero]
        rw [Quaternion.imK_mul a.1.fst b.1.fst, Quaternion.imK_mul b.1.fst a.1.fst]
        simp [a.2.2.1, a.2.2.2, b.2.2.1, b.2.2.2]
    · simp [a.2.1, b.2.1]
  mul_inv_cancel := fun {a} ha => by
    have ha0 : (a : DAlg) ≠ 0 := fun h => ha (Subtype.ext h)
    let n : F2 := (a : DAlg).fst.re ^ 2 + (a : DAlg).fst.imI ^ 2
    have hn : n ≠ 0 := by
      intro hnz
      have h4 : (a : DAlg).fst.re ^ 2 + (a : DAlg).fst.imI ^ 2 + 0 ^ 2 + 0 ^ 2 = 0 := by
        simpa [n] using hnz
      obtain ⟨hre, him, _, _⟩ := f2_sum_four_squares_eq_zero h4
      apply ha0
      apply ext
      · exact Q_ext (by simpa using hre) (by simpa using him) (by simpa using a.2.2.1)
          (by simpa using a.2.2.2)
      · exact a.2.1
    let bq : Q := ⟨(a : DAlg).fst.re / n, -(a : DAlg).fst.imI / n, 0, 0⟩
    let b : DAlg := ⟨bq, 0⟩
    have hbK : b ∈ K := by simp [K, b, bq]
    refine ⟨⟨b, hbK⟩, Subtype.ext ?_⟩
    apply ext
    · refine Q_ext ?_ ?_ ?_ ?_
      · simp only [Subalgebra.coe_mul, Subalgebra.coe_one, fst_mul, a.2.1, b,
          map_zero, mul_zero, smul_zero, add_zero, fst_one]
        rw [Quaternion.re_mul a.1.fst bq]
        simp only [bq, a.2.2.1, a.2.2.2, mul_zero, sub_zero, re_one]
        dsimp [n] at hn ⊢
        field_simp [hn]
        ring
      · simp only [Subalgebra.coe_mul, Subalgebra.coe_one, fst_mul, a.2.1, b,
          map_zero, mul_zero, smul_zero, add_zero, fst_one]
        rw [Quaternion.imI_mul a.1.fst bq]
        simp only [bq, a.2.2.1, a.2.2.2, mul_zero, add_zero, sub_zero, imI_one]
        dsimp [n] at hn ⊢
        field_simp [hn]
        ring
      · simp only [Subalgebra.coe_mul, Subalgebra.coe_one, fst_mul, a.2.1, b,
          map_zero, mul_zero, smul_zero, add_zero, fst_one]
        rw [Quaternion.imJ_mul a.1.fst bq]
        simp [bq, a.2.2.1, a.2.2.2]
      · simp only [Subalgebra.coe_mul, Subalgebra.coe_one, fst_mul, a.2.1, b,
          map_zero, mul_zero, smul_zero, add_zero, fst_one]
        rw [Quaternion.imK_mul a.1.fst bq]
        simp [bq, a.2.2.1, a.2.2.2]
    · simp [b, a.2.1]

lemma max_K : ∀ M : Subalgebra Z DAlg, IsField M → K ≤ M → M = K := by
  intro M hM hKM
  apply le_antisymm _ hKM
  intro m hm
  have hi1K : i1 ∈ K := by simp [K, i1]
  have hi2K : i2 ∈ K := by simp [K, i2, qi2]
  have h1 : m * i1 = i1 * m := by
    simpa using congrArg Subtype.val (hM.mul_comm ⟨m, hm⟩ ⟨i1, hKM hi1K⟩)
  have h2 : m * i2 = i2 * m := by
    simpa using congrArg Subtype.val (hM.mul_comm ⟨m, hm⟩ ⟨i2, hKM hi2K⟩)
  obtain ⟨hJ, hK, _, _⟩ := (commute_i1_iff m).mp h1
  have hsnd := (commute_i2_iff m).mp h2
  exact ⟨hsnd, hJ, hK⟩

noncomputable def qu : Q := ⟨1, 0, 1, 0⟩
@[simp] lemma qu_re : qu.re = 1 := rfl
@[simp] lemma qu_imI : qu.imI = 0 := rfl
@[simp] lemma qu_imJ : qu.imJ = 1 := rfl
@[simp] lemma qu_imK : qu.imK = 0 := rfl

noncomputable def u : DAlg := ⟨qu, 1⟩

lemma u_ne_zero : u ≠ 0 := by
  intro h
  have := congrArg DAlg.snd h
  simp [u] at this

noncomputable def conjU : DAlg ≃ₐ[Z] DAlg where
  toFun x := u * x * u⁻¹
  invFun x := u⁻¹ * x * u
  left_inv x := by
    simp only [mul_assoc, inv_mul_cancel₀ u_ne_zero, mul_one]
    rw [← mul_assoc, inv_mul_cancel₀ u_ne_zero, one_mul]
  right_inv x := by
    simp only [mul_assoc, mul_inv_cancel₀ u_ne_zero, mul_one]
    rw [← mul_assoc, mul_inv_cancel₀ u_ne_zero, one_mul]
  map_mul' x y := by
    calc u * (x * y) * u⁻¹ = u * (x * (1 * (y * u⁻¹))) := by simp only [one_mul, mul_assoc]
      _ = u * (x * ((u⁻¹ * u) * (y * u⁻¹))) := by rw [inv_mul_cancel₀ u_ne_zero]
      _ = (u * x * u⁻¹) * (u * y * u⁻¹) := by simp only [mul_assoc]
  map_add' x y := by simp [mul_add, add_mul]
  commutes' z := by
    rw [← Algebra.commutes z u, mul_assoc, mul_inv_cancel₀ u_ne_zero, mul_one]

noncomputable def L : Subalgebra Z DAlg := K.map conjU.toAlgHom

lemma isField_L : IsField L :=
  { exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩
    mul_comm := fun a b => by
      rcases a.2 with ⟨a0, ha0, ha_eq⟩
      rcases b.2 with ⟨b0, hb0, hb_eq⟩
      apply Subtype.ext
      change (a : DAlg) * (b : DAlg) = (b : DAlg) * (a : DAlg)
      rw [← ha_eq, ← hb_eq]
      change conjU a0 * conjU b0 = conjU b0 * conjU a0
      rw [← map_mul, ← map_mul]
      congr 1
      simpa using congrArg Subtype.val (isField_K.mul_comm ⟨a0, ha0⟩ ⟨b0, hb0⟩)
    mul_inv_cancel := fun {a} ha => by
      rcases a.2 with ⟨a0, ha0, h_eq⟩
      have ha0_ne : (⟨a0, ha0⟩ : K) ≠ 0 := by
        intro h0
        apply ha
        apply Subtype.ext
        have h0' : a0 = 0 := congrArg Subtype.val h0
        change (a : DAlg) = 0
        rw [← h_eq]
        change conjU a0 = 0
        rw [h0', map_zero]
      obtain ⟨b0, hb0⟩ := isField_K.mul_inv_cancel ha0_ne
      refine ⟨⟨conjU b0.1, b0.1, b0.2, rfl⟩, Subtype.ext ?_⟩
      change (a : DAlg) * conjU b0.1 = 1
      rw [← h_eq]
      change conjU a0 * conjU b0.1 = 1
      rw [← map_mul]
      have hmul : a0 * b0.1 = 1 := by simpa using congrArg Subtype.val hb0
      rw [hmul, map_one] }

lemma max_L : ∀ M : Subalgebra Z DAlg, IsField M → L ≤ M → M = L := by
  intro M hM hLM
  let M' : Subalgebra Z DAlg := M.map conjU.symm.toAlgHom
  have hKM' : K ≤ M' := by
    intro k hk
    refine ⟨conjU k, hLM ⟨k, hk, rfl⟩, ?_⟩
    exact conjU.symm_apply_apply k
  have hM' : IsField M' :=
    { exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩
      mul_comm := fun a b => by
        rcases a.2 with ⟨a0, ha0, ha_eq⟩
        rcases b.2 with ⟨b0, hb0, hb_eq⟩
        apply Subtype.ext
        change (a : DAlg) * (b : DAlg) = (b : DAlg) * (a : DAlg)
        rw [← ha_eq, ← hb_eq]
        change conjU.symm a0 * conjU.symm b0 = conjU.symm b0 * conjU.symm a0
        rw [← map_mul, ← map_mul]
        congr 1
        simpa using congrArg Subtype.val (hM.mul_comm ⟨a0, ha0⟩ ⟨b0, hb0⟩)
      mul_inv_cancel := fun {a} ha => by
        rcases a.2 with ⟨a0, ha0, h_eq⟩
        have ha0_ne : (⟨a0, ha0⟩ : M) ≠ 0 := by
          intro h0
          apply ha
          apply Subtype.ext
          have h0' : a0 = 0 := congrArg Subtype.val h0
          change (a : DAlg) = 0
          rw [← h_eq]
          change conjU.symm a0 = 0
          rw [h0', map_zero]
        obtain ⟨b0, hb0⟩ := hM.mul_inv_cancel ha0_ne
        refine ⟨⟨conjU.symm b0.1, b0.1, b0.2, rfl⟩, Subtype.ext ?_⟩
        change (a : DAlg) * conjU.symm b0.1 = 1
        rw [← h_eq]
        change conjU.symm a0 * conjU.symm b0.1 = 1
        rw [← map_mul]
        have hmul : a0 * b0.1 = 1 := by simpa using congrArg Subtype.val hb0
        rw [hmul, map_one] }
  have heq : M' = K := max_K M' hM' hKM'
  apply le_antisymm _ hLM
  intro m hm
  have hm' : conjU.symm m ∈ M' := ⟨m, hm, rfl⟩
  rw [heq] at hm'
  exact ⟨conjU.symm m, hm', conjU.apply_symm_apply m⟩

lemma inter_K_L : K ⊓ L = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨hxK, y, hyK, hyx⟩ := hx
  have hxy : x * u = u * y := by
    have : conjU y = x := hyx
    change u * y * u⁻¹ = x at this
    rw [← this, mul_assoc, inv_mul_cancel₀ u_ne_zero, mul_one]
  have h1 := congrArg (fun d : DAlg => d.fst.imI) hxy
  have h2 := congrArg (fun d : DAlg => d.fst.imK) hxy
  have h3 := congrArg (fun d : DAlg => d.fst.re) hxy
  have h4 := congrArg (fun d : DAlg => d.snd.re) hxy
  simp only [fst_mul, snd_mul, u, hxK.1, hyK.1, zero_mul, map_zero, mul_zero, smul_zero,
    add_zero, zero_add] at h1 h2 h3 h4
  rw [Quaternion.imI_mul x.fst qu, Quaternion.imI_mul qu y.fst] at h1
  rw [Quaternion.imK_mul x.fst qu, Quaternion.imK_mul qu y.fst] at h2
  rw [Quaternion.re_mul x.fst qu, Quaternion.re_mul qu y.fst] at h3
  rw [mul_one, one_mul, sigmaQuat_apply] at h4
  simp only [qu_re, qu_imI, qu_imJ, qu_imK, hxK.2.1, hxK.2.2, hyK.2.1, hyK.2.2,
    mul_zero, mul_one, one_mul, sub_zero, zero_sub, zero_add, add_zero] at h1 h2 h3 h4
  have hxI : x.fst.imI = 0 := by
    have : (2 : F2) * x.fst.imI = 0 := by linear_combination h1 + h2
    exact mul_eq_zero.mp this |>.resolve_left two_ne_zero_F2
  have hfix : sigmaF x.fst.re = x.fst.re := by
    rw [zero_mul, sub_zero] at h3
    rw [← h3] at h4
    exact h4.symm
  rcases f2_fixed_by_sigma hfix with ⟨z, hz⟩
  rw [Algebra.mem_bot]
  refine ⟨z, ?_⟩
  apply ext
  · exact Q_ext (show (algebraMap F2 Q (inclF z)).re = x.fst.re by simpa using hz)
      (show (algebraMap F2 Q (inclF z)).imI = x.fst.imI by simpa using hxI.symm)
      (show (algebraMap F2 Q (inclF z)).imJ = x.fst.imJ by simpa using hxK.2.1.symm)
      (show (algebraMap F2 Q (inclF z)).imK = x.fst.imK by simpa using hxK.2.2.symm)
  · exact hxK.1.symm

noncomputable def kEquiv : K ≃ₗ[Z] (F2 × F2) where
  toFun k := (k.1.fst.re, k.1.fst.imI)
  invFun p := ⟨⟨⟨p.1, p.2, 0, 0⟩, 0⟩, by simp [K]⟩
  left_inv k := by
    apply Subtype.ext
    apply ext
    · exact Q_ext rfl rfl k.2.2.1.symm k.2.2.2.symm
    · exact k.2.1.symm
  right_inv p := by rfl
  map_add' x y := rfl
  map_smul' z x := rfl

lemma finite_K : Module.Finite Z K := by
  have := finite_F2
  exact Module.Finite.equiv kEquiv.symm

lemma finrank_K : Module.finrank Z K = 4 := by
  have := finite_F2
  rw [kEquiv.finrank_eq, Module.finrank_prod, finrank_F2]

noncomputable def lEquivK : K ≃ₗ[Z] L where
  toFun k := ⟨conjU k.1, k.1, k.2, rfl⟩
  invFun l := ⟨conjU.symm l.1, by
    rcases l.2 with ⟨k0, hk0, h_eq⟩
    change conjU k0 = l.1 at h_eq
    rw [← h_eq, conjU.symm_apply_apply]
    exact hk0⟩
  left_inv k := by apply Subtype.ext; exact conjU.symm_apply_apply k.1
  right_inv l := by apply Subtype.ext; exact conjU.apply_symm_apply l.1
  map_add' x y := by apply Subtype.ext; exact map_add conjU x.1 y.1
  map_smul' z x := by apply Subtype.ext; exact map_smul conjU z x.1

lemma finite_L : Module.Finite Z L := by
  have := finite_K
  exact Module.Finite.equiv lEquivK

lemma finrank_L : Module.finrank Z L = 4 := by
  have := finite_K
  rw [← lEquivK.finrank_eq, finrank_K]

lemma mulMap_snd_imJ_eq_zero (w : K ⊗[Z] L) :
    ((OMA.S_mo_18722.mulMap K L w) * u).snd.imJ = 0 := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul k l =>
    rcases l.2 with ⟨y, hyK, hyl⟩
    have hl_eq : (l : DAlg) = conjU y := hyl.symm
    change ((k : DAlg) * (l : DAlg) * u).snd.imJ = 0
    rw [hl_eq]
    have hconj : conjU y * u = u * y := by
      change u * y * u⁻¹ * u = u * y
      rw [mul_assoc, inv_mul_cancel₀ u_ne_zero, mul_one]
    rw [mul_assoc, hconj, ← mul_assoc]
    simp only [u, fst_mul, snd_mul, k.2.1, hyK.1, mul_zero, smul_zero, add_zero,
      zero_mul, mul_one, zero_add]
    rw [Quaternion.imJ_mul k.1.fst (sigmaQuat y.fst), sigmaQuat_apply]
    simp [k.2.2.1, k.2.2.2, hyK.2.1, hyK.2.2]
  | add x y hx hy =>
    simp only [map_add, add_mul, snd_add]
    rw [Quaternion.imJ_add, hx, hy, add_zero]

lemma not_injective_mulMap : ¬ Function.Injective (OMA.S_mo_18722.mulMap K L) := by
  have := finite_K
  have := finite_L
  have := finite_DAlg
  have hfin : Module.finrank Z (K ⊗[Z] L) = Module.finrank Z DAlg := by
    rw [Module.finrank_tensorProduct, finrank_K, finrank_L, finrank_DAlg]
  rw [LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin]
  intro hsurj
  let target : DAlg := (⟨0, qj⟩ : DAlg) * u⁻¹
  rcases hsurj target with ⟨w, hw⟩
  have h0 := mulMap_snd_imJ_eq_zero w
  rw [hw] at h0
  have h1 : (target * u).snd.imJ = 1 := by
    change ((⟨0, qj⟩ : DAlg) * u⁻¹ * u).snd.imJ = 1
    rw [mul_assoc, inv_mul_cancel₀ u_ne_zero, mul_one]
    rfl
  rw [h0] at h1
  exact zero_ne_one h1

end DAlg

end OMA.P_mo_18722

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_18722.main) := by
  intro h
  exact OMA.P_mo_18722.DAlg.not_injective_mulMap
    (h OMA.P_mo_18722.DAlg OMA.P_mo_18722.Z
      OMA.P_mo_18722.DAlg.center_DAlg
      OMA.P_mo_18722.DAlg.finite_DAlg
      ⟨OMA.P_mo_18722.DAlg.i1, OMA.P_mo_18722.DAlg.j1, OMA.P_mo_18722.DAlg.noncomm_DAlg⟩
      OMA.P_mo_18722.DAlg.K OMA.P_mo_18722.DAlg.L
      OMA.P_mo_18722.DAlg.isField_K OMA.P_mo_18722.DAlg.isField_L
      OMA.P_mo_18722.DAlg.max_K OMA.P_mo_18722.DAlg.max_L
      OMA.P_mo_18722.DAlg.inter_K_L)
