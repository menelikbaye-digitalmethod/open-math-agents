import FormalConjectures.Wikipedia.Transcendental
import Mathlib

/-!
# A modular reduction for Γ(1/6)

The two remaining inputs are the equianharmonic specialization of Nesterenko's
modular independence theorem and real half-period inversion for the triangular lattice.
The integral substitution is t = x⁻³. The comparison of real and complex beta
integrals follows @luciusacarr's treatment of the different cubic integral in R1.H2.

Reference: Yu. V. Nesterenko, Modular functions and transcendence questions (1996),
Theorem 1 and Corollary 5. DOI 10.1070/SM1996v187n09ABEH000158.
Credit: @psufka.
-/

namespace OMA.R_Transcendental_transcendental_gamma_one_div_six_R2

open UpperHalfPlane ModularGroup ModularForm EisensteinSeries Real Set MeasureTheory
open scoped MatrixGroups ModularForm

/-- The modular parameter at the order-three elliptic point. -/
lemma hexagonal_nome :
    Complex.exp (2*(π:ℂ)*Complex.I*(ρ:ℂ)) = -Complex.ofReal (Real.exp (-π*Real.sqrt 3)) ∧
      0 < Real.exp (-π*Real.sqrt 3) ∧ Real.exp (-π*Real.sqrt 3) < 1 := by
  have hh : 2*(π:ℂ)*Complex.I*(ρ:ℂ) = Complex.ofReal (-π*Real.sqrt 3) - (π:ℂ)*Complex.I := by
    apply Complex.ext <;> norm_num [ρ,Complex.mul_re,Complex.mul_im] <;> ring
  refine ⟨?_,Real.exp_pos _,Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos) (Real.sqrt_pos.mpr (by norm_num)))⟩
  rw [hh,Complex.exp_sub,← Complex.ofReal_exp,Complex.exp_pi_mul_I]
  ring

lemma st_rho : (S * T) • ρ = ρ := stabilizer_ρ.mpr (by simp)

lemma st_c : (S * T) 1 0 = 1 := by decide
lemma st_d : (S * T) 1 1 = 1 := by decide

lemma st_denom : UpperHalfPlane.denom ((S * T : SL(2, ℤ)) : GL (Fin 2) ℝ) ρ = (ρ : ℂ) + 1 := by
  rw [ModularGroup.denom_apply, st_c, st_d]
  simp

lemma shift_sq : ((ρ : ℂ) + 1)^2 = ρ := by linear_combination ρ_sq

lemma rho_shift_ne (a : ℝ) : (ρ : ℂ) + (a : ℂ) ≠ 0 := by
  intro hh
  have hi := congrArg Complex.im hh
  have pos : 0 < Real.sqrt 3 := by positivity
  simp [ρ] at hi

lemma fourth_zero : E₄ ρ = 0 := by
  have h := SlashInvariantForm.slash_action_eqn'' E₄
    (γ := ((S * T : SL(2, ℤ)) : GL (Fin 2) ℝ)) (show _ ∈ 𝒮ℒ from ⟨S * T, rfl⟩) ρ
  change E₄ ((S * T : SL(2, ℤ)) • ρ) = _ at h
  rw [st_rho, st_denom] at h
  norm_num only [zpow_ofNat] at h
  have hpow : ((ρ : ℂ) + 1)^4 = -(ρ : ℂ)-1 := by rw [show 4=2*2 by rfl, pow_mul, shift_sq, ρ_sq]
  rw [hpow] at h
  exact (mul_eq_zero.mp (show ((ρ : ℂ) + 2) * E₄ ρ = 0 by linear_combination h)).resolve_left (by simpa using rho_shift_ne 2)

lemma weight_two : E2 ρ * (π : ℂ) = 2 * (Real.sqrt 3 : ℂ) := by
  let t : ℂ := (ρ : ℂ) + 1
  have ht : t ≠ 0 := by simpa [t] using rho_shift_ne 1
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hc : (1 / (2 * riemannZeta 2) : ℂ) = 3 / (π : ℂ)^2 := by
    rw [riemannZeta_two]
    field_simp
    ring
  have h := congrFun (E2_slash_action (S*T)) ρ
  rw [ModularForm.SL_slash_apply, st_rho, st_denom] at h
  have raw : E2 ρ / t^2 = E2 ρ - (3/(π : ℂ)^2) * (2*π*Complex.I/t) := by
    simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, D2, st_denom, st_c, Int.cast_one, mul_one, hc, zpow_neg, zpow_ofNat, div_eq_mul_inv, t] using h
  have simple : E2 ρ / t^2 = E2 ρ - 6*Complex.I/((π : ℂ)*t) := by
    rw [raw]
    field_simp [ht,hπ]
    ring
  have e := (div_eq_iff (pow_ne_zero 2 ht)).mp simple
  have pe : E2 ρ * (t^2-1) = 6*Complex.I*t/(π : ℂ) := by
    calc
      _ = (6*Complex.I/((π : ℂ)*t))*t^2 := by linear_combination -e
      _ = _ := by field_simp [ht,hπ]
  have he : (E2 ρ * (π : ℂ)) * ((ρ : ℂ)-1) = 6*Complex.I*t := by
    rw [show (ρ : ℂ) = t^2 from shift_sq.symm]
    linear_combination (eq_div_iff hπ).mp pe
  have hcoef : (2*(Real.sqrt 3 : ℂ)) * ((ρ : ℂ)-1) = 6*Complex.I*t := by
    apply Complex.ext <;> norm_num [t,ρ,Complex.mul_re,Complex.mul_im] <;> nlinarith [Real.sq_sqrt (show 0 ≤ (3:ℝ) by norm_num)]
  exact mul_right_cancel₀ (by simpa [sub_eq_add_neg] using rho_shift_ne (-1)) (he.trans hcoef.symm)

lemma zero_specialization (f : Fin 4 → ℂ) (hz : f 2 = 0)
    (h : ∃ s : Finset (Fin 4), s.card = 3 ∧
      AlgebraicIndependent ℚ (fun i : s => f i)) :
    Transcendental (IntermediateField.adjoin ℚ ({f 1} : Set ℂ)) (f 3) := by
  obtain ⟨s,hs,hi⟩ := h
  have out : (2 : Fin 4) ∉ s := by
    intro hm
    apply hi.transcendental ⟨2,hm⟩
    change IsAlgebraic ℚ (f 2)
    rw [hz]
    exact isAlgebraic_zero
  have eq : s = Finset.univ.erase (2 : Fin 4) := by
    apply Finset.eq_of_subset_of_card_le
    · exact fun i hmem => Finset.mem_erase.mpr ⟨fun e => out (e ▸ hmem),Finset.mem_univ i⟩
    · rw [hs]; decide
  have h1 : (1:Fin 4) ∈ s := by rw [eq]; decide
  have h3 : (3:Fin 4) ∈ s := by rw [eq]; decide
  let j : s := ⟨1,h1⟩
  let k : s := ⟨3,h3⟩
  have hn : k ∉ ({j} : Set s) := by simp [k,j]
  have ht := hi.transcendental_adjoin hn
  rw [IntermediateField.transcendental_adjoin_iff]
  rw [Set.image_singleton] at ht
  exact ht

/-- The field-theoretic implication from the four values in Nesterenko's theorem. -/
lemma from_four_values (z : ℍ) (h₄ : E₄ z = 0)
    (h : let f : Fin 4 → ℂ := ![Complex.exp (2*π*Complex.I*(z:ℂ)),E2 z,E₄ z,E₆ z]
         ∃ s : Finset (Fin 4), s.card=3 ∧ AlgebraicIndependent ℚ (fun i : s => f i)) :
    Transcendental (IntermediateField.adjoin ℚ ({E2 z} : Set ℂ)) (E₆ z) := by
  let f : Fin 4 → ℂ := ![Complex.exp (2*π*Complex.I*(z:ℂ)),E2 z,E₄ z,E₆ z]
  exact zero_specialization f h₄ h

lemma parameter_image : (fun t : ℝ => t ^ (-(1/3):ℝ)) '' Set.Ioo 0 1 = Set.Ioi 1 := by
  ext x
  constructor
  · rintro ⟨t, ⟨ht,ht1⟩, rfl⟩
    exact Real.one_lt_rpow_of_pos_of_lt_one_of_neg ht ht1 (by norm_num)
  · intro hx
    have hx1 : 1 < x := hx
    have hx0 : 0 < x := by linarith
    refine ⟨x ^ (-3:ℝ), ⟨Real.rpow_pos_of_pos hx0 _, Real.rpow_lt_one_of_one_lt_of_neg hx1 (by norm_num)⟩, ?_⟩
    change (x ^ (-3:ℝ)) ^ (-(1/3):ℝ) = x
    rw [← Real.rpow_mul hx0.le]
    norm_num

lemma parameter_inj : Set.InjOn (fun t : ℝ => t ^ (-(1/3):ℝ)) (Set.Ioo 0 1) := by
  intro x hx y hy eq
  have eq' := congrArg (fun z : ℝ => z ^ (-3:ℝ)) eq
  simp only at eq'
  rw [← Real.rpow_mul hx.1.le, ← Real.rpow_mul hy.1.le] at eq'
  norm_num at eq'
  exact eq'

lemma jacobian {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    |(-(1/3):ℝ) * t ^ (-(1/3:ℝ)-1)| • (1/Real.sqrt ((t ^ (-(1/3):ℝ))^3 - 1)) =
      (1/3:ℝ) * (t ^ ((1/6:ℝ)-1) * (1-t)^((1/2:ℝ)-1)) := by
  have hu : 0 < 1-t := by linarith
  have hc : (t ^ (-(1/3):ℝ))^3 = t⁻¹ := by
    rw [← Real.rpow_mul_natCast ht.le]
    norm_num [Real.rpow_neg ht.le]
  have hd : t⁻¹ - 1 = (1-t)/t := by field_simp
  have hs : (1-t)^((1/2:ℝ)-1) = (Real.sqrt (1-t))⁻¹ := by
    rw [show (1/2:ℝ)-1 = -(1/2) by norm_num, Real.rpow_neg hu.le, Real.sqrt_eq_rpow]
  have hprod : t^(-(1/3:ℝ)-1) * Real.sqrt t = t^((1/6:ℝ)-1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht]
    norm_num
  have ha : (-(1/3):ℝ)*t^(-(1/3:ℝ)-1) < 0 := by
    exact mul_neg_of_neg_of_pos (by norm_num) (Real.rpow_pos_of_pos ht _)
  rw [hc,hd,Real.sqrt_div hu.le,hs,abs_of_neg ha,smul_eq_mul,← hprod]
  field_simp [ne_of_gt (Real.sqrt_pos.mpr ht), ne_of_gt (Real.sqrt_pos.mpr hu)]

lemma period_integral : (∫ x in Set.Ioi (1:ℝ), 1 / Real.sqrt (x^3-1)) =
    (1/3:ℝ) * ∫ t in (0:ℝ)..1, t ^ ((1/6:ℝ)-1) * (1-t)^((1/2:ℝ)-1) := by
  have deriv : ∀ t ∈ Set.Ioo (0:ℝ) 1, HasDerivWithinAt (fun x : ℝ => x ^ (-(1/3):ℝ))
      ((-(1/3):ℝ)*t^(-(1/3:ℝ)-1)) (Set.Ioo 0 1) t := by
    intro t ht
    exact (Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')).hasDerivWithinAt
  have subst := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo deriv parameter_inj
    (fun x : ℝ => 1/Real.sqrt (x^3-1))
  rw [parameter_image] at subst
  rw [subst, ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioo
  exact fun t ht => jacobian ht.1 ht.2

lemma complex_beta_real (s u : ℝ) : Complex.betaIntegral (s : ℂ) (u : ℂ) =
    ((∫ t in (0:ℝ)..1, t^(s-1) * (1-t)^(u-1) : ℝ) : ℂ) := by
  unfold Complex.betaIntegral
  rw [← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr_ae
  refine Filter.Eventually.of_forall (fun x hx => ?_)
  rw [Set.uIoc_of_le zero_le_one] at hx
  have h1 : (0:ℝ) ≤ 1-x := by linarith [hx.2]
  have e1 : (s:ℂ)-1 = ((s-1:ℝ):ℂ) := by push_cast; rfl
  have e2 : (u:ℂ)-1 = ((u-1:ℝ):ℂ) := by push_cast; rfl
  rw [e1,e2,Complex.ofReal_mul,Complex.ofReal_cpow hx.1.le,Complex.ofReal_cpow h1]
  push_cast
  rfl

/-- The real equianharmonic period in the normalization y² = 4x³ - 4. -/
lemma curve_period : ((∫ x in Set.Ioi (1:ℝ), 1 / Real.sqrt (x^3-1) : ℝ) : ℂ) =
    Complex.betaIntegral (1/6) (1/2)/3 := by
  rw [period_integral, show (1/6:ℂ)=((1/6:ℝ):ℂ) by norm_num, show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num,complex_beta_real]
  push_cast
  ring

lemma gamma_duplication_six : Real.Gamma (1/6)*Real.Gamma (2/3) =
    Real.Gamma (1/3)*(2:ℝ)^(2/3:ℝ)*Real.sqrt π := by
  have hd := Real.Gamma_mul_Gamma_add_half (1/6)
  rw [show (1:ℝ)/6+1/2=2/3 by norm_num, show 2*((1:ℝ)/6)=1/3 by norm_num,
    show (1:ℝ)-1/3=2/3 by norm_num] at hd
  exact hd

lemma gamma_reflection_third : Real.Gamma (1/3)*Real.Gamma (2/3) = π/(Real.sqrt 3/2) := by
  have he := Real.Gamma_mul_Gamma_one_sub (1/3)
  rw [show (1:ℝ)-1/3=2/3 by norm_num, show π*(1/3:ℝ)=π/3 by ring, Real.sin_pi_div_three] at he
  exact he

lemma square_aux {F G T r q w : ℝ} (hd : F*T=G*r*q) (he : G*T*w=2*q^2)
    (hq : q ≠ 0) (hw : w ≠ 0) (hr : r ≠ 0) : G^2=2*F*q/(w*r) := by
  apply (eq_div_iff (mul_ne_zero hw hr)).mpr
  apply mul_right_cancel₀ hq
  linear_combination -(G*w)*hd + F*he

lemma gamma_square : Real.Gamma (1/3)^2 =
    2*Real.Gamma (1/6)*Real.sqrt π/(Real.sqrt 3*(2:ℝ)^(2/3:ℝ)) := by
  have hd := gamma_duplication_six
  have he := gamma_reflection_third
  apply square_aux hd _ (by positivity) (by positivity) (by positivity)
  rw [he, Real.sq_sqrt Real.pi_pos.le]
  field_simp

lemma alg_quot {K L : Type*} [Field K] [Field L] [Algebra K L] {x y : L}
    (hx : IsAlgebraic K x) (hy : IsAlgebraic K y) : IsAlgebraic K (x/y) := by
  rw [div_eq_mul_inv]
  exact hx.mul hy.inv

lemma gamma_from_modular
    (hweight : E2 ρ * (π:ℂ) = 2*(Real.sqrt 3:ℂ))
    (hn : Transcendental (IntermediateField.adjoin ℚ ({E2 ρ} : Set ℂ)) (E₆ ρ))
    (hcm : (512:ℂ)*(π:ℂ)^12*E₆ ρ=27*(Real.Gamma (1/3):ℂ)^18) :
    Transcendental ℚ (Real.Gamma (1/6)) := by
  intro hG
  let K := IntermediateField.adjoin ℚ ({E2 ρ} : Set ℂ)
  change ¬ IsAlgebraic K (E₆ ρ) at hn
  apply hn
  have lift (x:ℝ) (hx : IsAlgebraic ℚ x) : IsAlgebraic K (x:ℂ) :=
    (IsAlgebraic.algebraMap (A:=ℂ) hx).extendScalars (algebraMap ℚ K).injective
  have natAlg (n:ℕ) : IsAlgebraic K (n:ℂ) := isAlgebraic_natCast n
  have hP : IsAlgebraic K (E2 ρ) :=
    isAlgebraic_algebraMap (⟨E2 ρ, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩ : K)
  have hw : IsAlgebraic K (Real.sqrt 3:ℂ) := by
    apply lift
    apply IsAlgebraic.of_pow (n:=2) (by decide)
    rw [Real.sq_sqrt (by norm_num)]
    exact isAlgebraic_algebraMap (3:ℚ)
  have hr : IsAlgebraic K (Complex.ofReal ((2:ℝ)^(2/3:ℝ))) := by
    apply lift
    apply IsAlgebraic.of_pow (n:=3) (by decide)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
    exact isAlgebraic_algebraMap (4:ℚ)
  have hPnz : E2 ρ ≠ 0 := by
    intro e
    rw [e,zero_mul] at hweight
    exact (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) (Complex.ofReal_ne_zero.mpr (by positivity))) hweight.symm
  have hpi : IsAlgebraic K (π:ℂ) := by
    have eq : (π:ℂ)=2*(Real.sqrt 3:ℂ)/E2 ρ := (eq_div_iff hPnz).mpr (by simpa [mul_comm] using hweight)
    rw [eq]
    exact alg_quot ((natAlg 2).mul hw) hP
  have hs : IsAlgebraic K (Real.sqrt π:ℂ) := by
    apply IsAlgebraic.of_pow (n:=2) (by decide)
    rw [← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
    exact hpi
  have ha : IsAlgebraic K (Real.Gamma (1/3):ℂ) := by
    apply IsAlgebraic.of_pow (n:=2) (by decide)
    have eq := congrArg Complex.ofReal gamma_square
    push_cast at eq
    rw [eq]
    exact alg_quot (((natAlg 2).mul (lift _ hG)).mul hs) (hw.mul hr)
  have den : (512:ℂ)*(π:ℂ)^12≠0 := mul_ne_zero (by norm_num) (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have eq : E₆ ρ = 27*(Real.Gamma (1/3):ℂ)^18/(512*(π:ℂ)^12) :=
    (eq_div_iff den).mpr (by rw [mul_comm (E₆ ρ)]; exact hcm)
  rw [eq]
  exact alg_quot ((natAlg 27).mul (ha.pow 18)) ((natAlg 512).mul (hpi.pow 12))

lemma beta_scaled_aux {B F G T r q w P : ℝ} (hb : B*T=F*q) (hd : F*T=G*r*q)
    (he : G*T*w=2*P) (hq : q^2=P) (hw : w^2=3) (hP : P ≠ 0) :
    4*P*B=3*G^3*r := by
  have hBT : B*T^2=G*r*P := by
    calc
      B*T^2=(B*T)*T := by ring
      _ = (F*T)*q := by rw [hb]; ring
      _ = G*r*P := by rw [hd,←hq]; ring
  have hs : T^2*G^2*3=4*P^2 := by
    calc
      T^2*G^2*3=(G*T)^2*w^2 := by rw [hw]; ring
      _=(G*T*w)^2 := by ring
      _=4*P^2 := by rw [he]; ring
  apply mul_left_cancel₀ hP
  calc
    P*(4*P*B)=B*(T^2*G^2*3) := by rw [hs]; ring
    _=(B*T^2)*(3*G^2) := by ring
    _=P*(3*G^3*r) := by rw [hBT]; ring

lemma beta_value : Complex.betaIntegral (1/6) (1/2)/3 =
    Complex.ofReal (Real.Gamma (1/3)^3*(2:ℝ)^(2/3:ℝ)/(4*π)) := by
  let B : ℝ := Real.Gamma (1/6)*Real.sqrt π / Real.Gamma (2/3)
  have hb : Complex.betaIntegral (1/6) (1/2) = (B:ℂ) := by
    rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by norm_num) (by norm_num)]
    rw [show (1/6:ℂ)+1/2=2/3 by norm_num]
    simp only [B, ← Real.Gamma_one_half_eq, Complex.ofReal_mul, Complex.ofReal_div,
      ← Complex.Gamma_ofReal, Complex.ofReal_one, Complex.ofReal_ofNat]
  have hd := gamma_duplication_six
  have he := gamma_reflection_third
  have gpos : Real.Gamma (2/3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have pair : Real.Gamma (1/3)*Real.Gamma (2/3)*Real.sqrt 3=2*π := by
    rw [he]
    field_simp
  have h := beta_scaled_aux (B:=B) (by simp [B,gpos]) hd pair (Real.sq_sqrt Real.pi_pos.le) (Real.sq_sqrt (by norm_num)) Real.pi_ne_zero
  have e : B/3=Real.Gamma (1/3)^3*(2:ℝ)^(2/3:ℝ)/(4*π) := by
    field_simp
    linear_combination h
  rw [hb,←e]
  push_cast
  rfl

lemma weight_six_from_period {R W : ℂ}
    (hW : W = Complex.betaIntegral (1/6) (1/2)/3)
    (hR : R = (27:ℂ)/2 * (W/(π:ℂ))^6) :
    (512:ℂ)*(π:ℂ)^12*R=27*(Real.Gamma (1/3):ℂ)^18 := by
  let r : ℝ := (2:ℝ)^(2/3:ℝ)
  have h3 : r^3=4 := by
    dsimp [r]
    rw [←Real.rpow_natCast, ←Real.rpow_mul (by norm_num)]
    norm_num
  have hr : (r:ℂ)^6=16 := by
    rw [show 6=3*2 by rfl,pow_mul,←Complex.ofReal_pow,h3]
    norm_num
  have hw : W=(Real.Gamma (1/3):ℂ)^3*(r:ℂ)/(4*(π:ℂ)) := by
    rw [hW,beta_value]
    push_cast
    rfl
  rw [hR,hw]
  have hpi : (π:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]
  ring_nf
  rw [hr]
  ring

lemma lattice_sum (L : PeriodPair) (z : ℍ) (h1 : L.ω₁ = (z:ℂ)) (h2 : L.ω₂ = 1)
    {k : ℕ} (hk : 3 ≤ k) :
    L.G k = 2 * riemannZeta k * E hk z := by
  let e : (Fin 2 → ℤ) ≃ L.lattice := (finTwoArrowEquiv ℤ).trans L.latticeEquivProd.symm.toEquiv
  calc
    L.G k = ∑' v : Fin 2 → ℤ, (((e v : L.lattice):ℂ)^k)⁻¹ :=
      (e.tsum_eq (fun a : L.lattice => ((a:ℂ)^k)⁻¹)).symm
    _ = ∑' v : Fin 2 → ℤ, eisSummand k v z := by
      apply tsum_congr
      intro v
      simp [e,PeriodPair.latticeEquiv_symm_apply,h1,h2,eisSummand]
    _ = riemannZeta k * eisensteinSeries (N:=1) 0 k z :=
      tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk z
    _ = _ := by
      change _ = 2 * riemannZeta k * ((1/2:ℂ) * eisensteinSeries (N:=1) 0 k z)
      ring

set_option maxRecDepth 4000 in
lemma zeta_six : riemannZeta 6 = (π:ℂ)^6/945 := by
  have hb : bernoulli 6=1/42 := by decide +kernel
  have h := riemannZeta_two_mul_nat (k:=3) (by decide)
  norm_num [hb,Nat.factorial] at h
  rw [h]
  ring

lemma half_derivative (L : PeriodPair) : L.derivWeierstrassP (L.ω₂/2)=0 := by
  have h := L.derivWeierstrassP_sub_coe (L.ω₂/2) ⟨L.ω₂, L.ω₂_mem_lattice⟩
  change L.derivWeierstrassP (L.ω₂/2-L.ω₂)=L.derivWeierstrassP (L.ω₂/2) at h
  rw [show L.ω₂/2-L.ω₂= -(L.ω₂/2) by ring,L.derivWeierstrassP_neg] at h
  linear_combination (-1/2:ℂ)*h

lemma modular_period_value (L : PeriodPair) (h1 : L.ω₁ = (ρ:ℂ)) (h2 : L.ω₂ = 1)
    (W : ℂ) (hp : L.weierstrassP (L.ω₂/2)=W^2) (h4 : E₄ ρ=0) :
    E₆ ρ=(27:ℂ)/2*(W/(π:ℂ))^6 := by
  have g2 : L.g₂=0 := by
    rw [PeriodPair.g₂,lattice_sum L ρ h1 h2 (show 3≤4 by decide)]
    change 60*(2*riemannZeta 4*E₄ ρ)=0
    rw [h4]; ring
  have g3 : L.g₃=(8/27:ℂ)*(π:ℂ)^6*E₆ ρ := by
    rw [PeriodPair.g₃,lattice_sum L ρ h1 h2 (show 3≤6 by decide)]
    change 140*(2*riemannZeta 6*E₆ ρ)=_
    rw [zeta_six]; ring
  have eqn := L.derivWeierstrassP_sq (L.ω₂/2) L.ω₂_div_two_notMem_lattice
  rw [half_derivative,hp,g2,g3] at eqn
  have hpi : (π:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  calc
    E₆ ρ=((27:ℂ)/2 * W^6)/(π:ℂ)^6 := by
      apply (eq_div_iff (pow_ne_zero _ hpi)).mpr
      linear_combination (27/8:ℂ)*eqn
    _ = (27:ℂ)/2*(W/(π:ℂ))^6 := by rw [div_pow]; ring

/-- The specialization of Nesterenko's modular independence theorem at the
negative real nome. The four entries are the nome and the three normalized
Eisenstein series of weights two, four and six. -/
def H1 : Prop :=
  let f : Fin 4 → ℂ := ![-Complex.ofReal (Real.exp (-π*Real.sqrt 3)), E2 ρ, E₄ ρ, E₆ ρ]
  ∃ s : Finset (Fin 4), s.card = 3 ∧ AlgebraicIndependent ℚ (fun i : s => f i)

/-- Real half-period inversion for the triangular lattice and the curve
with equation y² = 4x³ − 4. The integral is over real x > 1. -/
def H2 : Prop :=
  ∃ L : PeriodPair, L.ω₁ = (ρ:ℂ) ∧ L.ω₂ = 1 ∧
    L.weierstrassP (1/2) = ((∫ x in Set.Ioi (1:ℝ), 1/Real.sqrt (x^3-1) : ℝ) : ℂ)^2

theorem main : H1 → H2 → type_of% @Transcendental.transcendental_gamma_one_div_six := by
  intro hn hc
  obtain ⟨L,h₁,h₂,hp⟩ := hc
  let W : ℂ := ((∫ x in Set.Ioi (1:ℝ), 1/Real.sqrt (x^3-1) : ℝ) : ℂ)
  have hp' : L.weierstrassP (L.ω₂/2) = W^2 := by simpa only [h₂] using hp
  have hW : W = Complex.betaIntegral (1/6) (1/2)/3 := curve_period
  have hR := modular_period_value L h₁ h₂ W hp' fourth_zero
  have hind := from_four_values ρ fourth_zero (by simpa only [H1,hexagonal_nome.1] using hn)
  exact gamma_from_modular weight_two hind (weight_six_from_period hW hR)

end OMA.R_Transcendental_transcendental_gamma_one_div_six_R2
