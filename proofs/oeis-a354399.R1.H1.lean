import OMAReductions.R_oeis_a354399_R1
import Mathlib

namespace TanhParity
open PowerSeries OMA.S_oeis_a354399

private def integral : Subring ℚ where
  carrier := {q | ∃ a b : ℤ, Odd b ∧ q*b=a}
  zero_mem' := ⟨0,1,by decide,by norm_num⟩
  one_mem' := ⟨1,1,by decide,by norm_num⟩
  add_mem' := by
    rintro x y ⟨a,b,hb,hx⟩ ⟨c,d,hd,hy⟩
    exact ⟨a*d+c*b,b*d,hb.mul hd,by push_cast; linear_combination (d:ℚ)*hx+(b:ℚ)*hy⟩
  mul_mem' := by
    rintro x y ⟨a,b,hb,hx⟩ ⟨c,d,hd,hy⟩
    exact ⟨a*c,b*d,hb.mul hd,by push_cast; linear_combination (y*(d:ℚ))*hx+(a:ℚ)*hy⟩
  neg_mem' := by
    rintro x ⟨a,b,hb,hx⟩
    exact ⟨-a,b,hb,by push_cast; linear_combination -hx⟩

private theorem div_odd {q : ℚ} {n : ℕ} (hq : q ∈ integral) (hn : Odd n) :
    q/n ∈ integral := by
  obtain ⟨a,b,hb,h⟩ := hq
  have hn0 : n≠0 := by obtain ⟨k,hk⟩ := hn; omega
  have hpos : (n:ℚ) ≠ 0 := by exact_mod_cast hn0
  refine ⟨a,b*n,hb.mul (by exact_mod_cast hn),?_⟩
  push_cast
  field_simp
  linear_combination h

private theorem one_add_twice {q : ℚ} (hq : q∈integral) : 1+2*q ≠ 0 := by
  obtain ⟨a,b,⟨w,hw⟩,h⟩ := hq
  intro hz
  have hh : (b:ℚ)+2*a=0 := by linear_combination (b:ℚ)*hz-2*h
  have hi : b+2*a=0 := by exact_mod_cast hh
  omega


private noncomputable def T : PowerSeries ℚ := sinhS*coshS⁻¹

private lemma deriv_sinh : d⁄dX ℚ sinhS = coshS := by
  ext n
  rw [coeff_derivative]
  simp only [sinhS, coshS, coeff_mk,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  by_cases h : Even n
  · rw [if_pos h, if_pos (by grind : Odd (n+1))]; field_simp
  · rw [if_neg h, if_neg (by grind : ¬Odd (n+1))]; ring

private lemma deriv_cosh : d⁄dX ℚ coshS = sinhS := by
  ext n
  rw [coeff_derivative]
  simp only [sinhS, coshS, coeff_mk,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  by_cases h : Odd n
  · rw [if_pos h, if_pos (by grind : Even (n+1))]; field_simp
  · rw [if_neg h, if_neg (by grind : ¬Even (n+1))]; ring

private lemma T_mul : T*coshS=sinhS := by
  have hc : constantCoeff coshS ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff]; norm_num [coshS]
  rw [T, mul_assoc, PowerSeries.inv_mul_cancel coshS hc, mul_one]

private lemma riccati : d⁄dX ℚ T = 1-T*T := by
  have hc : coshS ≠ 0 := by
    intro h
    have hh := congrArg (coeff 0) h
    norm_num [coshS] at hh
  apply mul_right_cancel₀ hc
  have h := congrArg (d⁄dX ℚ) T_mul
  rw [Derivation.leibniz,deriv_cosh,deriv_sinh] at h
  rw [sub_mul, one_mul, mul_assoc, T_mul]
  simp only [smul_eq_mul] at h
  linear_combination h

private lemma T_zero : coeff 0 T=0 := by
  rw [T, coeff_zero_eq_constantCoeff, map_mul, ← coeff_zero_eq_constantCoeff]
  simp [sinhS]

private lemma T_rec (n : ℕ) :
    coeff (n+1) T * (n+1) = (if n=0 then 1 else 0) -
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, coeff ij.1 T * coeff ij.2 T := by
  have h := congrArg (coeff n) riccati
  simpa only [coeff_derivative,map_sub,coeff_one,coeff_mul] using h

private lemma T_one : coeff 1 T = 1 := by simpa [T_zero] using T_rec 0

private theorem T_coeff (n : ℕ) :
    coeff n T ∈ integral ∧ (Even n → coeff n T=0) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [T_zero]
    | succ n =>
      have pair (ij : ℕ × ℕ) (h : ij ∈ Finset.HasAntidiagonal.antidiagonal n) := Finset.HasAntidiagonal.mem_antidiagonal.mp h
      have hrec := T_rec n
      by_cases he : Even (n+1)
      · have hsum : (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, coeff ij.1 T * coeff ij.2 T)=0 := by
          apply Finset.sum_eq_zero
          intro ij hij
          have hij' := pair ij hij
          by_cases hi : Even ij.1
          · rw [(ih ij.1 (by omega)).2 hi, zero_mul]
          · have hj : Even ij.2 := by grind
            rw [(ih ij.2 (by omega)).2 hj, mul_zero]
        have hn : n≠0 := by grind
        rw [hsum, if_neg hn, sub_zero] at hrec
        have hz : coeff (n+1) T = 0 := (mul_eq_zero.mp hrec).resolve_right (by positivity)
        simp [hz]
      · have hm : (if n=0 then (1:ℚ) else 0) -
              ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, coeff ij.1 T * coeff ij.2 T ∈ integral := by
          apply integral.sub_mem
          · split <;> simp
          · apply integral.sum_mem
            intro ij hij
            have h := pair ij hij
            exact integral.mul_mem (ih ij.1 (by omega)).1 (ih ij.2 (by omega)).1
        rw [← hrec] at hm
        have hg := div_odd hm (show Odd (n+1) by grind)
        have hx : ((n:ℚ)+1) ≠ 0 := by positivity
        simpa [Nat.cast_add, Nat.cast_one, hx, he] using hg


private noncomputable def V : PowerSeries ℚ := PowerSeries.mk fun n => coeff (n+1) T

private lemma factor_g : g = X^2*V := by
  have ht : T = X*V := by
    ext n
    cases n with
    | zero => simp [T_zero,coeff_zero_eq_constantCoeff]
    | succ n =>
      rw [← pow_one (X : PowerSeries ℚ),coeff_X_pow_mul']
      simp [V]
  change X*T=_
  rw [ht,pow_two,mul_assoc]

private lemma V_coeff (n : ℕ) : coeff n V∈integral := by
  simpa only [V,coeff_mk] using (T_coeff (n+1)).1

private lemma V_small : coeff 0 V=1 ∧ coeff 1 V=0 := by
  simpa only [V,coeff_mk] using And.intro T_one ((T_coeff 2).2 (by decide))

private lemma V_pow_integral (m n : ℕ) : coeff n (V^m) ∈ integral := by
  induction m generalizing n with
  | zero => simp only [pow_zero,coeff_one]; split <;> simp
  | succ m ih =>
    rw [pow_succ,coeff_mul]
    exact integral.sum_mem fun ij _ => integral.mul_mem (ih ij.1) (V_coeff ij.2)

private lemma V_pow_small (m : ℕ) : coeff 0 (V^m)=1 ∧ coeff 1 (V^m)=0 ∧
    coeff 2 (V^m)=(m:ℚ)*coeff 2 V := by
  induction m with
  | zero => norm_num [coeff_one]
  | succ m ih =>
    rcases ih with ⟨h0,h1,h2⟩
    rw [pow_succ]
    simp only [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ,h0,h1,h2,V_small.1,V_small.2,Nat.cast_succ]
    ring

private lemma coeff_g_pow (k m : ℕ) : coeff (2*k) (g^m) =
    if m≤k then coeff (2*k-2*m) (V^m) else 0 := by
  rw [factor_g,mul_pow,← pow_mul,coeff_X_pow_mul']
  split_ifs <;> first | rfl | omega


private noncomputable def term (k m : ℕ) : ℚ :=
  k.factorial * (coeff (2*k) (g^m) / m.factorial)

private lemma term_self (k : ℕ) : term k k = 1 := by
  rw [term, coeff_g_pow, if_pos le_rfl, Nat.sub_self, (V_pow_small k).1]
  field_simp

private lemma term_other {k m : ℕ} (h : m≠k) :
    ∃ z : ℚ, z∈integral ∧ term k m=2*z := by
  by_cases hmk : m≤k
  · by_cases he : k=m+1
    · subst k
      have hd : 2*(m+1)-2*m=2 := by omega
      have hev : 2 ∣ (m+1)*m := by
        rcases Nat.even_or_odd m with hm|hm
        · exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp hm) _
        · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp (show Even (m+1) by grind)) _
      obtain ⟨t,ht⟩ := hev
      have ht' : ((m:ℚ)+1)*m=2*(t:ℚ) := by exact_mod_cast ht
      refine ⟨t*coeff 2 V,integral.mul_mem (by exact_mod_cast intCast_mem integral (t:ℤ)) (V_coeff _),?_⟩
      rw [term,coeff_g_pow,if_pos hmk,hd,(V_pow_small m).2.2,Nat.factorial_succ]
      push_cast
      field_simp
      linear_combination coeff 2 V*ht'
    · have hd : 2 ≤ k-m := by omega
      obtain ⟨t,ht⟩ := Nat.dvd_factorial (by decide : 0<2) hd
      have hh := Nat.choose_mul_factorial_mul_factorial hmk
      rw [ht] at hh
      refine ⟨((k.choose m * t : ℕ):ℚ)*coeff (2*k-2*m) (V^m),
        integral.mul_mem (by exact_mod_cast intCast_mem integral ((k.choose m * t:ℕ):ℤ)) (V_pow_integral _ _),?_⟩
      rw [term,coeff_g_pow,if_pos hmk,← hh]
      push_cast
      field_simp
  · refine ⟨0,integral.zero_mem,?_⟩
    simp [term,coeff_g_pow,hmk]

theorem nonzero (k : ℕ) : A009273 k ≠ 0 := by
  classical
  let s := (Finset.range (2*k+1)).erase k
  have hv (m : ℕ) (hm : m∈s) := term_other (Finset.ne_of_mem_erase hm)
  choose z hz he using hv
  let Z := ∑ m ∈ s.attach, z m.val m.property
  have hZ : Z∈integral := integral.sum_mem (fun i _ => hz i.val i.property)
  have sumZ : ∑ m ∈ s, term k m = 2*Z := by
    rw [← Finset.sum_attach s (term k)]
    unfold Z
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => he x.val x.property
  have hk : k ∈ Finset.range (2*k+1) := by simp; omega
  have sumall : ∑ m ∈ Finset.range (2*k+1), term k m = 1+2*Z := by
    rw [← Finset.add_sum_erase _ _ hk,term_self k]
    exact congrArg (1+·) sumZ
  intro h
  unfold A009273 at h
  have fac : ((2*k).factorial:ℚ)≠0 := by positivity
  have hz := (mul_eq_zero.mp h).resolve_left fac
  apply one_add_twice hZ
  rw [← sumall]
  unfold term
  rw [← Finset.mul_sum, hz,mul_zero]

end TanhParity

theorem OMA.solution : OMA.R_oeis_a354399_R1.H1 := TanhParity.nonzero
