import OMAStatements.S_oeis_a318245

/-! Bradley Klee's divisibility conjecture for A318245. The Weierstrass data
in the OEIS entry motivate the hypergeometric pullback. We verify its formal
differential equation and prove that the positive coefficients of both factors
are integral multiples of three.

Source: https://oeis.org/A318245
-/

namespace OMA.A318245

def c : ℕ → ℚ
  | 0 => 1
  | n+1 => 12*(12*(n:ℚ)+1)*(12*(n:ℚ)+5)*c n / ((n:ℚ)+1)^2

def h : ℕ → ℚ
  | 0 => 1
  | n+1 => 12*(4*(n:ℚ)+1)*h n / ((n:ℚ)+1)

open PowerSeries
abbrev PS := PowerSeries ℚ
noncomputable def cSeries : PS := PowerSeries.mk c
noncomputable def hSeries : PS := PowerSeries.mk h
noncomputable def t : PS := X-15*X^2+64*X^3
noncomputable def G : PS := 1-48*t
noncomputable def delta : PS := X^4*(1-16*X)^3*(3-64*X)^2
noncomputable def z : PS := delta*(G.invOfUnit 1)^3
noncomputable def candidate : PS := hSeries.subst t * cSeries.subst z

end OMA.A318245

namespace OMA.A318245
open Finset

private def progression (d a n : ℕ) := ∏ j ∈ range n, (d*j+a)

private theorem progression_pos (d a n : ℕ) (ha : 0<a) : 0<progression d a n := by
  exact Finset.prod_pos fun j _ => Nat.add_pos_right _ ha

private theorem progression_covers (d a n m : ℕ) (hm : 0 < m) (hcop : d.Coprime m)
    (hfac : m ∣ n.factorial) : m ∣ progression d a n := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let k := ((d:ZMod m)⁻¹*(a:ZMod m)).val
  have hk : (d:ZMod m)*(k:ZMod m)=a := by
    rw [show (k:ZMod m)=_ from ZMod.natCast_zmod_val _, ← mul_assoc, ZMod.coe_mul_inv_eq_one _ hcop,one_mul]
  have factor : (k.ascFactorial n : ZMod m)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr
    (hfac.trans (k.factorial_dvd_ascFactorial n))
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  calc
    ((progression d a n : ℕ) : ZMod m) = ∏ j ∈ range n, ((d : ZMod m) * ((k:ZMod m)+(j:ZMod m))) := by
      simp only [progression,Nat.cast_prod,Nat.cast_add,Nat.cast_mul]
      apply Finset.prod_congr rfl
      intro j _
      rw [mul_add,hk,add_comm]
    _ = (d:ZMod m)^n * (k.ascFactorial n : ZMod m) := by
      simp [Finset.prod_mul_distrib,Nat.ascFactorial_eq_prod_range]
    _ = 0 := by rw [factor,mul_zero]

private theorem progression_valuation {p d : ℕ} (hp : p.Prime) (hc : d.Coprime p)
    (a n : ℕ) (ha : 0<a) : n.factorial.factorization p ≤ (progression d a n).factorization p := by
  let k := n.factorial.factorization p
  apply (hp.pow_dvd_iff_le_factorization (progression_pos d a n ha).ne').mp
  exact progression_covers d a n (p^k) (pow_pos hp.pos _) (hc.pow_right _)
    ((hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero n)).mpr le_rfl)

private theorem factorial_budget {n : ℕ} (hn : 0<n) :
    2*n.factorial.factorization 3 < n := by
  rw [show 2=3-1 by decide,Nat.sub_one_mul_factorization_factorial Nat.prime_three]
  apply Nat.sub_lt hn
  have hle : Nat.digits 3 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne'
  exact List.sum_pos_iff_exists_pos_nat.mpr
    ⟨_,List.getLast_mem hle,Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 3 hn.ne')⟩

private theorem coeff_divisibility {n : ℕ} (hn : 0<n) (d e a b : ℕ)
    (hd : d∣12) (he : e∣12) (ha : 0<a) (hb : 0<b) :
    3*n.factorial^2 ∣ 12^n*progression d a n*progression e b n := by
  have hdv := progression_pos d a n ha
  have hev := progression_pos e b n hb
  apply (Nat.factorization_prime_le_iff_dvd (by positivity) (by positivity)).mp
  intro p hp
  rw [Nat.factorization_mul (a:=3) (b:=n.factorial^2) (by decide) (by positivity),
    Nat.factorization_mul (a:=12^n*progression d a n) (b:=progression e b n) (by positivity) hev.ne',
    Nat.factorization_mul (a:=12^n) (b:=progression d a n) (by positivity) hdv.ne']
  simp only [Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
  rcases eq_or_ne p 2 with rfl | h2
  · have zz : (12:ℕ).factorization 2 = 2 := by decide +kernel
    have zo : (3:ℕ).factorization 2 = 0 := by decide +kernel
    have h := Nat.factorization_factorial_le_div_pred Nat.prime_two n
    simp only [zz,zo] at *
    omega
  rcases eq_or_ne p 3 with rfl | h3
  · have zz : (12:ℕ).factorization 3 = 1 := by decide +kernel
    have zo : (3:ℕ).factorization 3 = 1 := by decide +kernel
    have h := factorial_budget hn
    simp only [zz,zo] at *
    omega
  have cp : (12:ℕ).Coprime p := by
    have h : (2:ℕ).Coprime p := (Nat.coprime_primes Nat.prime_two hp).mpr h2.symm
    have g : (3:ℕ).Coprime p := (Nat.coprime_primes Nat.prime_three hp).mpr h3.symm
    exact (h.mul_left h).mul_left g
  have du := progression_valuation hp (cp.coprime_dvd_left hd) a n ha
  have eu := progression_valuation hp (cp.coprime_dvd_left he) b n hb
  have z : (3:ℕ).factorization p=0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => h3 ((Nat.dvd_prime Nat.prime_three).mp h |>.resolve_left hp.ne_one))
  rw [z]
  omega

private theorem product_formula (d e a b : ℕ) (f : ℕ → ℚ) (h0 : f 0=1)
    (step : ∀ n : ℕ, ((n:ℚ)+1)^2*f (n+1)=
      12*((d:ℚ)*n+a)*((e:ℚ)*n+b)*f n) (n : ℕ) :
    (n.factorial:ℚ)^2*f n=((12^n*progression d a n*progression e b n : ℕ):ℚ) := by
  induction n with
  | zero => simp [progression,h0]
  | succ n ih =>
    have progress (m t : ℕ) :
        progression m t (n+1)=progression m t n*(m*n+t) := Finset.prod_range_succ _ _
    simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,
      progress,pow_succ] at ih ⊢
    linear_combination 12*((d:ℚ)*n+a)*((e:ℚ)*n+b)*ih+(n.factorial:ℚ)^2*(step n)

private theorem int_multiple (d e a b : ℕ) (f : ℕ → ℚ) (h0 : f 0=1)
    (step : ∀ n : ℕ, ((n:ℚ)+1)^2*f (n+1)=12*((d:ℚ)*n+a)*((e:ℚ)*n+b)*f n)
    (hd : d∣12) (he : e∣12) (ha : 0<a) (hb : 0<b) (n : ℕ) (hn : 0<n) :
    ∃ z : ℤ, f n=3*z := by
  obtain ⟨k,hk⟩ := coeff_divisibility hn d e a b hd he ha hb
  refine ⟨(k:ℤ), ?_⟩
  have hm := product_formula d e a b f h0 step n
  rw [hk] at hm
  push_cast at hm ⊢
  apply mul_left_cancel₀ (a:=(n.factorial:ℚ)^2) (by positivity)
  linear_combination hm

theorem c_multiple (n : ℕ) (hn : 0<n) : ∃ z : ℤ, c n=3*z := by
  apply int_multiple 12 12 1 5 c rfl _ (by decide) (by decide) (by decide) (by decide) n hn
  intro k
  rw [c]
  push_cast
  field_simp

theorem h_multiple (n : ℕ) (hn : 0<n) : ∃ z : ℤ, h n=3*z := by
  apply int_multiple 4 1 1 1 h rfl _ (by decide) (by decide) (by decide) (by decide) n hn
  intro k
  rw [h]
  push_cast
  field_simp

end OMA.A318245

namespace OMA.A318245
open PowerSeries

private noncomputable abbrev liftInt := PowerSeries.map (Int.castRingHom ℚ)

private def ThreeSeries (f : PS) := ∃ b : PowerSeries ℤ, f = 1 + C (3:ℚ)*liftInt b

private theorem threeSeries_mk (f : ℕ → ℚ) (hf : f 0=1)
    (positive : ∀ n : ℕ, 0<n → ∃ z : ℤ, f n=3*z) : ThreeSeries (PowerSeries.mk f) := by
  classical
  let b := PowerSeries.mk (fun n => if h : 0<n then (positive n h).choose else (0:ℤ))
  refine ⟨b,PowerSeries.ext fun n => ?_⟩
  rw [PowerSeries.coeff_mk,map_add,coeff_C_mul,coeff_map]
  by_cases h : 0<n
  · simpa [b,h,coeff_one, h.ne'] using (positive n h).choose_spec
  · obtain rfl : n=0 := by omega
    simp [b,hf]

private theorem ThreeSeries.pos {f : PS} (h : ThreeSeries f) {n : ℕ} (hn : 0<n) :
    ∃ z : ℤ, coeff n f=3*z := by
  obtain ⟨b,rfl⟩ := h
  refine ⟨coeff n b, ?_⟩
  simp [coeff_one,hn.ne',coeff_C_mul,liftInt]

private theorem ThreeSeries.mul {f g : PS} (hf : ThreeSeries f) (hg : ThreeSeries g) :
    ThreeSeries (f*g) := by
  obtain ⟨a,rfl⟩ := hf
  obtain ⟨b,rfl⟩ := hg
  refine ⟨a+b+C (3:ℤ)*a*b,?_⟩
  simp only [map_add,map_mul,PowerSeries.map_C]
  change (1+C (3:ℚ)*liftInt a)*(1+C (3:ℚ)*liftInt b)=
    1+C (3:ℚ)*(liftInt a+liftInt b+C (3:ℚ)*liftInt a*liftInt b)
  ring

private theorem ThreeSeries.substitute {f : PS} (hf : ThreeSeries f) (a : PowerSeries ℤ)
    (h0 : constantCoeff a=0) : ThreeSeries (f.subst (liftInt a)) := by
  obtain ⟨b,rfl⟩ := hf
  refine ⟨b.subst a, ?_⟩
  have ha := HasSubst.of_constantCoeff_zero' h0
  have hb : HasSubst (liftInt a) := HasSubst.of_constantCoeff_zero' (by
    rw [←coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,h0,map_zero])
  have hm : liftInt (b.subst a) = (liftInt b).subst (liftInt a) := PowerSeries.map_subst ha _
  rw [hm,← PowerSeries.coe_substAlgHom hb,map_add,map_mul,map_one]
  congr 2
  norm_num only [map_ofNat]

theorem candidate_multiple (n : ℕ) (hn : 0<n) : ∃ k : ℤ, coeff n candidate=3*k := by
  let ti : PowerSeries ℤ := X-15*X^2+64*X^3
  let gi : PowerSeries ℤ := 1-48*ti
  let di : PowerSeries ℤ := X^4*(1-16*X)^3*(3-64*X)^2
  let zi : PowerSeries ℤ := di*(gi.invOfUnit 1)^3
  have ti0 : constantCoeff ti=0 := by simp [ti]
  have gi0 : constantCoeff gi=1 := by simp [gi,ti0]
  have zi0 : constantCoeff zi=0 := by simp [zi,di]
  have hti : liftInt ti=t := by simp only [ti,t,map_add,map_sub,map_mul,map_pow,map_ofNat,PowerSeries.map_X]
  have hgi : liftInt gi=G := by simp only [gi,G,map_sub,map_mul,map_one,map_ofNat,hti]
  have hdi : liftInt di=delta := by simp only [di,delta,map_mul,map_sub,map_pow,map_one,map_ofNat,PowerSeries.map_X]
  have iq : G*G.invOfUnit 1=1 := PowerSeries.mul_invOfUnit _ _ (by simp [G,t])
  have iz := congrArg liftInt (PowerSeries.invOfUnit_mul gi 1 (by simpa using gi0))
  rw [map_mul,hgi,map_one] at iz
  have hi : liftInt (gi.invOfUnit 1)=G.invOfUnit 1 := left_inv_eq_right_inv iz iq
  have hzi : liftInt zi=z := by simp [zi,z,hdi,hi]
  have hH := (threeSeries_mk h rfl h_multiple).substitute ti ti0
  have hC := (threeSeries_mk c rfl c_multiple).substitute zi zi0
  rw [hti] at hH
  rw [hzi] at hC
  exact (hH.mul hC).pos hn

end OMA.A318245

namespace OMA.A318245
open PowerSeries

noncomputable def W : PS := X*(3-112*X+1024*X^2)
noncomputable def b : PS := 3-224*X+3072*X^2
noncomputable def k : PS := 960*X-36
noncomputable def U : PS := G*(PowerSeries.derivative ℚ) delta-3*(PowerSeries.derivative ℚ) G*delta
noncomputable def V : PS := G*(PowerSeries.derivative ℚ) U-4*(PowerSeries.derivative ℚ) G*U
noncomputable def E : PS := W*(5*((PowerSeries.derivative ℚ) G)^2-4*G*(PowerSeries.derivative ℚ) ((PowerSeries.derivative ℚ) G))-4*b*G*(PowerSeries.derivative ℚ) G+16*k*G^2

private theorem derivative_number (n : ℕ) [n.AtLeastTwo] :
    (PowerSeries.derivative ℚ) (OfNat.ofNat n : PS) = 0 := by
  simpa only [Nat.cast_ofNat] using (Derivation.map_natCast (PowerSeries.derivative ℚ) (OfNat.ofNat n : ℕ))

private theorem G_deriv_poly : (PowerSeries.derivative ℚ) G = -48+1440*X-9216*X^2 := by
  simp [G,t,Derivation.leibniz,smul_eq_mul,nsmul_eq_mul]
  simp only [derivative_number 48, derivative_number 15, derivative_number 64]
  ring

private theorem G_deriv2_poly : (PowerSeries.derivative ℚ) ((PowerSeries.derivative ℚ) G) = 1440-18432*X := by
  rw [G_deriv_poly]
  simp [Derivation.leibniz,smul_eq_mul,nsmul_eq_mul]
  simp only [derivative_number 48, derivative_number 1440, derivative_number 9216]
  ring

private theorem U_poly : U = X^3*(36-4512*X+242016*X^2-7212288*X^3+
    129171456*X^4-1392574464*X^5+8380219392*X^6-21743271936*X^7) := by
  rw [U,G_deriv_poly]
  simp [G,t,delta,Derivation.leibniz,smul_eq_mul,nsmul_eq_mul]
  simp only [derivative_number 3, derivative_number 64, derivative_number 16]
  ring

set_option maxHeartbeats 4000000 in
theorem pullback_polynomial_one :
    60*(16*W*U^2)+E*delta*(G^3-1728*delta)=0 := by
  rw [E,G_deriv2_poly,G_deriv_poly,U_poly]
  unfold W b k G t delta
  ring

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem pullback_polynomial_two :
    60*(16*W*G^3*V-8*W*G^3*(PowerSeries.derivative ℚ) G*U+16*b*G^4*U)+E*G^3*(G^3-2592*delta)=0 := by
  rw [V,E,G_deriv2_poly,G_deriv_poly,U_poly]
  unfold W b k G t delta
  simp [Derivation.leibniz,smul_eq_mul,nsmul_eq_mul]
  simp only [derivative_number 36, derivative_number 4512, derivative_number 242016, derivative_number 7212288, derivative_number 129171456, derivative_number 1392574464, derivative_number 8380219392, derivative_number 21743271936]
  ring

end OMA.A318245

namespace OMA.A318245
open PowerSeries

private lemma c_step (n : ℕ) : c (n+1)*((n:ℚ)+1)^2 =
    12*(12*(n:ℚ)+1)*(12*(n:ℚ)+5)*c n := by
  rw [c,div_mul_cancel₀ _ (by positivity)]

private lemma h_step (n : ℕ) : h (n+1)*((n:ℚ)+1) = 12*(4*(n:ℚ)+1)*h n := by
  rw [h,div_mul_cancel₀ _ (by positivity)]

private lemma moncoeff (j k : ℕ) (w : ℚ) (y : PS) :
    coeff j (C w * X^k * y) = w * (if k ≤ j then coeff (j-k) y else 0) := by
  rw [mul_assoc,coeff_C_mul,coeff_X_pow_mul']

private lemma c_ode : X*(1-1728*X)*(PowerSeries.derivative ℚ) ((PowerSeries.derivative ℚ) cSeries)+(1-2592*X)*(PowerSeries.derivative ℚ) cSeries-60*cSeries=0 := by
  have e : X*(1-1728*X)*(PowerSeries.derivative ℚ) ((PowerSeries.derivative ℚ) cSeries)+(1-2592*X)*(PowerSeries.derivative ℚ) cSeries-60*cSeries =
      C 1 * X^1 * (PowerSeries.derivative ℚ) ((PowerSeries.derivative ℚ) cSeries) - C 1728 * X^2 * (PowerSeries.derivative ℚ) ((PowerSeries.derivative ℚ) cSeries) +
      C 1 * X^0 * (PowerSeries.derivative ℚ) cSeries - C 2592 * X^1 * (PowerSeries.derivative ℚ) cSeries - C 60 * X^0 * cSeries := by
    simp only [map_one,map_ofNat]
    ring
  rw [e]
  ext n
  simp only [map_sub,map_add,moncoeff,map_zero]
  have recurrence := c_step n
  cases n with
  | zero => norm_num [coeff_derivative,cSeries,coeff_mk,c]
  | succ n =>
    cases n with
    | zero => norm_num [coeff_derivative,cSeries,coeff_mk,c]
    | succ n =>
      simp [coeff_derivative,cSeries,coeff_mk] at recurrence ⊢
      linear_combination recurrence

private lemma h_ode : (1-48*X)*(PowerSeries.derivative ℚ) hSeries=12*hSeries := by
  have e : (1-48*X)*(PowerSeries.derivative ℚ) hSeries-12*hSeries =
      C 1*X^0*(PowerSeries.derivative ℚ) hSeries-C 48*X^1*(PowerSeries.derivative ℚ) hSeries-C 12*X^0*hSeries := by simp only [map_one,map_ofNat]; ring
  apply sub_eq_zero.mp
  rw [e]
  ext n
  simp only [map_sub,moncoeff,map_zero]
  have recurrence := h_step n
  cases n with
  | zero => norm_num [coeff_derivative,hSeries,coeff_mk,h]
  | succ n =>
    simp [coeff_derivative,hSeries,coeff_mk] at recurrence ⊢
    linear_combination recurrence

end OMA.A318245

namespace OMA.A318245
open PowerSeries

private noncomputable def pref : PS := hSeries.subst t
private noncomputable def F0 : PS := cSeries.subst z
private noncomputable def F1 : PS := ((PowerSeries.derivative ℚ) cSeries).subst z
private noncomputable def F2 : PS := ((PowerSeries.derivative ℚ) ((PowerSeries.derivative ℚ) cSeries)).subst z

private theorem subst_t : HasSubst t := by
  change IsNilpotent (PowerSeries.constantCoeff t)
  simp [t]

private theorem subst_z : HasSubst z := by
  change IsNilpotent (PowerSeries.constantCoeff z)
  simp [z,delta]

private lemma gd : G^3*z=delta := by
  have inv : G*G.invOfUnit 1=1 := mul_invOfUnit G 1 (by simp [G,t])
  calc
    _ = delta*(G*G.invOfUnit 1)^3 := by unfold z; ring
    _ = _ := by rw [inv]; ring

private lemma zu : G^4*(PowerSeries.derivative ℚ) z=U := by
  have eq := congrArg (PowerSeries.derivative ℚ) gd
  simp only [Derivation.leibniz,smul_eq_mul,derivative_pow] at eq
  unfold U
  linear_combination G*eq-3*((PowerSeries.derivative ℚ) G)*gd

private lemma zv : G^5*(PowerSeries.derivative ℚ) ((PowerSeries.derivative ℚ) z)=V := by
  have eq := congrArg (PowerSeries.derivative ℚ) zu
  simp only [Derivation.leibniz,smul_eq_mul,derivative_pow] at eq
  unfold V
  linear_combination G*eq-4*((PowerSeries.derivative ℚ) G)*zu

private theorem pref_one : 4*G*(PowerSeries.derivative ℚ) pref = -((PowerSeries.derivative ℚ) G)*pref := by
  have eq := congrArg (substAlgHom (R := ℚ) subst_t) h_ode
  simp only [map_mul,map_sub,map_one,map_ofNat,substAlgHom_X,coe_substAlgHom] at eq
  have dG : (PowerSeries.derivative ℚ) G = -(48*(PowerSeries.derivative ℚ) t) := by
    unfold G
    simp [Derivation.leibniz,smul_eq_mul,derivative_number 48]
  change 4*G*(PowerSeries.derivative ℚ) (hSeries.subst t)=-((PowerSeries.derivative ℚ) G)*hSeries.subst t
  rw [derivative_subst subst_t,dG]
  unfold G
  linear_combination 4*((PowerSeries.derivative ℚ) t)*eq

private theorem pref_two : 16*G^2 * (PowerSeries.derivative ℚ) ((PowerSeries.derivative ℚ) pref) = (5*((PowerSeries.derivative ℚ) G)^2-4*G*(PowerSeries.derivative ℚ) ((PowerSeries.derivative ℚ) G))*pref := by
  have eq := congrArg (PowerSeries.derivative ℚ) pref_one
  simp [Derivation.leibniz,smul_eq_mul,derivative_number 4] at eq
  linear_combination 4*G*eq - 5*((PowerSeries.derivative ℚ) G)*pref_one

private theorem transformed_hypergeom :
    delta*(G^3-1728*delta)*F2+G^3*(G^3-2592*delta)*F1-60*G^6*F0=0 := by
  have eq := congrArg (substAlgHom (R := ℚ) subst_z) c_ode
  simp only [map_mul,map_add,map_sub,map_zero,map_one,map_ofNat,substAlgHom_X,coe_substAlgHom] at eq
  rw [←gd]
  unfold F0 F1 F2
  linear_combination G^6*eq

private lemma deriv_candidate : (PowerSeries.derivative ℚ) candidate=(PowerSeries.derivative ℚ) pref*F0+pref*F1*(PowerSeries.derivative ℚ) z := by
  change (PowerSeries.derivative ℚ) (pref*F0)=_
  rw [Derivation.leibniz]
  change pref*(PowerSeries.derivative ℚ) (cSeries.subst z)+F0*(PowerSeries.derivative ℚ) pref=_
  rw [derivative_subst subst_z]
  unfold F1
  ring

private lemma deriv_two_candidate :
    (PowerSeries.derivative ℚ) ((PowerSeries.derivative ℚ) candidate)=(PowerSeries.derivative ℚ) ((PowerSeries.derivative ℚ) pref)*F0+(2*(PowerSeries.derivative ℚ) pref*(PowerSeries.derivative ℚ) z+pref*(PowerSeries.derivative ℚ) ((PowerSeries.derivative ℚ) z))*F1+pref*((PowerSeries.derivative ℚ) z)^2*F2 := by
  rw [deriv_candidate]
  have df0 : (PowerSeries.derivative ℚ) F0=F1*(PowerSeries.derivative ℚ) z := derivative_subst subst_z
  have df1 : (PowerSeries.derivative ℚ) F1=F2*(PowerSeries.derivative ℚ) z := derivative_subst subst_z
  simp only [map_add,Derivation.leibniz,smul_eq_mul,df0,df1]
  ring

private lemma cleared :
    16*G^8*(W*(PowerSeries.derivative ℚ) ((PowerSeries.derivative ℚ) candidate)+b*(PowerSeries.derivative ℚ) candidate+k*candidate) =
      pref*(G^6*E*F0+(16*W*G^3*V-8*W*G^3*(PowerSeries.derivative ℚ) G*U+16*b*G^4*U)*F1+16*W*U^2*F2) := by
  rw [deriv_two_candidate,deriv_candidate]
  change 16*G^8*(W*((PowerSeries.derivative ℚ) ((PowerSeries.derivative ℚ) pref)*F0+(2*(PowerSeries.derivative ℚ) pref*(PowerSeries.derivative ℚ) z+pref*(PowerSeries.derivative ℚ) ((PowerSeries.derivative ℚ) z))*F1+pref*((PowerSeries.derivative ℚ) z)^2*F2)+
    b*((PowerSeries.derivative ℚ) pref*F0+pref*F1*(PowerSeries.derivative ℚ) z)+k*(pref*F0))=_
  calc
    _ = W*G^6*(16*G^2*(PowerSeries.derivative ℚ) ((PowerSeries.derivative ℚ) pref))*F0+
        8*W*G^3*(4*G*(PowerSeries.derivative ℚ) pref)*(G^4*(PowerSeries.derivative ℚ) z)*F1+16*W*G^3*pref*(G^5*(PowerSeries.derivative ℚ) ((PowerSeries.derivative ℚ) z))*F1+
        16*W*pref*(G^4*(PowerSeries.derivative ℚ) z)^2*F2+4*b*G^7*(4*G*(PowerSeries.derivative ℚ) pref)*F0+
        16*b*G^4*pref*(G^4*(PowerSeries.derivative ℚ) z)*F1+16*k*G^8*pref*F0 := by ring
    _ = _ := by rw [pref_two,pref_one,zu,zv]; unfold E; ring

theorem candidate_ode :
    X*(3-112*X+1024*X^2)*(PowerSeries.derivative ℚ) ((PowerSeries.derivative ℚ) candidate)+(3-224*X+3072*X^2)*(PowerSeries.derivative ℚ) candidate+
      (960*X-36)*candidate=0 := by
  change W*(PowerSeries.derivative ℚ) ((PowerSeries.derivative ℚ) candidate)+b*(PowerSeries.derivative ℚ) candidate+k*candidate=0
  have gne : G≠0 := fun he => by
    have z0 := congrArg PowerSeries.constantCoeff he
    simp [G,t] at z0
  have nz_literal (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : PS) ≠ 0 := by
    intro he
    have e := congrArg PowerSeries.constantCoeff he
    simp only [map_ofNat, map_zero] at e
    exact (OfNat.ofNat_ne_zero n) e
  apply mul_left_cancel₀ (show (60:PS)*(16*G^8)≠0 by
    exact mul_ne_zero (nz_literal 60) (mul_ne_zero (nz_literal 16) (pow_ne_zero _ gne)))
  rw [mul_zero,mul_assoc,cleared]
  linear_combination pref*F1*pullback_polynomial_two + pref*F2*pullback_polynomial_one -
    pref*E*transformed_hypergeom

end OMA.A318245

namespace OMA.A318245

open PowerSeries

theorem candidate_const : constantCoeff candidate = 1 := by
  have composed (f a : PS) (ha : constantCoeff a = 0) :
      constantCoeff (f.subst a) = coeff 0 f := by
    change MvPowerSeries.constantCoeff _ = _
    rw [constantCoeff_subst (HasSubst.of_constantCoeff_zero ha), finsum_eq_single _ 0]
    · simp
    · intro n hn
      change coeff n f • constantCoeff (a^n) = 0
      rw [map_pow,ha,zero_pow hn,smul_zero]
  rw [candidate,map_mul,composed _ t (by simp [t]),composed _ z (by simp [z,delta])]
  simp [hSeries,cSeries,h,c]

end OMA.A318245

namespace OMA.A318245

open PowerSeries

/-- The differential equation determines all coefficients from its constant term. -/
theorem ode_coeff_unique (y : PS) (hy : constantCoeff y = 1)
    (hode : X*(3-112*X+1024*X^2)*(PowerSeries.derivative ℚ) ((PowerSeries.derivative ℚ) y) +
      (3-224*X+3072*X^2)*(PowerSeries.derivative ℚ) y + (960*X-36)*y = 0) :
    ∀ n, coeff n y = S_oeis_a318245.a n := by
  have polynomial_identity :
      C (3:ℚ)*(X^1*(PowerSeries.derivative ℚ) ((PowerSeries.derivative ℚ) y)) - C (112:ℚ)*(X^2*(PowerSeries.derivative ℚ) ((PowerSeries.derivative ℚ) y)) +
      C (1024:ℚ)*(X^3*(PowerSeries.derivative ℚ) ((PowerSeries.derivative ℚ) y)) + C (3:ℚ)*(PowerSeries.derivative ℚ) y -
      C (224:ℚ)*(X^1*(PowerSeries.derivative ℚ) y) + C (3072:ℚ)*(X^2*(PowerSeries.derivative ℚ) y) +
      C (960:ℚ)*(X^1*y) - C (36:ℚ)*y = 0 := by
    simp only [map_ofNat]
    convert hode using 1
    ring
  have eqn (k : ℕ) := congrArg (coeff k) polynomial_identity
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simpa only [coeff_zero_eq_constantCoeff, S_oeis_a318245.a] using hy
    | 1 =>
      have h := eqn 0
      simp only [map_add, map_sub, map_zero, coeff_C_mul, coeff_X_pow_mul',
        coeff_derivative] at h
      norm_num [coeff_zero_eq_constantCoeff,hy] at h
      norm_num [S_oeis_a318245.a]
      linarith
    | n+2 =>
      rw [S_oeis_a318245.a, ← ih (n+1) (by omega), ← ih n (by omega)]
      apply (eq_div_iff (by positivity)).2
      have h := eqn (n+1)
      simp only [map_add, map_sub, map_zero, coeff_C_mul, coeff_X_pow_mul'] at h
      rcases n with _ | _ | k
      all_goals
        simp [coeff_derivative, Nat.add_assoc] at h ⊢
        linear_combination h

end OMA.A318245

theorem OMA.solution : type_of% @OMA.S_oeis_a318245.main := by
  intro n hn
  rw [← OMA.A318245.ode_coeff_unique _ OMA.A318245.candidate_const OMA.A318245.candidate_ode n]
  exact OMA.A318245.candidate_multiple n hn
