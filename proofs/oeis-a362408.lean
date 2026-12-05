import OMAStatements.S_oeis_a362408

/-! Supercongruences conjectured by Peter Bala for OEIS A362408.
For the quotient R(X)^p/R(X^p), the first-order binomial correction has
no terms in degrees divisible by p. In degree p, reciprocity and the
logarithmic derivative give one further power of p. -/

namespace OMA.A362408
open PowerSeries OMA.S_oeis_a362408
noncomputable section
private abbrev PS := PowerSeries ℤ
private def Thin (p : ℕ) (u : PS) := ∀ i, p ∣ i → coeff i u = 0
private def Good (p : ℕ) (hp : p.Prime) (f g : PS) : Prop :=
  ∃ u v : PS, Thin p u ∧ f = expand p hp.ne_zero g + C (p:ℤ)*u + C (p:ℤ)^2*v

private theorem thin_zero (p : ℕ) : Thin p 0 := by intro i hi; simp
private theorem thin_add {p : ℕ} {u v : PS} (hu : Thin p u) (hv : Thin p v) : Thin p (u+v) := by
  intro i hi
  simp [hu i hi,hv i hi]
private theorem thin_neg {p : ℕ} {u : PS} (hu : Thin p u) : Thin p (-u) := by
  intro i hi
  simp [hu i hi]
private theorem thin_times {p : ℕ} (hp : p.Prime) {u : PS} (hu : Thin p u) (g : PS) :
    Thin p (u*expand p hp.ne_zero g) := by
  intro i hi
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro ab hab
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  by_cases hb : p ∣ ab.2
  · have ha : p ∣ ab.1 := (Nat.dvd_add_left hb).mp (hsum ▸ hi)
    rw [hu _ ha,zero_mul]
  · rw [coeff_expand_of_not_dvd p hp.ne_zero g hb,mul_zero]

private theorem good_mul {p : ℕ} {hp : p.Prime} {f g h k : PS}
    (hf : Good p hp f g) (hh : Good p hp h k) : Good p hp (f*h) (g*k) := by
  obtain ⟨u,v,hu,hf⟩ := hf
  obtain ⟨s,t,hs,hh⟩ := hh
  let A := expand p hp.ne_zero g
  let B := expand p hp.ne_zero k
  let P : PS := C (p:ℤ)
  refine ⟨u*B+s*A,v*B+t*A+u*s+P*(u*t+s*v)+P^2*v*t,
    thin_add (thin_times hp hu k) (thin_times hp hs g),?_⟩
  rw [hf,hh,map_mul]
  dsimp [A,B,P]
  ring

private theorem good_one (p : ℕ) (hp : p.Prime) : Good p hp 1 1 := by
  exact ⟨0,0,thin_zero _,by simp⟩
private theorem good_pow {p : ℕ} {hp : p.Prime} {f g : PS} (h : Good p hp f g) (n : ℕ) :
    Good p hp (f^n) (g^n) := by
  induction n with
  | zero => simpa using good_one p hp
  | succ n ih => simpa [pow_succ] using good_mul ih h

private theorem good_inverse {p : ℕ} {hp : p.Prime} {f g h k : PS}
    (hf : Good p hp f g) (fh : f*h=1) (gk : g*k=1) : Good p hp h k := by
  obtain ⟨u,v,hu,hf⟩ := hf
  let G := expand p hp.ne_zero g
  let K := expand p hp.ne_zero k
  let P : PS := C (p:ℤ)
  have hGK : G*K=1 := by dsimp [G,K]; rw [← map_mul,gk,map_one]
  have he : f=G+P*(u+P*v) := by rw [hf]; dsimp [G,P]; ring
  have hh : h = K - P*(u+P*v)*K*h := by
    linear_combination (norm := ring_nf) -K*h*he - h*hGK + K*fh
  refine ⟨-(u*(K*K)),(u+P*v)^2*K^2*h-v*K^2,?_,?_⟩
  · apply thin_neg
    have hk : K*K=expand p hp.ne_zero (k*k) := (map_mul _ _ _).symm
    rw [hk]
    exact thin_times hp hu _
  · change h=K+P* -(u*(K*K))+P^2*((u+P*v)^2*K^2*h-v*K^2)
    linear_combination (norm := ring_nf) (1-P*(u+P*v)*K)*hh



private theorem good_linear (p : ℕ) (hp : p.Prime) (c : ℤ) (hc : c^p=c) :
    Good p hp ((1+C c*X)^p) (1+C c*X) := by
  let s := (Finset.range p).erase 0
  let b : ℕ → PS := fun j => C ((p.choose j : ℤ) * c^j) * X^j
  let u : ℕ → PS := fun j => C (((p.choose j / p : ℕ) : ℤ) * c^j) * X^j
  have spec (j : ℕ) (hj : j∈s) : 0<j ∧ j<p := by
    exact ⟨Nat.pos_of_ne_zero (Finset.mem_erase.mp hj).1,Finset.mem_range.mp (Finset.mem_erase.mp hj).2⟩
  have mid (j : ℕ) (hj : j∈s) : b j = C (p:ℤ) * u j := by
    obtain ⟨h0,hlt⟩ := spec j hj
    have h := Nat.mul_div_cancel' (hp.dvd_choose_self h0.ne' hlt)
    have he : (p:ℤ) * ((p.choose j / p : ℕ):ℤ) = (p.choose j:ℤ) := by exact_mod_cast h
    dsimp only [u,b]
    rw [← mul_assoc,← map_mul,← mul_assoc,he]
  have form : ((1+C c*X : PS)^p) = ∑ j ∈ Finset.range (p+1), b j := by
    rw [add_comm,add_pow]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [b,one_pow,mul_one,mul_pow,map_mul,map_pow,map_natCast]
    ring
  refine ⟨∑ j ∈ s, u j,0,?_,?_⟩
  · intro i hi
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro j hj
    obtain ⟨h0,hlt⟩ := spec j hj
    have hn : i≠j := by
      rintro rfl
      exact (not_le_of_gt hlt) (Nat.le_of_dvd h0 hi)
    simp only [u,coeff_C_mul,coeff_X_pow,if_neg hn,mul_zero]
  · have split := Finset.sum_erase_add (Finset.range p) b (Finset.mem_range.mpr hp.pos)
    rw [form,Finset.sum_range_succ,← split]
    change (∑ j ∈ s, b j)+b 0+b p=_
    rw [Finset.sum_congr rfl mid,← Finset.mul_sum]
    simp only [b,Nat.choose_self,Nat.choose_zero_right,Nat.cast_one,mul_one,one_mul,pow_zero,map_one,mul_zero,add_zero,map_add,map_mul,expand_X,expand_C,one_mul,hc]
    ring

private theorem good_expand_three {p : ℕ} {hp : p.Prime} (h5 : 5≤p) {f g : PS}
    (h : Good p hp f g) : Good p hp (expand 3 (by decide) f) (expand 3 (by decide) g) := by
  obtain ⟨u,v,hu,h⟩ := h
  refine ⟨expand 3 (by decide) u,expand 3 (by decide) v,?_,?_⟩
  · intro i hi
    rw [coeff_expand]
    split_ifs with h3
    · apply hu
      obtain ⟨j,rfl⟩ := h3
      rw [Nat.mul_div_cancel_left _ (by decide : 0<3)]
      exact (hp.dvd_mul.mp hi).resolve_left (fun h => by have := Nat.le_of_dvd (by decide : 0<3) h; omega)
    · rfl
  · have comm : expand 3 (by decide) (expand p hp.ne_zero g) =
        expand p hp.ne_zero (expand 3 (by decide) g) := by
      rw [← expand_mul,← expand_mul]
      congr 2; omega
    simp only [h,map_add,map_mul,map_pow,expand_C,comm]


private def numZ : PS := (1+X)*(1+X^3)
private def denZ : PS := (1-X)*(1-X^3)
private def ratioZ : PS := numZ*invOfUnit denZ 1
private def ratioInvZ : PS := denZ*invOfUnit numZ 1
private theorem ratioZ_den : ratioZ*denZ=numZ := by
  rw [ratioZ,mul_assoc,invOfUnit_mul _ 1 (by simp [denZ])]
  simp
private theorem ratioInvZ_num : ratioInvZ*numZ=denZ := by
  rw [ratioInvZ,mul_assoc,invOfUnit_mul _ 1 (by simp [numZ])]
  simp
private theorem ratioZ_inv : ratioZ*ratioInvZ=1 := by
  rw [ratioInvZ,← mul_assoc,ratioZ_den,mul_invOfUnit _ 1 (by simp [numZ])]

private theorem map_ratioZ : PowerSeries.map (Int.castRingHom ℚ) ratioZ = ratio := by
  let φ := PowerSeries.map (Int.castRingHom ℚ)
  have h := congrArg φ ratioZ_den
  have eq : φ denZ = (1-X)*(1-X^3) := by simp [φ,denZ]
  have hn : φ numZ = (1+X)*(1+X^3) := by simp [φ,numZ]
  have hunit : (constantCoeff (φ denZ)) ≠ 0 := by simp [eq]
  have hi := PowerSeries.mul_inv_cancel (φ denZ) hunit
  change φ ratioZ = _
  rw [ratio,← hn,← eq,← h,map_mul,mul_assoc,hi,mul_one]

private theorem good_ratio (p : ℕ) (hp : p.Prime) (h5 : 5≤p) :
    Good p hp (ratioZ^p) ratioZ := by
  have ha : Good p hp ((1+X : PS)^p) (1+X) := by
    simpa using good_linear p hp 1 (by simp)
  have hb : Good p hp ((1-X : PS)^p) (1-X) := by
    simpa [sub_eq_add_neg] using good_linear p hp (-1) ((hp.odd_of_ne_two (by omega)).neg_one_pow)
  have hA : Good p hp (numZ^p) numZ := by
    simpa [numZ,mul_pow] using good_mul ha (good_expand_three h5 ha)
  have hB : Good p hp (denZ^p) denZ := by
    simpa [denZ,mul_pow] using good_mul hb (good_expand_three h5 hb)
  have hd : denZ*invOfUnit denZ 1=1 := mul_invOfUnit _ 1 (by simp [denZ])
  have hInv := good_inverse hB (h := (invOfUnit denZ 1)^p) (k := invOfUnit denZ 1)
    (by rw [← mul_pow,hd,one_pow]) hd
  simpa [ratioZ,mul_pow] using good_mul hA hInv

private theorem frobenius_quot (p : ℕ) (hp : p.Prime) (h5 : 5≤p) :
    ∃ B : PS, ratioZ^p*expand p hp.ne_zero ratioInvZ=1+C (p:ℤ)*B := by
  obtain ⟨u,v,_,h⟩ := good_ratio p hp h5
  refine ⟨(u+C (p:ℤ)*v)*expand p hp.ne_zero ratioInvZ,?_⟩
  have hi : expand p hp.ne_zero ratioZ * expand p hp.ne_zero ratioInvZ = 1 := by
    rw [← map_mul,ratioZ_inv,map_one]
  rw [h]
  linear_combination (norm := ring_nf) hi

private theorem general_supercongruence (n p : ℕ) (hp : p.Prime) (h5 : 5≤p) :
    ∃ z : ℤ, a (n*p)-a n=(p:ℚ)^2*z := by
  obtain ⟨u,v,hu,h⟩ := good_pow (good_ratio p hp h5) n
  have he := congrArg (coeff (p*n)) h
  have hz := hu _ (dvd_mul_right p n)
  simp only [map_add,coeff_expand_mul,coeff_C_mul,← map_pow (C : ℤ →+* PS),hz,mul_zero,add_zero] at he
  refine ⟨coeff (p*n) v,?_⟩
  have hq : ∀ k, a k = ((coeff k (ratioZ^k):ℤ):ℚ) := by
    intro k
    rw [a,← map_ratioZ,← map_pow,PowerSeries.coeff_map]
    rfl
  rw [hq,hq,Nat.mul_comm n p,pow_mul]
  exact_mod_cast (show coeff (p*n) ((ratioZ^p)^n) - coeff n (ratioZ^n) =
            (p:ℤ)^2*coeff (p*n) v by linarith only [he])


/-- A reciprocal Frobenius defect has cubic divisibility in an odd prime degree
where the first logarithmic derivative vanishes. -/
theorem cubic_defect {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (D B W : PowerSeries ℤ)
    (form : D = 1 + C (p:ℤ)*B) (recip : rescale (-1:ℤ) D*D=1)
    (der : derivative ℤ D = D*C (p:ℤ)*W) (zero : coeff (p-1) W=0) :
    (p:ℤ)^3 ∣ coeff p D := by
  let P : PowerSeries ℤ := C (p:ℤ)
  let T := P*B
  let A := rescale (-1:ℤ) B
  let U := P*A
  have hP : rescale (-1:ℤ) P = P := by
    change rescale (-1:ℤ) (C (p:ℤ)) = _
    rw [map_natCast, map_natCast]
    rfl
  have hT : rescale (-1:ℤ) T = U := by change rescale _ (P*B) = P*A; rw [map_mul,hP]
  change D=1+T at form
  rw [form, map_add, map_one, hT] at recip
  have hsq : T^2-rescale (-1:ℤ) (T^2) =
      C ((p:ℤ)^3)*((A-B)*A*B) := by
    rw [map_pow,hT,map_pow]
    change (P*B)^2-(P*A)^2=P^3*((A-B)*A*B)
    change (1+P*A)*(1+P*B)=1 at recip
    linear_combination (P*B-P*A)*recip
  have qs := congrArg (coeff p) hsq
  simp only [map_sub,coeff_rescale, (hp.odd_of_ne_two (by omega)).neg_one_pow,
    neg_one_mul, sub_neg_eq_add, coeff_C_mul] at qs
  let Y := C (6:ℤ)*T - C (3:ℤ)*T^2 + C (2:ℤ)*T^3
  have dt : derivative ℤ T = (1+T)*P*W := by
    rw [form,map_add,derivative_one,zero_add] at der
    exact der
  have dy : derivative ℤ Y = C (6:ℤ)*(P*W) + C ((p:ℤ)^4)*(C (6:ℤ)*(B^3*W)) := by
    dsimp only [Y]
    simp only [map_add, map_sub, Derivation.leibniz, derivative_C, smul_eq_mul,
      mul_zero, add_zero, derivative_pow, dt]
    norm_num only [Int.reduceNeg, Nat.reduceSub, Nat.cast_ofNat, pow_one,
      map_ofNat, map_pow]
    dsimp only [T,P]
    ring
  have qy := congrArg (coeff (p-1)) dy
  rw [coeff_derivative,show p-1+1=p by omega] at qy
  have castp : ((p-1:ℕ):ℤ)+1=p := by omega
  have right : coeff (p-1) (C (6:ℤ)*(P*W) + C ((p:ℤ)^4)*(C (6:ℤ)*(B^3*W))) =
      (p:ℤ)^4*coeff (p-1) (C (6:ℤ)*(B^3*W)) := by
    simp only [P,map_add,coeff_C_mul,zero,mul_zero,zero_add]
  rw [castp,right] at qy
  have factor : coeff p Y=(p:ℤ)^3*coeff (p-1) (C (6:ℤ)*(B^3*W)) := by
    apply mul_right_cancel₀ (b:=(p:ℤ)) (by omega)
    linear_combination qy
  have qt : coeff p (T^3)=(p:ℤ)^3*coeff p (B^3) := by
    change coeff p ((C (p:ℤ)*B)^3)=_
    rw [mul_pow,←map_pow,coeff_C_mul]
  change coeff p (C (6:ℤ)*T-C (3:ℤ)*T^2+C (2:ℤ)*T^3)=_ at factor
  simp only [map_add,map_sub,coeff_C_mul] at factor
  have dd : (p:ℤ)^3 ∣ 12*coeff p T := by
    refine ⟨12*coeff (p-1) (B^3*W)+3*coeff p ((A-B)*A*B)-4*coeff p (B^3),?_⟩
    linear_combination 2*factor+3*qs-4*qt
  have hcop : IsCoprime (p:ℤ) 12 := by
    apply (Nat.Coprime.isCoprime (m:=p) (n:=12) ?_)
    rw [hp.coprime_iff_not_dvd, show (12:ℕ)=2^2*3 by decide]
    rintro h
    rcases hp.dvd_mul.mp h with h|h
    · exact (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2<p)) (hp.dvd_of_dvd_pow h)
    · exact (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 3<p)) h
  rw [form,map_add, coeff_one,if_neg (by omega : p ≠ 0),zero_add]
  exact hcop.pow_left.dvd_of_dvd_mul_left dd

private noncomputable def geomAt (k : ℕ) (hk : k ≠ 0) : PS := expand k hk (mk 1)

private theorem geomAt_inv (k : ℕ) (hk : k ≠ 0) :
    geomAt k hk * (1-X^k)=1 := by
  simpa only [geomAt,map_mul,map_sub,map_one,expand_X] using
    congrArg (expand k hk) (mk_one_mul_one_sub_eq_one ℤ)

private theorem geomAt_coeff (k : ℕ) (hk : k ≠ 0) (i : ℕ) :
    coeff i (geomAt k hk) = if k ∣ i then 1 else 0 := by
  simp only [geomAt,coeff_expand,coeff_mk,Pi.one_apply]

private noncomputable def logWeight : PS :=
  C (2:ℤ)*geomAt 2 (by decide) + C (6:ℤ)*(X^2*geomAt 6 (by decide))

private theorem weight_prime (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    coeff (p-1) logWeight = 2 := by
  have he : 2∣p-1 := by have := hp.odd_of_ne_two (by omega); obtain ⟨k,hk⟩ := this; omega
  have h3 : ¬3∣p := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h|h <;> omega
  have h6 : ¬6∣p-1-2 := by omega
  simp only [logWeight,map_add,coeff_C_mul,geomAt_coeff,if_pos he,
    coeff_X_pow_mul',if_pos (show 2≤p-1 by omega),if_neg h6]
  norm_num

private theorem weight_zero : coeff 0 logWeight = 2 := by
  simp only [logWeight,map_add,coeff_C_mul,geomAt_coeff,coeff_X_pow_mul']
  norm_num

private theorem ratioZ_der : derivative ℤ ratioZ = ratioZ*logWeight := by
  have drel := congrArg (derivative ℤ) ratioZ_den
  simp only [Derivation.leibniz,smul_eq_mul] at drel
  have poly : derivative ℤ numZ*denZ - numZ*derivative ℤ denZ = numZ*denZ*logWeight := by
    simp only [numZ,denZ,logWeight,Derivation.leibniz,map_add,map_sub,derivative_one,
      derivative_X,derivative_pow,smul_eq_mul]
    norm_num only [Nat.reduceSub, Nat.cast_ofNat, map_ofNat]
    linear_combination -2*(1-X^6)*geomAt_inv 2 (by decide) -
      6*X^2*(1-X^2)*geomAt_inv 6 (by decide)
  have hn : denZ ≠ 0 := by
    intro z
    have h := congrArg constantCoeff z
    simp [denZ] at h
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (derivative ℤ ratioZ-ratioZ*logWeight)*denZ^2 = 0 from ?_)).resolve_right (pow_ne_zero 2 hn)
  linear_combination denZ*drel + poly - (derivative ℤ denZ + denZ*logWeight)*ratioZ_den

private theorem ratioInvZ_der : derivative ℤ ratioInvZ = -ratioInvZ*logWeight := by
  have d := congrArg (derivative ℤ) ratioZ_inv
  simp only [Derivation.leibniz,smul_eq_mul,derivative_one,ratioZ_der] at d
  linear_combination ratioInvZ*d - (derivative ℤ ratioInvZ + ratioInvZ*logWeight)*ratioZ_inv

private theorem expand_der {p : ℕ} (h : p ≠ 0) (g : PS) :
    derivative ℤ (expand p h g) = expand p h (derivative ℤ g)*C (p:ℤ)*X^(p-1) := by
  have hs : HasSubst ((X:PS)^p) := by
    apply HasSubst.of_constantCoeff_zero
    change PowerSeries.constantCoeff ((X:PS)^p)=0
    rw [map_pow,PowerSeries.constantCoeff_X,zero_pow h]
  rw [expand_apply,derivative_subst hs,←expand_apply,derivative_pow,derivative_X,mul_one,
    map_natCast]
  · ring
  · exact h

private theorem defect_der (p : ℕ) (hp : p.Prime) :
    derivative ℤ (ratioZ^p*expand p hp.ne_zero ratioInvZ) =
      (ratioZ^p*expand p hp.ne_zero ratioInvZ)*C (p:ℤ)*
        (logWeight - X^(p-1)*expand p hp.ne_zero logWeight) := by
  have one : 1≤p := hp.one_lt.le
  have e : ratioZ^(p-1)*ratioZ = ratioZ^p := by rw [←pow_succ]; congr 1; omega
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,derivative_pow,ratioZ_der,
    expand_der,ratioInvZ_der,map_mul,map_neg,map_natCast]
  linear_combination (p:PS)*expand p hp.ne_zero ratioInvZ*logWeight*e

private theorem weight_difference_zero (p : ℕ) (hp : p.Prime) (h5 : 5≤p) :
    coeff (p-1) (logWeight-X^(p-1)*expand p hp.ne_zero logWeight)=0 := by
  simp [coeff_X_pow_mul',weight_prime p hp h5,weight_zero,coeff_expand]

private theorem flip_ratio : rescale (-1:ℤ) ratioZ = ratioInvZ := by
  have h := congrArg (rescale (-1:ℤ)) ratioZ_den
  have hn : rescale (-1:ℤ) numZ = denZ := by
    simp only [numZ,denZ,map_mul,map_add,map_pow,map_one,rescale_neg_one_X]; ring
  have hd : rescale (-1:ℤ) denZ = numZ := by
    simp only [numZ,denZ,map_mul,map_sub,map_pow,map_one,rescale_neg_one_X]; ring
  rw [map_mul,hd,hn,←ratioInvZ_num] at h
  apply mul_right_cancel₀ (b:=numZ) _ h
  intro z
  have h := congrArg constantCoeff z
  simp [numZ] at h

private theorem flip_expand {p : ℕ} (hp : p.Prime) (odd : Odd p) (f : PS) :
    rescale (-1:ℤ) (expand p hp.ne_zero f) = expand p hp.ne_zero (rescale (-1:ℤ) f) := by
  ext i
  rw [coeff_rescale,coeff_expand,coeff_expand]
  split_ifs with h
  · obtain ⟨k,rfl⟩ := h
    simp [pow_mul,odd.neg_one_pow,coeff_rescale,hp.pos]
  · simp

private theorem prime_defect (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    (p:ℤ)^3 ∣ coeff p (ratioZ^p*expand p hp.ne_zero ratioInvZ) := by
  obtain ⟨B,form⟩ := frobenius_quot p hp h5
  have flipInv : rescale (-1:ℤ) ratioInvZ = ratioZ := by
    rw [←flip_ratio,rescale_rescale]
    simp
  apply cubic_defect hp h5 _ B (logWeight-X^(p-1)*expand p hp.ne_zero logWeight) form
  · rw [map_mul,map_pow,flip_ratio,flip_expand hp (hp.odd_of_ne_two (by omega)),flipInv]
    calc _ = (ratioZ*ratioInvZ)^p * (expand p hp.ne_zero (ratioZ*ratioInvZ)) := by rw [map_mul,mul_pow]; ring
         _ = _ := by simp [ratioZ_inv]
  · exact defect_der p hp
  · exact weight_difference_zero p hp h5
private theorem ratioZ_zero : constantCoeff ratioZ=1 := by
  have h := congrArg constantCoeff ratioZ_den
  simpa [denZ,numZ] using h
private theorem ratioInvZ_zero : constantCoeff ratioInvZ=1 := by
  have h := congrArg constantCoeff ratioZ_inv
  simpa [ratioZ_zero] using h
private theorem ratioZ_one : coeff 1 ratioZ=2 := by
  have h := congrArg (coeff 1) ratioZ_den
  norm_num [numZ,denZ,coeff_one_mul,ratioZ_zero,coeff_one,coeff_X_pow] at h
  linarith

private theorem coeff_prime_expand_prod (p : ℕ) (hp : p.Prime) (f g : PS) :
    coeff p (expand p hp.ne_zero f*g) = constantCoeff f * coeff p g + coeff 1 f * constantCoeff g := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (expand p hp.ne_zero f) * coeff j g),Finset.sum_range_succ]
  have e : (∑ i ∈ Finset.range p, coeff i (expand p hp.ne_zero f) * coeff (p-i) g) =
      constantCoeff f*coeff p g := by
    rw [Finset.sum_eq_single 0]
    · simp [coeff_zero_eq_constantCoeff]
    · intro i hi hn
      rw [coeff_expand_of_not_dvd,zero_mul]
      intro hd
      exact (not_le_of_gt (Finset.mem_range.mp hi)) (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd)
    · simp [hp.pos]
  rw [e]
  simp [coeff_expand,Nat.div_self hp.pos,coeff_zero_eq_constantCoeff]

private theorem prime_endpoint (p : ℕ) (hp : p.Prime)
    (hd : (p:ℤ)^3 ∣ coeff p (ratioZ^p*expand p hp.ne_zero ratioInvZ)) :
    ∃ z : ℤ, a p-2=(p:ℚ)^3*z := by
  let D := ratioZ^p*expand p hp.ne_zero ratioInvZ
  have hD : expand p hp.ne_zero ratioZ * D = ratioZ^p := by
    have hi : expand p hp.ne_zero ratioZ * expand p hp.ne_zero ratioInvZ = 1 := by
      rw [← map_mul,ratioZ_inv,map_one]
    dsimp [D]
    linear_combination (norm := ring_nf) ratioZ^p*hi
  have h0 : constantCoeff D=1 := by simp [D,ratioZ_zero,ratioInvZ_zero]
  have hc := coeff_prime_expand_prod p hp ratioZ D
  rw [hD,ratioZ_one,ratioZ_zero,h0] at hc
  obtain ⟨z,hz⟩ := hd
  change coeff p D = _ at hz
  refine ⟨z,?_⟩
  rw [a,← map_ratioZ,← map_pow,PowerSeries.coeff_map]
  change ((coeff p (ratioZ^p) : ℤ) : ℚ)-2=(p:ℚ)^3*(z:ℚ)
  exact_mod_cast (show coeff p (ratioZ^p)-2=(p:ℤ)^3*z by linarith only [hc,hz])



theorem finish : type_of% @OMA.S_oeis_a362408.main :=
  ⟨fun p hp h5 => prime_endpoint p hp (prime_defect p hp h5),
   fun n p _ hp h5 => general_supercongruence n p hp h5⟩
end
end OMA.A362408
theorem OMA.solution : type_of% @OMA.S_oeis_a362408.main := OMA.A362408.finish
