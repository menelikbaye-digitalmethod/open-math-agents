import OMAStatements.S_oeis_a156769

/- Conjecture: Johannes W. Meijer (OEIS A156769, 2009); A089170 formula: C. Ronaldo.
   Formal statement: Sudharsan Rajendiran, open-math-agents #58569. -/
open OMA.S_oeis_a156769
open PowerSeries
namespace A156769Work
private theorem gen :
    (bernoulliPowerSeries ℚ - rescale (2 : ℚ) (bernoulliPowerSeries ℚ)) * (exp ℚ + 1) = X := by
  let E := exp ℚ
  let B := bernoulliPowerSeries ℚ
  let D := rescale (2 : ℚ) B
  have h : B * (E - 1) = X := bernoulliPowerSeries_mul_exp_sub_one ℚ
  have h' := congrArg (rescale (2 : ℚ)) h
  have hh : D * (E^2 - 1) = 2 * X := by
    have he := exp_pow_eq_rescale_exp (A := ℚ) 2
    norm_num at he
    simpa [D, E, he, show (C (2 : ℚ) : ℚ⟦X⟧) = 2 by exact map_ofNat C 2] using h'
  have ne : E - 1 ≠ 0 := by
    intro hz
    have := congrArg (coeff 1) hz
    norm_num [E,coeff_exp] at this
  change (B-D)*(E+1) = X
  apply mul_right_cancel₀ ne
  linear_combination (E+1)*h - hh
private noncomputable def G : ℚ⟦X⟧ := bernoulliPowerSeries ℚ - rescale (2 : ℚ) (bernoulliPowerSeries ℚ)
private noncomputable def T : ℚ⟦X⟧ := mk fun n => coeff (n+1) G
private theorem TG : X * T = G := by
  have h := eq_X_mul_shift_add_const G
  have hz : constantCoeff G = 0 := by rw [← coeff_zero_eq_constantCoeff_apply]; simp only [G,map_sub,coeff_rescale,pow_zero,one_mul,sub_self]
  simpa [T,hz] using h.symm
private theorem invT : T * (exp ℚ + 1) = 1 := by
  apply mul_left_cancel₀ (X_ne_zero (R := ℚ))
  simpa [← mul_assoc,TG,G] using gen
private theorem derT : derivative ℚ T = T^2 - T := by
  have h := congrArg (derivative ℚ) invT
  simp only [derivative_one, Derivation.leibniz, map_add, derivative_exp, smul_eq_mul, add_zero] at h
  linear_combination T*h + (-T - derivative ℚ T)*invT
private theorem halfT : constantCoeff T = 1/2 := by
  have h := congrArg constantCoeff invT
  simp at h
  linarith
private theorem dit (k : ℕ) : (derivative ℚ)^[k] T ∈ Subring.closure ({T} : Set ℚ⟦X⟧) := by
  let S := Subring.closure ({T} : Set ℚ⟦X⟧)
  have hT : T ∈ S := Subring.subset_closure (by simp)
  induction k with
  | zero => exact hT
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    generalize (derivative ℚ)^[k] T = x at ih ⊢
    induction ih using Subring.closure_induction with
    | mem x hx => obtain rfl := Set.mem_singleton_iff.mp hx; exact derT ▸ S.sub_mem (S.pow_mem hT 2) hT
    | zero => simp
    | one => simp
    | add x y hx hy dx dy => simpa only [map_add] using S.add_mem dx dy
    | neg x hx dx => simpa only [map_neg] using S.neg_mem dx
    | mul x y hx hy dx dy => simpa [Derivation.leibniz, smul_eq_mul] using S.add_mem (S.mul_mem hx dy) (S.mul_mem hy dx)
private def dyad : Subring ℚ where
  carrier := {q | ∃ k : ℕ, q.den ∣ 2^k}
  zero_mem' := ⟨0, by decide⟩
  one_mem' := ⟨0, by decide⟩
  neg_mem' := by rintro x ⟨k,h⟩; exact ⟨k, by simpa using h⟩
  add_mem' := by
    rintro x y ⟨i,hi⟩ ⟨j,hj⟩
    exact ⟨i+j, pow_add (2:ℕ) i j ▸ (Rat.add_den_dvd x y).trans (Nat.mul_dvd_mul hi hj)⟩
  mul_mem' := by
    rintro x y ⟨i,hi⟩ ⟨j,hj⟩
    exact ⟨i+j, pow_add (2:ℕ) i j ▸ (Rat.mul_den_dvd x y).trans (Nat.mul_dvd_mul hi hj)⟩
private theorem coeffT (k : ℕ) : (k.factorial : ℚ) * coeff k T ∈ dyad := by
  rw [← constantCoeff_iterate_derivative]
  apply (show Subring.closure {T} ≤ dyad.comap constantCoeff from ?_) (dit k)
  apply Subring.closure_le.mpr
  intro x hx
  obtain rfl := Set.mem_singleton_iff.mp hx
  change constantCoeff T ∈ dyad
  rw [halfT]
  exact ⟨1, by decide +kernel⟩
private theorem dyadB (n : ℕ) (hn : 0 < n) : ((4:ℚ)^n-1)*bernoulli (2*n)/n ∈ dyad := by
  obtain ⟨k,hk⟩ : ∃ k, 2*n = k+1 := ⟨2*n-1, by omega⟩
  have h := coeffT k
  simp only [T,coeff_mk,G,map_sub,coeff_rescale,bernoulliPowerSeries,coeff_mk, Algebra.algebraMap_self_apply] at h
  have h2 : (2:ℚ)^(k+1) = 4^n := by rw [← hk, pow_mul]; norm_num
  have hf : (k.factorial : ℚ) ≠ 0 := by positivity
  have hn' : (n:ℚ) ≠ 0 := by positivity
  have he : (2:ℚ)*n = k+1 := by exact_mod_cast hk
  convert dyad.mul_mem (show (-2:ℚ) ∈ dyad from dyad.neg_mem (show (2:ℚ) ∈ dyad from ⟨0, by decide +kernel⟩)) h using 1
  push_cast
  rw [h2, Nat.factorial_succ, ← hk]
  push_cast
  field_simp
  ring
open Finset in
private theorem valB (n : ℕ) (hn : 0 < n) : padicValRat 2 (bernoulli (2*n)) = -1 := by
  let S := (range (2*n+2)).filter fun q => q.Prime ∧ q-1 ∣ 2*n
  have h₂ : 2 ∈ S := by simp [S, Nat.prime_two]; omega
  obtain ⟨z,hz⟩ := Bernoulli.vonStaudt_clausen n
  change (z:ℚ) = bernoulli (2*n) + ∑ q ∈ S, (1:ℚ)/q at hz
  rw [← add_sum_erase S _ h₂] at hz
  let r : ℚ := z - ∑ q ∈ S.erase 2, (1:ℚ)/q
  have hr : r.den.Coprime 2 := by
    apply Nat.Coprime.of_dvd_left (Rat.sub_den_dvd ..)
    rw [Rat.den_intCast, one_mul]
    apply Nat.Coprime.of_dvd_left (Rat.den_sum_dvd_prod_den ..)
    apply Nat.Coprime.prod_left
    intro q hq
    obtain ⟨hne, hmem⟩ := mem_erase.mp hq
    have hp := (mem_filter.mp hmem).2.1
    simpa [hp.ne_zero] using (Nat.coprime_primes hp Nat.prime_two).mpr hne
  have vr : 0 ≤ padicValRat 2 r := by
    rw [padicValRat_def, padicValNat.eq_zero_of_not_dvd ((Nat.prime_two.coprime_iff_not_dvd).mp hr.symm)]
    simp
  have eq : bernoulli (2*n) = -(1/2:ℚ) + r := by dsimp [r]; push_cast at hz; linarith
  have vh : padicValRat 2 (-(1/2):ℚ) = -1 := by decide +kernel
  rw [eq]
  by_cases hr0 : r = 0
  · simpa [hr0] using vh
  have hne : -(1/2:ℚ) + r ≠ 0 := by
    intro h
    have hr' : r = -(-(1/2):ℚ) := by linarith
    rw [hr',padicValRat.neg,vh] at vr
    omega
  rw [padicValRat.add_eq_of_lt hne (by norm_num) hr0 (by omega), vh]
private def xB (n : ℕ) : ℚ := ((4:ℚ)^n-1)*bernoulli (2*n)/n
private theorem valX (n : ℕ) (hn : 0 < n) : padicValRat 2 (xB n) = -1 - padicValNat 2 n := by
  have hB := valB n hn
  have hb : bernoulli (2*n) ≠ 0 := by intro h; simp [h] at hB
  have h4 : 1 < (4:ℕ)^n := one_lt_pow₀ (by decide) hn.ne'
  have eq : (4:ℚ)^n-1 = ((4^n-1:ℕ):ℚ) := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
  have ho : ¬2 ∣ 4^n-1 := by obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; rw [pow_succ]; omega
  have hs : (4:ℚ)^n-1 ≠ 0 := by rw [eq]; exact_mod_cast (show 4^n-1 ≠ 0 by omega)
  rw [xB,padicValRat.div (mul_ne_zero hs hb) (by positivity),padicValRat.mul hs hb,eq,padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd ho,hB,padicValRat.of_nat]; simp
private theorem xform (n : ℕ) (hn : 0 < n) : (xB n).den = 2^(1+padicValNat 2 n) ∧ ¬2 ∣ (xB n).num.natAbs := by
  obtain ⟨k,hk⟩ := dyadB n hn
  obtain ⟨j,hjk,hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hk
  change (xB n).den = 2^j at hj
  have hv := valX n hn
  rw [padicValRat_def,hj,padicValNat.prime_pow] at hv
  have hj0 : j ≠ 0 := by intro e; simp [e] at hv; omega
  have hd : 2 ∣ (xB n).den := hj ▸ dvd_pow_self 2 hj0
  have ho := (Nat.prime_two.not_dvd_one)
  have hnum : ¬2 ∣ (xB n).num.natAbs := fun h => ho ((xB n).reduced ▸ Nat.dvd_gcd h hd)
  change (padicValNat 2 (xB n).num.natAbs : ℤ) - j = _ at hv
  rw [padicValNat.eq_zero_of_not_dvd hnum] at hv
  exact ⟨by rw [hj]; congr 1; omega,hnum⟩
private theorem den_scaled (z : ℚ) (k : ℕ) (hz : ¬ 2 ∣ z.den) : ((2:ℚ)^k*z).den = z.den := by
  have h : ((2:ℤ)^k*z.num).natAbs.Coprime (z.den:ℤ).natAbs := by
    simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]; exact ((Nat.prime_two.coprime_iff_not_dvd.mpr hz).pow_left k).mul_left z.reduced
  have he : (2:ℚ)^k*z = (((2:ℤ)^k*z.num:ℤ):ℚ)/(z.den:ℤ) := by push_cast; rw [mul_div_assoc,Rat.num_div_den]
  rw [he]; exact_mod_cast Rat.den_div_eq_of_coprime (by exact_mod_cast z.pos) h
private theorem num_scaled (z : ℚ) (k : ℕ) (hz : ¬ 2 ∣ z.num.natAbs) : (z/(2:ℚ)^k).num = z.num := by
  have h : z.num.natAbs.Coprime ((z.den:ℤ)*2^k).natAbs := by
    simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]; exact z.reduced.mul_right ((Nat.prime_two.coprime_iff_not_dvd.mpr hz).symm.pow_right k)
  have he : z/(2:ℚ)^k = (z.num:ℚ)/(((z.den:ℤ)*2^k:ℤ):ℚ) := by push_cast; rw [← div_div,Rat.num_div_den]
  rw [he]; apply Rat.num_div_eq_of_coprime _ h; positivity
private theorem root (n : ℕ) (hn : 1 ≤ n) : (a n : ℚ) = (A036279 n : ℚ) * c n := by
  let F := (2*n-1).factorial
  obtain ⟨f,o,ho,hF⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.factorial_ne_zero (2*n-1))
  change F = 2^f*o at hF
  have ho2 : ¬ 2 ∣ o := fun h => ho.not_two_dvd_nat h
  have ho0 : o ≠ 0 := by intro h; simp [h] at ho
  have hfF : padicValNat 2 F = f := by rw [hF,padicValNat.mul (by positivity) ho0,padicValNat.prime_pow,padicValNat.eq_zero_of_not_dvd ho2,add_zero]
  have hf : f ≤ 2*n-2 := by have h := padicValNat_factorial_lt_of_ne_zero (p:=2) (n:=2*n-1) (by omega); change padicValNat 2 F < _ at h; omega
  have hfac : (2*n).factorial = (2*n)*F := by rw [show 2*n = (2*n-1)+1 by omega] at ⊢; simp [Nat.factorial_succ,F]
  let e := (1 + padicValNat 2 n) + 1 + f
  have he : e ≤ 2*n := by
    have h := padicValNat_factorial_lt_of_ne_zero (p:=2) (n:=2*n) (by omega)
    rw [hfac,padicValNat.mul (by positivity) (Nat.factorial_ne_zero _),padicValNat.mul (by decide) (by omega),hfF] at h
    norm_num [padicValNat_self] at h
    dsimp [e]; omega
  let x := xB n
  have ⟨hd,hu⟩ := xform n hn
  let z : ℚ := x.num/o
  obtain ⟨d,hdn,hdd⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den x.num (d := (o:ℤ)) (by exact_mod_cast ho0)
  change x.num = d*z.num at hdn
  change (o:ℤ) = d*z.den at hdd
  have hz1 : ¬2 ∣ z.den := by intro h; apply ho2; exact_mod_cast (hdd ▸ dvd_mul_of_dvd_right (show (2:ℤ) ∣ (z.den:ℤ) by exact_mod_cast h) d)
  have hz2 : ¬2 ∣ z.num.natAbs := by intro h; apply hu; change 2 ∣ x.num.natAbs; rw [hdn,Int.natAbs_mul]; exact dvd_mul_of_dvd_right h _
  have hFc : (F:ℚ) = 2^f*o := by exact_mod_cast hF
  have hfo : (o:ℚ) ≠ 0 := by exact_mod_cast ho0
  have hap : (2:ℚ)^(2*n-2)/F = 2^(2*n-2-f)*(1/(o:ℚ)) := by rw [hFc]; nth_rw 1 [← Nat.sub_add_cancel hf]; rw [pow_add]; field_simp
  have hdeno : (1/(o:ℚ)).den = o := by simp [ho0]
  have ha : a n = o := by change ((2:ℚ)^(2*n-2)/F).den = o; rw [hap,den_scaled _ _ (by simpa only [hdeno] using ho2),hdeno]
  let y : ℚ := ((4:ℚ)^n-1)*bernoulli (2*n)/(2*n).factorial
  have hnq : (n:ℚ) ≠ 0 := by positivity
  have hy : y = x/(2*F) := by dsimp [y,x,xB]; rw [hfac]; push_cast; ring
  have hx : x = (x.num:ℚ)/2^(1+padicValNat 2 n) := by
    have h : (x.den:ℚ) = 2^(1+padicValNat 2 n) := by exact_mod_cast hd
    rw [← h]; exact x.num_div_den.symm
  have hyz : y = z/2^e := by rw [hy,hx,hFc]; dsimp [z,e]; rw [pow_add,pow_add]; ring
  have hpow : (2:ℚ)^(2*n) = 4^n := by rw [pow_mul]; norm_num
  have hA : A036279 n = z.den := by
    have heq : (2:ℚ)^(2*n)*y = 2^(2*n-e)*z := by rw [hyz]; nth_rw 1 [← Nat.sub_add_cancel he]; rw [pow_add]; field_simp
    unfold A036279
    rw [show (-1:ℚ)^(n-1)*2^(2*n)*(2^(2*n)-1)*bernoulli (2*n)/(2*n).factorial = (-1:ℚ)^(n-1)*(2^(2*n)*y) by dsimp [y]; rw [hpow]; ring,heq]
    rcases neg_one_pow_eq_or ℚ (n-1) with h | h <;> simp [h,den_scaled _ _ hz1]
  have hzn : (z.num:ℚ) ≠ 0 := by
    intro h
    have hh : z.num = 0 := by exact_mod_cast h
    simp [hh] at hz2
  change (a n:ℚ) = (A036279 n:ℚ)*((x.num:ℚ)/(y.num:ℚ))
  rw [ha,hA,hyz,num_scaled _ _ hz2,hdn]; push_cast; field_simp; exact_mod_cast hdd.trans (mul_comm ..)

end A156769Work

theorem OMA.solution : type_of% @OMA.S_oeis_a156769.main := A156769Work.root
