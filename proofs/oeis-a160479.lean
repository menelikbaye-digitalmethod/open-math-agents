import OMAStatements.S_oeis_a160479

namespace OMA.S_oeis_a160479
noncomputable section

def denLCM (b : Bool) : ℕ → ℕ
  | 0 => 1
  | n+1 => (denLCM b n).lcm (divided b (n+1)).den

theorem denLCM_pos (b : Bool) (n : ℕ) : 0 < denLCM b n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.lcm_pos ih (divided b _).den_pos

theorem denLCM_dvd {b : Bool} {n d : ℕ} :
    denLCM b n ∣ d ↔ ∀ i<n, (divided b (i+1)).den ∣ d := by
  induction n with
  | zero => simp [denLCM]
  | succ n ih =>
    rw [denLCM,Nat.lcm_dvd_iff,ih]
    exact ⟨fun ⟨h,e⟩ i hi => if hr : i=n then hr ▸ e else h i (by omega),
      fun h => ⟨fun i hi => h i (by omega),h n (by omega)⟩⟩

def clears (d : ℕ) (x : ℚ) : Prop := ∃ k : ℤ, (d:ℚ)*x=k

theorem clears_iff (d : ℕ) (x : ℚ) : clears d x ↔ x.den ∣ d := by
  constructor
  · rintro ⟨k,h⟩
    by_cases e : d=0
    · simp [e]
    have eq : x=(k:ℚ)/d := (eq_div_iff (by exact_mod_cast e)).mpr (by simpa [mul_comm] using h)
    have ee : x=Rat.divInt k (d:ℤ) := by simpa only [Rat.divInt_eq_div,Int.cast_natCast] using eq
    rw [ee]; exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)
  · rintro ⟨k,hk⟩
    refine ⟨k*x.num,?_⟩
    rw [hk]; push_cast
    have e := (div_eq_iff (by exact_mod_cast x.den_ne_zero)).mp (Rat.num_div_den x)
    rw [e]; ring

theorem clear_weight {d : ℕ} {x : ℚ} (a : ℤ) (h : clears d x) : clears d ((a:ℚ)*x) := by
  obtain ⟨k,hk⟩ := h
  exact ⟨a*k,by push_cast; rw [←hk]; ring⟩

theorem clear_add {d : ℕ} {x y : ℚ} (h : clears d x) (h' : clears d y) : clears d (x+y) := by
  obtain ⟨i,hi⟩ := h; obtain ⟨j,hj⟩ := h'
  exact ⟨i+j,by push_cast; rw [mul_add,hi,hj]⟩

theorem clear_sub {d : ℕ} {x y : ℚ} (h : clears d x) (h' : clears d y) : clears d (x-y) := by
  obtain ⟨i,hi⟩ := h; obtain ⟨j,hj⟩ := h'
  exact ⟨i-j,by push_cast; rw [mul_sub,hi,hj]⟩

theorem clear_sum {d n : ℕ} {f : ℕ → ℚ} (h : ∀ i<n, clears d (f i)) :
    clears d (∑ i ∈ Finset.range n, f i) := by
  induction n with
  | zero => simpa [clears] using (show ∃ k : ℤ, (0:ℚ)=k from ⟨0,rfl⟩)
  | succ n ih => rw [Finset.sum_range_succ]; exact clear_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem transform_step (b : Bool) (n d : ℕ) (h : denLCM b n ∣ d) :
    clears d (transform b (n+1)) ↔ clears d (divided b (n+1)) := by
  let a := signedWeight b (n+1) (n+1)
  let x := divided b (n+1)
  let s := ∑ i ∈ Finset.range n, (signedWeight b (n+1) (i+1):ℚ)*divided b (i+1)
  have cs : clears d s := clear_sum (fun i hi =>
    clear_weight _ ((clears_iff ..).mpr (denLCM_dvd.mp h i hi)))
  have c0 (b : Bool) (k : ℕ) : cfn b k 0=1 := by cases k <;> rfl
  have unit : (a:ℚ)*(a:ℚ)=1 := by
    change ((signedWeight b (n+1) (n+1):ℤ):ℚ)*_=_
    cases b <;> simp [a,signedWeight,c0,←pow_add,←two_mul, pow_mul]
  have ht : transform b (n+1)=s+(a:ℚ)*x := Finset.sum_range_succ ..
  rw [ht]
  constructor
  · intro t
    have c := clear_weight a (clear_sub t cs)
    convert c using 1
    dsimp only [x]; rw [add_sub_cancel_left,←mul_assoc,unit,one_mul]
  · intro t; exact clear_add cs (clear_weight a t)

end
end OMA.S_oeis_a160479

namespace OMA.S_oeis_a160479
noncomputable section

def rDiv (a b : ℚ) : Prop := ∃ k : ℕ, b=a*k

theorem rdiv_refl (a : ℚ) : rDiv a a := ⟨1,by simp⟩

theorem rdiv_nat (a b : ℕ) : rDiv (a:ℚ) (b:ℚ) ↔ a∣b := by
  constructor <;> rintro ⟨k,h⟩ <;> exact ⟨k,by exact_mod_cast h⟩

theorem rdiv_scale {s : ℚ} (hs : s≠0) (x y : ℚ) :
    rDiv (s*x) (s*y) ↔ rDiv x y := by
  constructor <;> rintro ⟨k,h⟩
  · exact ⟨k,mul_left_cancel₀ hs (h.trans (mul_assoc ..))⟩
  · exact ⟨k,by rw [h,mul_assoc]⟩

theorem rdiv_lcm (a b : ℕ) (z : ℚ) : rDiv (a.lcm b : ℕ) z ↔ rDiv a z ∧ rDiv b z := by
  constructor
  · rintro ⟨k,rfl⟩
    have e : ((a.lcm b:ℕ):ℚ)*k = ((a.lcm b*k:ℕ):ℚ) := by simp
    rw [e,rdiv_nat,rdiv_nat]
    exact ⟨(Nat.dvd_lcm_left ..).trans (dvd_mul_right ..),(Nat.dvd_lcm_right ..).trans (dvd_mul_right ..)⟩
  · rintro ⟨⟨k,rfl⟩,h⟩
    have e : (a:ℚ)*k=((a*k:ℕ):ℚ) := by simp
    rw [e,rdiv_nat] at h ⊢
    exact Nat.lcm_dvd (dvd_mul_right ..) h

theorem rdiv_antisymm {a b : ℚ} (ha : 0<a) (hb : 0<b) (h : rDiv a b) (h' : rDiv b a) : a=b := by
  obtain ⟨k,hk⟩ := h; obtain ⟨j,hj⟩ := h'
  have hk₀ : 1≤k := by
    by_contra! e
    have hk0 : k=0 := by omega
    rw [hk0] at hk; simp at hk; linarith
  have hj₀ : 1≤j := by
    by_contra! e
    have hj0 : j=0 := by omega
    rw [hj0] at hj; simp at hj; linarith
  have hk₁ : (1:ℚ)≤k := by exact_mod_cast hk₀
  have hj₁ : (1:ℚ)≤j := by exact_mod_cast hj₀
  have ha' := mul_le_mul_of_nonneg_left hk₁ ha.le
  have hb' := mul_le_mul_of_nonneg_left hj₁ hb.le
  linarith

theorem qlcm_universal {x y : ℚ} (hx : 0≤x) (hy : 0≤y) (z : ℚ) :
    rDiv (qlcm x y) z ↔ rDiv x z ∧ rDiv y z := by
  let d : ℚ := x.den*y.den
  have hd : d≠0 := by dsimp [d]; positivity
  have ab (x : ℚ) (hx : 0≤x) : (x.num.natAbs:ℚ)=x*x.den := by
    have hn := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hx)
    calc
      _ = ((x.num:ℤ):ℚ) := by simpa only [Int.cast_natCast] using congrArg (fun t : ℤ => (t:ℚ)) hn
      _ = _ := (div_eq_iff (by exact_mod_cast x.den_ne_zero)).mp (Rat.num_div_den x)
  let A := x.num.natAbs*y.den
  let B := y.num.natAbs*x.den
  have xA : d*x=A := by simp only [d,A,Nat.cast_mul,ab x hx]; ring
  have yB : d*y=B := by simp only [d,B,Nat.cast_mul,ab y hy]; ring
  have lAB : d*qlcm x y=A.lcm B := by
    change d*((A.lcm B:ℕ)/d)=_
    field_simp
  rw [← rdiv_scale hd (qlcm x y) z,←rdiv_scale hd x z,←rdiv_scale hd y z,xA,yB,lAB,rdiv_lcm]

theorem qlcm_pos {x y : ℚ} (hx : 0<x) (hy : 0<y) : 0<qlcm x y := by
  have hp (x : ℚ) (h : 0<x) : 0<x.num.natAbs := Int.natAbs_pos.mpr
    (by have := Rat.num_pos.mpr h; omega)
  unfold qlcm
  have := Nat.lcm_pos (Nat.mul_pos (hp x hx) y.den_pos) (Nat.mul_pos (hp y hy) x.den_pos)
  positivity

end
end OMA.S_oeis_a160479

namespace OMA.S_oeis_a160479
noncomputable section

private theorem fac_pos (b : Bool) (n : ℕ) : 0<fac b n := by cases b <;> simp [fac] <;> positivity

def unitScale (b : Bool) (n : ℕ) : ℚ :=
  if b then ((2*n).factorial:ℚ)/2 else ((2*n+1).factorial:ℚ)/(2*4^n)

theorem scale_pos (b : Bool) (n : ℕ) : 0 < unitScale b n := by
  cases b <;> simp only [unitScale,Bool.false_eq_true,if_false,if_true] <;> positivity

def need (b : Bool) (n : ℕ) : ℚ := ((omegaDelta b n).den:ℚ)/fac b n

private theorem need_pos (b : Bool) (n : ℕ) : 0<need b n := by
  have := fac_pos b n; unfold need; positivity

private theorem need_spec (b : Bool) (n t : ℕ) :
    rDiv (need b n) t ↔ clears t (transform b n) := by
  have hf : (fac b n:ℚ)≠0 := by have := fac_pos b n; positivity
  let y := omegaDelta b n
  have eq : (t*fac b n:ℕ) = fac b n*t := Nat.mul_comm ..
  have rat : ((t*fac b n:ℕ):ℚ)*y=(t:ℚ)*transform b n := by
    dsimp [y,omegaDelta]; push_cast; field_simp
  rw [show clears t (transform b n) ↔ clears (t*fac b n) y by unfold clears; rw [rat]]
  rw [clears_iff,← rdiv_nat]
  rw [←rdiv_scale hf (need b n) t]
  have e : (fac b n:ℚ)*need b n=(y.den:ℚ) := by dsimp only [need,y]; field_simp
  rw [e,eq,Nat.cast_mul]

private theorem cumulative_join (b : Bool) (n : ℕ) :
    qlcm (unitScale b (n+1)*denLCM b n) (unitScale b (n+1)*need b (n+1))
      =unitScale b (n+1)*denLCM b (n+1) := by
  let s := unitScale b (n+1)
  let A := denLCM b n
  let L := denLCM b (n+1)
  let w := need b (n+1)
  have hs : 0<s := scale_pos ..; have ha : 0<A := denLCM_pos ..
  have hl : 0<L := denLCM_pos ..; have hw : 0<w := need_pos ..
  have cr (t : ℕ) (ht : A ∣ t) : rDiv w t ↔ (divided b (n+1)).den ∣ t :=
    (need_spec ..).trans ((transform_step b n t ht).trans (clears_iff ..))
  have liftQ (t : ℕ) : rDiv (s*↑A) (s*↑t) ↔ A∣t := (rdiv_scale hs.ne' ..).trans (rdiv_nat ..)
  have hA : A ∣ L := Nat.dvd_lcm_left ..
  have hB : (divided b (n+1)).den ∣ L := Nat.dvd_lcm_right ..
  change qlcm (s*A) (s*w)=s*L
  have uv := qlcm_universal (x:=s*A) (y:=s*w) (by positivity) (by positivity)
  apply rdiv_antisymm (qlcm_pos (by positivity) (by positivity)) (by positivity)
  · exact (uv _).mpr ⟨(liftQ _).mpr hA,(rdiv_scale hs.ne' ..).mpr ((cr L hA).mpr hB)⟩
  · let z := qlcm (s*A) (s*w)
    obtain ⟨⟨k,hk⟩,hz⟩ := (uv z).mp (rdiv_refl z)
    have he : z=s*((A*k:ℕ):ℚ) := by rw [hk,Nat.cast_mul,mul_assoc]
    change rDiv (s*L) z
    rw [he] at hz ⊢
    rw [rdiv_scale hs.ne',rdiv_nat]
    exact Nat.lcm_dvd (dvd_mul_right ..) ((cr _ (dvd_mul_right ..)).mp ((rdiv_scale hs.ne' ..).mp hz))

theorem b_scaled (b : Bool) (t : ℕ) : bTerm b (t+1)=unitScale b (t+1)*need b (t+1) := by
  cases b <;> simp only [bTerm,unitScale,need,fac,Bool.false_eq_true,if_false,if_true,
    one_mul, Nat.add_sub_cancel,
    show 2*(t+1)=(2*t+1)+1 by omega,Nat.factorial_succ (2*t+1),Nat.factorial_succ (2*t+1+1),
    Nat.cast_mul, Nat.cast_succ, Nat.cast_pow]
  all_goals
    have h : (0:ℚ)<(2*t+1).factorial := by exact_mod_cast Nat.factorial_pos _
    field_simp
    ring

private theorem scale_next (b : Bool) (n : ℕ) : unitScale b (n+1)*
    (if b then (2*(n:ℚ)+4)*(2*n+3) else (((n:ℚ)+2)*(2*n+5)/2))=unitScale b (n+2) := by
  cases b <;> simp only [unitScale,Bool.false_eq_true,if_true,if_false,
    show 2*(n+2)=(2*(n+1))+1+1 by omega,Nat.factorial_succ (2*(n+1)+1+1),
    Nat.factorial_succ (2*(n+1)+1),Nat.factorial_succ (2*(n+1)),
    Nat.cast_mul,Nat.cast_succ]
  all_goals ring

theorem c_scaled (b : Bool) (t : ℕ) : cTerm b (t+1)=unitScale b (t+1)*denLCM b (t+1) := by
  induction t with
  | zero =>
    cases b <;> norm_num [cTerm,bTerm,unitScale,denLCM,omegaDelta,transform,fac,signedWeight,cfn,
      divided,bernoulli_two,Nat.factorial]
  | succ t ih =>
    rw [show cTerm b (t+2)=_ from (cTerm.eq_3 ..),ih,show
      unitScale b (t+1)*denLCM b (t+1)*
        (if b then (2*(t:ℚ)+4)*(2*t+3) else (((t:ℚ)+2)*(2*t+5)/2))
          =unitScale b (t+2)*denLCM b (t+1) by rw [←scale_next]; ring,
      b_scaled b (t+1)]
    exact cumulative_join b (t+1)

theorem cm_den (b : Bool) (n : ℕ) (hn : 1≤n) :
    cm b n = (denLCM b n:ℚ)/12 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' hn
  cases b <;> simp only [cm,unitScale,Bool.false_eq_true,if_false,if_true,c_scaled,unitScale]
  all_goals
    field_simp
    ring

end
end OMA.S_oeis_a160479

namespace OMA.S_oeis_a160479
noncomputable section
open Finset

-- Mathlib formalizes von Staudt–Clausen following Richard Rado (1934),
-- https://doi.org/10.1112/jlms/s1-9.2.85.
-- The prime-divisibility lemma is adapted from romechenko's A068991 proof (Apache-2.0),
-- https://github.com/lefttosolve2/open-math-agents/pull/16269 .
private theorem prime_dvd_bernoulli_den {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hd : p-1 ∣ 2*n) : p ∣ (bernoulli (2*n)).den := by
  classical
  let S := (range (2*n+2)).filter (fun q : ℕ => q.Prime ∧ q-1 ∣ 2*n)
  have hpm : p ∈ S := by
    have hl := Nat.le_of_dvd (by omega : 0 < 2*n) hd
    have h2 := hp.two_le
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hp, hd⟩
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen n
  change (z:ℚ) = bernoulli (2*n) + ∑ q ∈ S, (1:ℚ)/q at hz
  have hs := Finset.sum_erase_add S (fun q : ℕ => (1:ℚ)/q) hpm
  let rest := ∑ q ∈ S.erase p, (1:ℚ)/q
  have heq : (1:ℚ)/p = (z:ℚ) - (bernoulli (2*n) + rest) := by
    change rest + (1:ℚ)/p = _ at hs
    linarith
  by_contra hbad
  have hBC : (bernoulli (2*n)).den.Coprime p :=
    ((hp.coprime_iff_not_dvd).mpr hbad).symm
  have hprod : (∏ q ∈ S.erase p, ((1:ℚ)/q).den).Coprime p := by
    apply Nat.Coprime.prod_left
    intro q hq
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hq
    have hqP := (Finset.mem_filter.mp hm).2.1
    rw [show ((1:ℚ)/q).den = q by simp [hqP.ne_zero]]
    exact (Nat.coprime_primes hqP hp).mpr hne
  have hRest : rest.den.Coprime p :=
    Nat.Coprime.of_dvd_left (Rat.den_sum_dvd_prod_den _ _) hprod
  have hBRest : (bernoulli (2*n)+rest).den.Coprime p :=
    Nat.Coprime.of_dvd_left (Rat.add_den_dvd _ _) (hBC.mul_left hRest)
  have hDiff : ((z:ℚ) - (bernoulli (2*n)+rest)).den.Coprime p :=
    Nat.Coprime.of_dvd_left (Rat.sub_den_dvd _ _) (by simpa using hBRest)
  rw [← heq, show ((1:ℚ)/p).den = p by simp [hp.ne_zero]] at hDiff
  change Nat.gcd p p = 1 at hDiff
  rw [Nat.gcd_self] at hDiff
  exact hp.ne_one hDiff


private theorem bern_exp (j p : ℕ) (hj : 0 < j) (hp : p.Prime) :
    (bernoulli (2*j)).den.factorization p = if (p-1) ∣ 2*j then 1 else 0 := by
  classical
  let S := (range (2*j+2)).filter (fun q : ℕ => q.Prime ∧ q-1 ∣ 2*j)
  have primeS {q : ℕ} (hq : q ∈ S) : q.Prime := (mem_filter.mp hq).2.1
  obtain ⟨z,hz⟩ := Bernoulli.vonStaudt_clausen j
  change (z:ℚ) = bernoulli (2*j) + ∑ q ∈ S,(1:ℚ)/q at hz
  have eq : bernoulli (2*j) = (z:ℚ) - ∑ q ∈ S,(1:ℚ)/q := by linarith
  have hd : (bernoulli (2*j)).den ∣ ∏ q ∈ S,q := by
    rw [eq]
    rw [Rat.intCast_sub_den]
    refine (Rat.den_sum_dvd_prod_den _ _).trans ?_
    apply dvd_of_eq
    exact prod_congr rfl fun q hq => by simp [(primeS hq).ne_zero]
  have hprod : (∏ q ∈ S,q) ≠ 0 := prod_ne_zero_iff.mpr fun q hq => (primeS hq).ne_zero
  have hle := (Nat.factorization_le_iff_dvd (Rat.den_nz _) hprod).mpr hd p
  rw [Nat.factorization_prod_apply (fun q hq => (primeS hq).ne_zero)] at hle
  have hsum : (∑ q ∈ S,q.factorization p) = if p ∈ S then 1 else 0 := by
    rw [sum_congr rfl (g:=fun q => if q=p then 1 else 0) (fun q hq => by
      by_cases h : q=p
      · subst q; simp [hp.factorization_self]
      · simp [h,Nat.factorization_eq_zero_of_not_dvd (fun hdiv => h ((Nat.prime_dvd_prime_iff_eq hp (primeS hq)).mp hdiv).symm)])]
    simp
  rw [hsum] at hle
  split_ifs with h
  · have hpos := hp.factorization_pos_of_dvd (Rat.den_nz _) (prime_dvd_bernoulli_den hj hp h)
    split_ifs at hle <;> omega
  · have hn : p ∉ S := fun hm => h (mem_filter.mp hm).2.2
    simpa [hn] using hle

private def weight (b : Bool) (j : ℕ) : ℤ := if b then 1-2^(2*j-1) else 1

private theorem weight_unit (b : Bool) (j p : ℕ) (hj : 0<j) (hp : p.Prime)
    (hd : p-1 ∣ 2*j) : ¬p ∣ (weight b j).natAbs := by
  have : Fact p.Prime := ⟨hp⟩
  cases b with
  | false => simpa [weight] using hp.not_dvd_one
  | true =>
    intro h
    have hh : ((1-(2:ℤ)^(2*j-1) : ℤ):ZMod p) = 0 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      exact Int.natCast_dvd.mpr h
    push_cast at hh
    have h1 : (2:ZMod p)^(2*j-1)=1 := by linear_combination -hh
    by_cases h2 : p=2
    · subst p; rw [show (2:ZMod 2)=0 by exact_mod_cast (ZMod.natCast_eq_zero_iff 2 2).mpr (dvd_refl 2), zero_pow (by omega)] at h1; exact zero_ne_one h1
    · have hn : (2:ZMod p) ≠ 0 := by
        have ha : ¬p ∣ 2 := fun he => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp he)
        exact_mod_cast (mt (ZMod.natCast_eq_zero_iff _ _).mp ha : ((2:ℕ):ZMod p) ≠ 0)
      obtain ⟨d,he⟩ := hd
      have hpow : (2:ZMod p)^(2*j) = 1 := by
        rw [he,pow_mul,ZMod.pow_card_sub_one_eq_one hn,one_pow]
      rw [show 2*j = 2*j-1+1 by omega, pow_succ, h1, one_mul] at hpow
      exact one_ne_zero (by linear_combination hpow : (1:ZMod p)=0)

private theorem divided_repr (b : Bool) (j : ℕ) : divided b j =
    mkRat (weight b j * (bernoulli (2*j)).num) ((2*j)*(bernoulli (2*j)).den) := by
  rw [Rat.mkRat_eq_div]
  push_cast
  have he := Rat.num_div_den (bernoulli (2*j))
  unfold divided
  conv_lhs => rw [← he]
  cases b <;> simp [weight] <;> ring

theorem divided_exp (b : Bool) (j p : ℕ) (hj : 0<j) (hp : p.Prime) :
    (if p-1 ∣ 2*j then (divided b j).den.factorization p = (2*j).factorization p+1
    else (divided b j).den.factorization p ≤ (2*j).factorization p) := by
  let B := bernoulli (2*j)
  let d := (2*j)*B.den
  let a := (weight b j*B.num).natAbs
  have hd : d ≠ 0 := Nat.mul_ne_zero (by omega) B.den_ne_zero
  have hr : (divided b j).den * d.gcd a = d := by
    rw [divided_repr, Rat.den_mkRat, if_neg hd]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hg : d.gcd a ≠ 0 := by simp [hd]
  have hv := congrArg (fun t : ℕ => t.factorization p) hr
  rw [Nat.factorization_mul (Rat.den_nz _) hg, Finsupp.add_apply] at hv
  have hx : d.factorization p = (2*j).factorization p+B.den.factorization p := by
    simp [d,Nat.factorization_mul (by omega : 2*j≠0) B.den_ne_zero]
  rw [hx] at hv
  have hb := bern_exp j p hj hp
  change B.den.factorization p = _ at hb
  split_ifs with h
  · rw [if_pos h] at hb
    have hdvd := (hp.dvd_iff_one_le_factorization B.den_ne_zero).mpr (by omega)
    have hnum : ¬p ∣ B.num.natAbs := fun x => hp.not_dvd_one (B.reduced ▸ Nat.dvd_gcd x hdvd)
    have hwa : ¬p ∣ a := by simpa [a,Int.natAbs_mul,hp.dvd_mul,weight_unit b j p hj hp h] using hnum
    have hgc := Nat.factorization_eq_zero_of_not_dvd (fun hx : p ∣ d.gcd a => hwa (hx.trans (Nat.gcd_dvd_right _ _)))
    omega
  · rw [if_neg h] at hb; omega

end
end OMA.S_oeis_a160479

namespace OMA.S_oeis_a160479
noncomputable section
open Classical

private theorem occurs (b : Bool) (n p e : ℕ) (he : 0 < e) :
    e ≤ (denLCM b n).factorization p ↔ ∃ j, 0<j ∧ j≤n ∧ e≤(divided b j).den.factorization p := by
  induction n with
  | zero => simp [denLCM]; omega
  | succ n ih =>
    rw [denLCM,Nat.factorization_lcm (denLCM_pos b n).ne' (Rat.den_nz _)]
    change e ≤ max _ _ ↔ _
    rw [le_max_iff, ih]
    constructor
    · rintro (⟨j,hj,hn,hv⟩|h)
      · exact ⟨j,hj,by omega,hv⟩
      · exact ⟨n+1,by omega,by omega,h⟩
    · rintro ⟨j,hj,hn,hv⟩
      by_cases h : j=n+1
      · exact Or.inr (h ▸ hv)
      · exact Or.inl ⟨j,hj,by omega,hv⟩

private def bound (p e : ℕ) := (p-1)*p^e

private theorem even_bound {p e : ℕ} (hp : p.Prime) :
    Even (bound p e) ∨ bound p e = 1 := by
  unfold bound
  rcases hp.eq_two_or_odd with rfl|ho
  · cases e with
    | zero => simp
    | succ k => left; exact ⟨2^k,by simp only [pow_succ]; omega⟩
  · left; exact ⟨(p/2)*p^e,by rw [show p-1=2*(p/2) by omega]; ring⟩

private theorem threshold (b : Bool) {n p e : ℕ} (hn : 0<n) (hp : p.Prime) :
    e+1 ≤ (denLCM b n).factorization p ↔ bound p e ≤ 2*n := by
  rw [occurs b n p (e+1) (by omega)]
  constructor
  · rintro ⟨j,hj,hjn,hv⟩
    have hl := divided_exp b j p hj hp
    have hz : 2*j≠0 := by omega
    by_cases ht : p-1 ∣ 2*j
    · rw [if_pos ht] at hl
      have hdiv := (hp.pow_dvd_iff_le_factorization hz).mpr (show e ≤ _ by omega)
      have hcop : (p-1).Coprime p := (Nat.coprime_self_sub_left (by have := hp.two_le; omega)).mpr (by simp)
      have hle := Nat.le_of_dvd (by omega : 0<2*j) ((hcop.pow_right e).mul_dvd_of_dvd_of_dvd ht hdiv)
      unfold bound; omega
    · rw [if_neg ht] at hl
      have hdiv := (hp.pow_dvd_iff_le_factorization hz).mpr (hv.trans hl)
      have hh := Nat.le_of_dvd (by omega : 0<2*j) hdiv
      have hm : (p-1)*p^e ≤ p^(e+1) := by rw [pow_succ,mul_comm]; gcongr; omega
      unfold bound; omega
  · intro h
    rcases even_bound (e:=e) hp with ⟨j,hj⟩|hu
    · have eq : bound p e=2*j := by omega
      have hp0 := hp.two_le
      have hpos : 0<bound p e := Nat.mul_pos (by omega) (pow_pos hp.pos _)
      have hyd : p-1 ∣ 2*j := eq ▸ dvd_mul_right _ _
      have hd : p^e ∣ 2*j := eq ▸ dvd_mul_left _ _
      have hle := (hp.pow_dvd_iff_le_factorization (by omega : 2*j≠0)).mp hd
      have hh := divided_exp b j p (by omega) hp
      rw [if_pos hyd] at hh
      exact ⟨j,by omega,by omega,by omega⟩
    · have h1 : p^e=1 := Nat.eq_one_of_mul_eq_one_left hu
      have hp1 : p-1=1 := Nat.eq_one_of_mul_eq_one_right hu
      have he : e=0 := (Nat.pow_right_inj hp.one_lt).mp (by simpa using h1 : p^e=p^0)
      have hp2 : p=2 := by omega
      subst p e
      have hh := divided_exp b 1 2 (by decide) Nat.prime_two
      norm_num at hh
      exact ⟨1,by omega,by omega,by omega⟩

private theorem crossing {p n : ℕ} (hp : p.Prime) (hn : 2≤n) (e : ℕ) :
    2*(n-1)<bound p e ∧ bound p e≤2*n ↔ bound p e=2*n := by
  rcases even_bound (e:=e) hp with ⟨z,hz⟩|hz <;> omega

private theorem event {n p : ℕ} (hn : 2≤n) (hp : p.Prime) :
    (∃ e, bound p e=2*n) ↔ p=2*n+1 ∨ trigger n p := by
  have ht := hp.two_le
  rcases hp.eq_two_or_odd with rfl|ho
  · constructor
    · rintro ⟨e,he⟩
      cases e with
      | zero => simp [bound] at he; omega
      | succ k =>
        simp [bound,pow_succ] at he
        have hk : k≠0 := by rintro rfl; norm_num at he; omega
        right; exact ⟨hp,k,by omega,by simp; omega⟩
    · rintro (h|⟨_,e,he,eq⟩)
      · omega
      · refine ⟨e+1,?_⟩; simp [bound,pow_succ] at eq ⊢; omega
  · let a := p/2
    have half : p/2=a := rfl
    have pred : p-1=2*a := by omega
    constructor
    · rintro ⟨e,he⟩
      simp only [bound,pred,mul_assoc] at he
      cases e with
      | zero => simp at he; left; omega
      | succ k => right; exact ⟨hp,k+1,by omega,by rw [half]; omega⟩
    · rintro (h|⟨_,e,he,eq⟩)
      · exact ⟨0,by simp [bound]; omega⟩
      · exact ⟨e,by unfold bound; rw [pred,mul_assoc,← half,← eq]⟩

theorem prime_step (b : Bool) (n p : ℕ) (hn : 2≤n) (hp : p.Prime) :
    (denLCM b n).factorization p = (denLCM b (n-1)).factorization p +
      (if p=2*n+1 ∨ trigger n p then 1 else 0) := by
  classical
  let A := (denLCM b (n-1)).factorization p
  let B := (denLCM b n).factorization p
  change B = A + _
  have hr (e : ℕ) : (A ≤ e ∧ e < B) ↔ bound p e=2*n := by
    have prev := threshold b (e:=e) (by omega : 0<n-1) hp
    have cur := threshold b (e:=e) (by omega : 0<n) hp
    change e+1≤A ↔ _ at prev
    change e+1≤B ↔ _ at cur
    have hc := crossing hp hn e
    omega
  have hmono : A≤B := by
    by_contra! h
    have hh := (threshold b (e:=B) (by omega : 0<n-1) hp).mp (by change B+1≤A; omega)
    have h' := (threshold b (e:=B) (by omega : 0<n) hp).mpr (by omega)
    change B+1≤B at h'; omega
  have upper : B≤A+1 := by
    by_contra! h
    have eq := ((hr A).mp (by omega)).trans ((hr (A+1)).mp (by omega)).symm
    have hp0 : 0<p-1 := by have := hp.two_le; omega
    have ee := Nat.eq_of_mul_eq_mul_left hp0 eq
    exact (by have := (Nat.pow_right_inj hp.one_lt).mp ee; omega)
  split_ifs with h
  · obtain ⟨e,he⟩ := (event hn hp).mpr h
    have := (hr e).mpr he; omega
  · by_contra! he
    exact h ((event hn hp).mp ⟨A,(hr A).mp (by omega)⟩)

end
end OMA.S_oeis_a160479

namespace OMA.S_oeis_a160479
noncomputable section
open Classical

theorem trigger_dvd {n p : ℕ} (h : trigger n p) : p∣n := by
  obtain ⟨_,e,he,rfl⟩ := h
  exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega : e≠0)) _

private theorem trigger_largest {n p r : ℕ} (h : trigger n p) (hr : r.Prime) (hrn : r∣n) : r≤p := by
  obtain ⟨hp,e,_,rfl⟩ := h
  rcases hr.dvd_mul.mp hrn with h | h
  · have := hp.two_le
    have := Nat.le_of_dvd (by omega : 0<p/2) h
    omega
  · exact ((Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow h)).le

theorem trigger_unique {n p r : ℕ} (hp : trigger n p) (hr : trigger n r) : p=r :=
  (trigger_largest hr hp.1 (trigger_dvd hp)).antisymm (trigger_largest hp hr.1 (trigger_dvd hr))

private theorem chooseTrigger_pos (n : ℕ) : 0<a217983 n := by
  unfold a217983
  split_ifs with h
  · exact h.choose_spec.1.pos
  · decide

private theorem trigger_value (n p : ℕ) :
    (a217983 n).factorization p=if trigger n p then 1 else 0 := by
  unfold a217983
  by_cases hit : trigger n p
  · let ex : ∃ q, trigger n q := ⟨p,hit⟩
    rw [dif_pos ex,if_pos hit,trigger_unique ex.choose_spec hit,hit.1.factorization_self]
  · rw [if_neg hit]
    split_ifs with ex
    · have ne : ex.choose≠p := fun h => hit (h ▸ ex.choose_spec)
      simp [ex.choose_spec.1.factorization,ne]
    · simp

def newPrime (n : ℕ) : ℕ := if (2*n+1).Prime then 2*n+1 else 1

private theorem new_pos (n : ℕ) : 0<newPrime n := by unfold newPrime; split_ifs <;> omega

private theorem new_value (n p : ℕ) (hp : p.Prime) :
    (newPrime n).factorization p=if p=2*n+1 then 1 else 0 := by
  unfold newPrime
  by_cases h : p=2*n+1
  · rw [←h,if_pos hp,if_pos rfl,hp.factorization_self]
  · split_ifs with pr
    · simp [pr.factorization,Ne.symm h]
    · simp

private theorem no_both (n p : ℕ) (hn : 2≤n) (h : trigger n p) : p≠2*n+1 := by
  have := Nat.le_of_dvd (by omega : 0<n) (trigger_dvd h)
  omega

theorem den_gain (b : Bool) (n : ℕ) (hn : 2≤n)
    (step : ∀ p : ℕ, p.Prime → (denLCM b n).factorization p =
      (denLCM b (n-1)).factorization p + if p=2*n+1 ∨ trigger n p then 1 else 0) :
    denLCM b n=denLCM b (n-1)*newPrime n*a217983 n := by
  have hden := denLCM_pos b (n-1)
  have hi := chooseTrigger_pos n
  have hnew := new_pos n
  apply Nat.factorization_inj (denLCM_pos ..).ne' (by exact mul_ne_zero (mul_ne_zero hden.ne' hnew.ne') hi.ne')
  ext p
  by_cases hp : p.Prime
  · rw [Nat.factorization_mul (mul_ne_zero hden.ne' hnew.ne') hi.ne',Nat.factorization_mul hden.ne' hnew.ne']; simp only [Finsupp.add_apply]
    rw [step p hp,new_value n p hp,trigger_value]
    by_cases e : p=2*n+1 <;> by_cases h : trigger n p <;> simp_all [no_both n p hn]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem a128_ratio (n : ℕ) : ((2*n+1:ℕ):ℚ)/a128060 (n+1)=newPrime n := by
  dsimp only [a128060,newPrime]
  rw [show 2*(n+1)-1=2*n+1 by omega]
  split_ifs <;> simp
  positivity

end
end OMA.S_oeis_a160479

namespace OMA.S_oeis_a160479

private theorem composite_divisor (j : ℕ) (hj : 2≤j) (hc : ¬(2*j+1).Prime) :
    2*j+1 ∣ (2*j).factorial := by
  let m := 2*j+1
  let a := m.minFac
  let b := m/a
  have hm : 0 < m := by dsimp [m]; omega
  have hp : a.Prime := Nat.minFac_prime (by dsimp [m]; omega)
  have div : a∣m := Nat.minFac_dvd m
  have hab : a≤b := Nat.minFac_le_div hm hc
  have ha : 3≤a := by
    have := hp.two_le
    by_contra! h
    have e : a=2 := by omega
    rw [e] at div; dsimp [m] at div; omega
  have eq : a*b=m := Nat.mul_div_cancel' div
  have ht : 2*b≤2*j := by dsimp [m] at eq; nlinarith
  have h1 : a ∣ (2*b-1).factorial := Nat.dvd_factorial (by omega) (by omega)
  have h2 : m ∣ (2*b).factorial := by
    rw [show 2*b=2*b-1+1 by omega,Nat.factorial_succ,show 2*b-1+1=2*b by omega,←eq]
    have := Nat.mul_dvd_mul (show b∣2*b by exact dvd_mul_left ..) h1
    simpa only [Nat.mul_comm b a] using this
  exact h2.trans (Nat.factorial_dvd_factorial ht)

/-- The prime switch used by Meijer agrees with the reduced-numerator definition of A128060. -/
theorem numerator_switch (j : ℕ) (hj : 2≤j) :
    (a128060 (j+1):ℤ) = 2*((j:ℤ)+1) -
      (((2*(j:ℚ)+1)^2)/(2*(((2*j+2).factorial:ℕ):ℚ))).num := by
  let m := 2*j+1
  let d := 2*(m+1)*(2*j).factorial
  have dp : 0<d := by dsimp [d]; positivity
  have e : ((2*(j:ℚ)+1)^2)/(2*(((2*j+2).factorial:ℕ):ℚ)) = (m:ℚ)/d := by
    simp only [m,d,Nat.factorial_succ (2*j+1),Nat.factorial_succ (2*j),Nat.cast_mul,Nat.cast_add,
      Nat.cast_one,Nat.cast_ofNat]
    field_simp
  rw [e,a128060,show 2*(j+1)-1=m by dsimp [m]; omega]
  split_ifs with h
  · have hcop : m.Coprime d := by
      rw [h.coprime_iff_not_dvd]
      intro dv
      rcases h.dvd_mul.mp dv with d₁|d₂
      · rcases h.dvd_mul.mp d₁ with d₃|d₄
        · have := Nat.le_of_dvd (by decide : 0<2) d₃; dsimp [m] at this; omega
        · have e : m=1 := by simpa using d₄
          dsimp [m] at e; omega
      · have := h.dvd_factorial.mp d₂; dsimp [m] at this; omega
    have hr := Rat.num_div_eq_of_coprime (a:=(m:ℤ)) (b:=(d:ℤ)) (by exact_mod_cast dp)
      (by simpa using hcop)
    simp only [Int.cast_natCast] at hr
    rw [hr]; dsimp [m]; ring
  · have dv : m∣d := (composite_divisor j hj h).trans (dvd_mul_left ..)
    obtain ⟨k,hk⟩ := dv
    have kp : 0<k := by by_contra! hk0; rw [show k=0 by omega,Nat.mul_zero] at hk; omega
    have mp : (m:ℚ)≠0 := by dsimp [m]; positivity
    have t : (m:ℚ)/d=(1:ℤ)/(k:ℤ) := by rw [hk]; push_cast; field_simp
    rw [t,Rat.num_div_eq_of_coprime (a:=1) (b:=(k:ℤ)) (by exact_mod_cast kp) (by simp)]
    dsimp [m]; ring

end OMA.S_oeis_a160479

open OMA.S_oeis_a160479 in
theorem fixedZL (n : ℕ) (hn : 3≤n) (b : Bool) :
    cm b (n-1)/cm b (n-2)=((2*n-1:ℕ):ℚ)*a217983 (n-1)/a128060 n := by
  let j := n-1
  have hj : 2≤j := by dsimp [j]; omega
  have he : n=j+1 := by dsimp [j]; omega
  have ed := den_gain b j hj (fun p hp => prime_step b j p hj hp)
  have hz : (denLCM b (j-1):ℚ)≠0 := by exact_mod_cast (denLCM_pos b (j-1)).ne'
  have ht : (denLCM b j:ℚ)/(denLCM b (j-1):ℚ)=newPrime j*a217983 j := by
    rw [ed]; push_cast; field_simp
  rw [he,show j+1-1=j by omega,show j+1-2=j-1 by omega,
    show 2*(j+1)-1=2*j+1 by omega,cm_den b j (by omega),cm_den b (j-1) (by omega),
    show ((denLCM b j:ℚ)/12)/((denLCM b (j-1):ℚ)/12)=(denLCM b j:ℚ)/(denLCM b (j-1):ℚ) by ring,
    ht,←a128_ratio j]; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a160479.main := fixedZL
