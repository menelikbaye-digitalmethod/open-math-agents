import OMAStatements.S_mo_366286

/-! At each zero or pole, squaring the tame symbol gives a power equation
in the leading constant of g. Two such equations can be merged using
Bézout coefficients. The compatibility tests make this operation reversible.
This proves the classification including common zeros, poles and constants.
Based on the question of Daniil Rudenko, https://mathoverflow.net/questions/366286.
-/

section
noncomputable section
namespace OMA.S_mo_366286









lemma combineRows_iff (c : ℂˣ) (q r : Row) :
    rowHolds c (combineRows q r) ↔ c^q.1=q.2 ∧ c^r.1=r.2 := by
  let d : ℤ := Int.gcd q.1 r.1
  let w := q.2 ^ Int.gcdA q.1 r.1 * r.2 ^ Int.gcdB q.1 r.1
  have left : d*(q.1/d)=q.1 := by rw [mul_comm];exact Int.ediv_mul_cancel (Int.gcd_dvd_left ..)
  have right : d*(r.1/d)=r.1 := by rw [mul_comm];exact Int.ediv_mul_cancel (Int.gcd_dvd_right ..)
  have forward (hq : c^q.1=q.2) (hr : c^r.1=r.2) : c^d=w := by
    dsimp [w,d]
    rw [Int.gcd_eq_gcd_ab q.1 r.1,zpow_add,zpow_mul,zpow_mul,hq,hr]
  unfold combineRows
  change rowHolds c (if w^(q.1/d)=q.2 ∧ w^(r.1/d)=r.2 then some (d,w) else none) ↔ _
  split_ifs with ok
  · change c^d=w ↔ _
    constructor
    · intro h
      exact ⟨by simpa [←h,←zpow_mul,left] using ok.1,by simpa [←h,←zpow_mul,right] using ok.2⟩
    · rintro ⟨hq,hr⟩
      exact forward hq hr
  · change False ↔ _
    constructor
    · exact False.elim
    · rintro ⟨hq,hr⟩
      apply ok
      rw [←forward hq hr,←zpow_mul,←zpow_mul,left,right]
      exact ⟨hq,hr⟩

theorem compressRows_iff (c : ℂˣ) (qs : List Row) :
    rowHolds c (compressRows qs) ↔ ∀ q∈qs, c^q.1=q.2 := by
  induction qs with
  | nil => simp [compressRows,rowHolds]
  | cons q qs ih =>
    simp only [compressRows,List.forall_mem_cons]
    cases h : compressRows qs with
    | none =>
      simp only [h,rowHolds] at ih
      change False ↔ (c^q.1=q.2 ∧ _)
      exact ⟨False.elim,fun hh => ih.mpr hh.2⟩
    | some r =>
      simp only [h,rowHolds] at ih
      simp only [Option.bind_some,combineRows_iff,ih]

lemma combineRows_norm {q r s : Row} (h : combineRows q r = some s) :
    0 ≤ s.1 ∧ (s.1=0 → s.2=1) := by
  unfold combineRows at h
  dsimp only at h
  split_ifs at h with ok
  · injection h with h
    subst s
    refine ⟨by positivity,?_⟩
    intro hd
    change (Int.gcd q.1 r.1 : ℤ) = 0 at hd
    have hh : Int.gcd q.1 r.1 = 0 := by exact_mod_cast hd
    obtain ⟨hq,hr⟩ := Int.gcd_eq_zero_iff.mp hh
    simp only [hq,hr,Int.zero_ediv,zpow_zero] at ok
    simp [←ok.1,←ok.2]

lemma compressRows_norm {qs : List Row} {s : Row} (h : compressRows qs = some s) :
    0 ≤ s.1 ∧ (s.1=0 → s.2=1) := by
  cases qs with
  | nil =>
    have he : (0,1) = s := Option.some.inj h
    rw [←he]
    simp
  | cons q qs =>
    simp only [compressRows] at h
    cases hg : compressRows qs with
    | none => simp [hg] at h
    | some r => exact combineRows_norm (by simpa [hg] using h)

lemma compressed_has_root {qs : List Row} {s : Row} (h : compressRows qs = some s) :
    ∃ c : ℂˣ, c^s.1=s.2 := by
  obtain ⟨hs,h0⟩ := compressRows_norm h
  by_cases hz : s.1=0
  · exact ⟨1,by simp [h0 hz,hz]⟩
  have hh : 0<s.1.toNat := by omega
  obtain ⟨z,hz'⟩ := IsAlgClosed.exists_pow_nat_eq (s.2 : ℂ) hh
  have hn : z≠0 := by
    intro he
    rw [he,zero_pow hh.ne'] at hz'
    exact s.2.ne_zero hz'.symm
  refine ⟨Units.mk0 z hn,?_⟩
  have ha : s.1 = (s.1.toNat : ℤ) := by omega
  rw [ha,zpow_natCast]
  exact Units.ext hz'




lemma compressRows_exponent {qs : List Row} {s : Row} (h : compressRows qs=some s) :
    s.1 = (exponentGCD qs : ℤ) := by
  induction qs generalizing s with
  | nil =>
    have hs : (0,1) = s := Option.some.inj h
    simp [←hs,exponentGCD]
  | cons q qs ih =>
    cases hg : compressRows qs with
    | none => simp [compressRows,hg] at h
    | some r =>
      have hi := ih hg
      simp only [compressRows,hg,Option.bind_some] at h
      unfold combineRows at h
      dsimp only at h
      split_ifs at h
      injection h with hh
      simp [←hh,exponentGCD,hi]

lemma all_roots (c₀ c w : ℂˣ) (n : ℤ) (h : c₀^n=w) :
    (c^n=w ↔ (c/c₀)^n=1) := by rw [div_zpow,h,div_eq_one]

end OMA.S_mo_366286
end

section
open Polynomial
namespace OMA.S_mo_366286
noncomputable section




lemma residual_ne_zero {p : ℂ[X]} (hp : p≠0) (x : ℂ) : residual p x ≠ 0 :=
  eval_divByMonic_pow_rootMultiplicity_ne_zero x hp



lemma asUnit_val {z : ℂ} (hz : z≠0) : (asUnit z : ℂ) = z := by simp [asUnit,hz]











def tame (f g : RatFunc ℂ) (x : ℂ) : ℂˣ :=
  (-1 : ℂˣ) ^ (ord f x * ord g x) * (unitOf f x ^ ord g x / unitOf g x ^ ord f x)

lemma unitOf_val {f : RatFunc ℂ} (hf : f≠0) (x : ℂ) :
    (unitOf f x : ℂ) = residual f.num x / residual f.denom x := by
  simp [unitOf,asUnit_val (residual_ne_zero (RatFunc.num_ne_zero hf) x),
    asUnit_val (residual_ne_zero f.denom_ne_zero x)]

lemma ord_off {f : RatFunc ℂ} {x : ℂ} (hx : x ∉ support f) : ord f x=0 := by
  simp only [support,Finset.mem_union,Multiset.mem_toFinset,not_or] at hx
  have num (p : ℂ[X]) (hp : x∉p.roots) : p.rootMultiplicity x=0 := by
    by_cases h : p=0
    · simp [h]
    · exact rootMultiplicity_eq_zero (fun hr => hp ((mem_roots h).mpr hr))
  simp [ord,num f.num hx.1,num f.denom hx.2]

lemma tame_off (f g : RatFunc ℂ) (x : ℂ) (hx : x ∉ support f ∪ support g) : tame f g x=1 := by
  rw [Finset.mem_union,not_or] at hx
  simp [tame,ord_off hx.1,ord_off hx.2]

lemma sign_iff_sq (a : ℂˣ) : a=1 ∨ a= -1 ↔ a^2=1 := by
  constructor
  · rintro (rfl|rfl) <;> norm_num
  · intro h
    have ha := congrArg (fun b : ℂˣ => (b:ℂ)) h
    simp only [Units.val_pow_eq_pow_val,Units.val_one] at ha
    have h' := eq_or_eq_neg_of_sq_eq_sq _ _ (show (a:ℂ)^2=(1:ℂ)^2 by simpa using ha)
    exact h'.imp Units.ext Units.ext

lemma tame_sq_one_iff (f g : RatFunc ℂ) (x : ℂ) :
    tame f g x ^ 2 = 1 ↔ leading g ^ (2 * ord f x) =
      (unitOf f x ^ ord g x / normalizedUnit g x ^ ord f x) ^ 2 := by
  let m := ord f x
  let n := ord g x
  let A := unitOf f x
  let B := normalizedUnit g x
  let c := leading g
  have hg : unitOf g x = c*B := by dsimp [c,B,normalizedUnit]; simp [div_eq_mul_inv]
  have hsg : ((-1 : ℂˣ)^(m*n))^2=1 := by
    rw [← zpow_natCast, ←zpow_mul, mul_comm (m*n), zpow_mul]
    norm_num
  have hi : tame f g x ^ 2 = ((A^n/B^m)^2)/(c^(2*m)) := by
    change (((-1 : ℂˣ)^(m*n))*(A^n/(unitOf g x)^m))^2=_
    rw [mul_pow,hsg,one_mul,hg,mul_zpow,zpow_mul]
    simp [mul_pow,div_eq_mul_inv,mul_comm,mul_left_comm]
    rw [←zpow_natCast,←zpow_natCast c,←zpow_mul,←zpow_mul]
    ac_rfl
  rw [hi,div_eq_one]
  exact eq_comm

lemma tame_sign_iff (f g : RatFunc ℂ) (x : ℂ) : tame f g x=1 ∨ tame f g x= -1 ↔
    leading g ^ (2 * ord f x) =
      (unitOf f x ^ ord g x / normalizedUnit g x ^ ord f x) ^ 2 :=
  (sign_iff_sq _).trans (tame_sq_one_iff f g x)



lemma scale_repr (b : ℂˣ) (f : RatFunc ℂ) :
    scale b f = algebraMap ℂ[X] (RatFunc ℂ) (C (b:ℂ)*f.num) /
      algebraMap ℂ[X] (RatFunc ℂ) f.denom := by
  rw [map_mul,RatFunc.algebraMap_C,mul_div_assoc,RatFunc.num_div_denom]
  rfl

lemma scale_denom_dvd (b : ℂˣ) (f : RatFunc ℂ) : (scale b f).denom ∣ f.denom :=
  (RatFunc.denom_dvd f.denom_ne_zero).mpr ⟨_,scale_repr b f⟩

lemma scale_cancel (b : ℂˣ) (f : RatFunc ℂ) : scale b⁻¹ (scale b f)=f := by
  simp [scale]

lemma denom_scale (b : ℂˣ) (f : RatFunc ℂ) : (scale b f).denom = f.denom := by
  apply Polynomial.eq_of_dvd_of_natDegree_le_of_leadingCoeff (scale_denom_dvd b f)
  · apply Polynomial.natDegree_le_of_dvd _ (scale b f).denom_ne_zero
    simpa [scale_cancel] using (scale_denom_dvd b⁻¹ (scale b f))
  · rw [(RatFunc.monic_denom _).leadingCoeff,(RatFunc.monic_denom _).leadingCoeff]

lemma num_scale (b : ℂˣ) (f : RatFunc ℂ) : (scale b f).num = C (b:ℂ)*f.num := by
  have eq := (RatFunc.num_mul_eq_mul_denom_iff (x:=scale b f) f.denom_ne_zero).mpr (scale_repr b f)
  rw [denom_scale] at eq
  exact mul_right_cancel₀ f.denom_ne_zero eq

lemma multiplicity_C_mul (b : ℂˣ) (p : ℂ[X]) (x : ℂ) :
    (C (b:ℂ)*p).rootMultiplicity x = p.rootMultiplicity x := by
  classical
  rw [←Polynomial.count_roots, Polynomial.roots_C_mul _ b.ne_zero, Polynomial.count_roots]

lemma residual_C_mul (b : ℂˣ) (p : ℂ[X]) (x : ℂ) :
    residual (C (b:ℂ)*p) x = (b:ℂ)*residual p x := by
  let h : ℂ[X] := (X-C x)^p.rootMultiplicity x
  have hmon : h.Monic := (monic_X_sub_C _).pow _
  have hfac : h*(p /ₘ h)=p := p.pow_mul_divByMonic_rootMultiplicity_eq x
  have heq : C (b:ℂ)*p = h*(C (b:ℂ)*(p /ₘ h)) := by
    calc
      _ = C (b:ℂ)*(h*(p /ₘ h)) := by rw [hfac]
      _ = _ := by ring
  unfold residual
  rw [multiplicity_C_mul]
  change ((C (b:ℂ)*p) /ₘ h).eval x = (b:ℂ)*(p /ₘ h).eval x
  rw [heq,Polynomial.mul_divByMonic_cancel_left _ hmon,Polynomial.eval_mul,Polynomial.eval_C]

lemma ord_scale (b : ℂˣ) (f : RatFunc ℂ) (x : ℂ) : ord (scale b f) x=ord f x := by
  simp [ord,num_scale,denom_scale,multiplicity_C_mul]

lemma support_scale (b : ℂˣ) (f : RatFunc ℂ) : support (scale b f)=support f := by
  simp [support,num_scale,denom_scale,Polynomial.roots_C_mul _ b.ne_zero]

lemma scale_ne_zero (b : ℂˣ) {f : RatFunc ℂ} (hf : f≠0) : scale b f ≠ 0 :=
  mul_ne_zero ((_root_.map_ne_zero RatFunc.C).mpr b.ne_zero) hf

lemma unitOf_scale (b : ℂˣ) {f : RatFunc ℂ} (hf : f≠0) (x : ℂ) :
    unitOf (scale b f) x = b*unitOf f x := by
  apply Units.ext
  rw [unitOf_val (scale_ne_zero b hf),Units.val_mul,unitOf_val hf,num_scale,denom_scale,residual_C_mul]
  ring

lemma leading_val {f : RatFunc ℂ} (hf : f≠0) :
    (leading f : ℂ) = f.num.leadingCoeff / f.denom.leadingCoeff := by
  simp [leading,asUnit_val (Polynomial.leadingCoeff_ne_zero.mpr (RatFunc.num_ne_zero hf)),
    asUnit_val (Polynomial.leadingCoeff_ne_zero.mpr f.denom_ne_zero)]

lemma leading_scale (b : ℂˣ) {f : RatFunc ℂ} (hf : f≠0) : leading (scale b f) = b*leading f := by
  apply Units.ext
  rw [leading_val (scale_ne_zero b hf),Units.val_mul,leading_val hf,num_scale,denom_scale,
    Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_C]
  ring

lemma normalizedUnit_scale (b : ℂˣ) {f : RatFunc ℂ} (hf : f≠0) (x : ℂ) :
    normalizedUnit (scale b f) x = normalizedUnit f x := by
  simp [normalizedUnit,unitOf_scale b hf,leading_scale b hf]

end
end OMA.S_mo_366286
end

section
open Polynomial
namespace OMA.S_mo_366286
noncomputable section

abbrev emb (p : ℂ[X]) : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) p


def RepresentsAt (x : ℂ) (f : RatFunc ℂ) (u : ℂ) : Prop :=
  ∃ p q : ℂ[X], p.eval x ≠ 0 ∧ q.eval x ≠ 0 ∧ f=emb p/emb q ∧ u=p.eval x/q.eval x

lemma RepresentsAt.eval {x u : ℂ} {f : RatFunc ℂ} (h : RepresentsAt x f u) :
    RatFunc.eval (RingHom.id ℂ) x f = u := by
  obtain ⟨p,q,hp,hq,hf,rfl⟩ := h
  have hq' : q ≠0 := fun he => hq (by simp [he])
  have hd : f.denom ∣ q := (RatFunc.denom_dvd hq').mpr ⟨p,hf⟩
  have hd' : f.denom.eval x ≠ 0 := by
    obtain ⟨r,hr⟩ := hd
    exact fun he => hq (by rw [hr,Polynomial.eval_mul,he,zero_mul])
  have heq := congrArg (fun r : ℂ[X] => r.eval x)
    ((RatFunc.num_mul_eq_mul_denom_iff hq').mpr hf)
  simp only [Polynomial.eval_mul] at heq
  simpa [RatFunc.eval] using (div_eq_div_iff hd' hq).mpr heq

lemma RepresentsAt.mul {x u v : ℂ} {f g : RatFunc ℂ}
    (h : RepresentsAt x f u) (k : RepresentsAt x g v) : RepresentsAt x (f*g) (u*v) := by
  obtain ⟨p,q,hp,hq,rfl,rfl⟩ := h
  obtain ⟨r,s,hr,hs,rfl,rfl⟩ := k
  exact ⟨p*r,q*s,by simpa only [Polynomial.eval_mul] using mul_ne_zero hp hr,
    by simpa only [Polynomial.eval_mul] using mul_ne_zero hq hs,
    by simp [emb,div_mul_div_comm], by simp [div_mul_div_comm]⟩

lemma RepresentsAt.inv {x u : ℂ} {f : RatFunc ℂ}
    (h : RepresentsAt x f u) : RepresentsAt x f⁻¹ u⁻¹ := by
  obtain ⟨p,q,hp,hq,rfl,rfl⟩ := h
  exact ⟨q,p,hq,hp,by simp, by simp⟩

lemma represents_one (x : ℂ) : RepresentsAt x 1 1 :=
  ⟨1,1,by simp,by simp,by simp [emb],by simp⟩

lemma RepresentsAt.pow {x u : ℂ} {f : RatFunc ℂ} (h : RepresentsAt x f u) (n : ℕ) :
    RepresentsAt x (f^n) (u^n) := by
  induction n with
  | zero => simpa using represents_one x
  | succ k ih => simpa [pow_succ] using ih.mul h

lemma RepresentsAt.zpow {x u : ℂ} {f : RatFunc ℂ} (h : RepresentsAt x f u) (n : ℤ) :
    RepresentsAt x (f^n) (u^n) := by
  cases n with
  | ofNat k => simpa using h.pow k
  | negSucc k => simpa using (h.pow (k+1)).inv

def regPoly (p : ℂ[X]) (x : ℂ) := p /ₘ (X - C x)^p.rootMultiplicity x

def regPart (f : RatFunc ℂ) (x : ℂ) := emb (regPoly f.num x) / emb (regPoly f.denom x)

lemma represents_reg {f : RatFunc ℂ} (hf : f≠0) (x : ℂ) :
    RepresentsAt x (regPart f x) (unitOf f x : ℂ) :=
  ⟨_,_,residual_ne_zero (RatFunc.num_ne_zero hf) x,residual_ne_zero f.denom_ne_zero x,rfl,unitOf_val hf x⟩

def localParam (x : ℂ) := emb (X-C x)

lemma localParam_ne_zero (x : ℂ) : localParam x ≠0 :=
  RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero x)

lemma factor_at (f : RatFunc ℂ) (x : ℂ) : f = (localParam x)^(ord f x)*regPart f x := by
  have h (p : ℂ[X]) : emb p = localParam x ^ p.rootMultiplicity x * emb (regPoly p x) := by
    change _=emb (X-C x) ^ p.rootMultiplicity x * emb (regPoly p x)
    rw [←map_pow,←map_mul,regPoly,p.pow_mul_divByMonic_rootMultiplicity_eq x]
  calc
    f = emb f.num/emb f.denom := (RatFunc.num_div_denom f).symm
    _ = _ := by
      rw [h f.num,h f.denom]
      simp [ord,regPart,zpow_sub₀ (localParam_ne_zero x),div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]

lemma regPart_ne_zero {f : RatFunc ℂ} (hf : f≠0) (x : ℂ) : regPart f x ≠0 := by
  intro he
  exact hf (by simpa [he] using factor_at f x)

lemma tame_is_original (f g : RatFunc ℂ) (hf : f≠0) (hg : g≠0) (x : ℂ) :
    (tame f g x : ℂ) = (-1 : ℂ) ^ (ord f x*ord g x) *
       RatFunc.eval (RingHom.id ℂ) x (f^(ord g x)/g^(ord f x)) := by
  let m := ord f x
  let n := ord g x
  let t := localParam x
  let F := regPart f x
  let G := regPart g x
  have ht : t≠0 := localParam_ne_zero x
  have hx : f^n/g^m = F^n/G^m := by
    calc
      _ = (t^m*F)^n/(t^n*G)^m := congrArg₂ (fun a b : RatFunc ℂ => a^n/b^m) (factor_at f x) (factor_at g x)
      _ = _ := by
        rw [mul_zpow,mul_zpow,←zpow_mul,←zpow_mul,mul_comm n m,mul_div_mul_left _ _ (zpow_ne_zero _ ht)]
  have he := (((represents_reg hf x).zpow n).mul ((represents_reg hg x).zpow m).inv).eval
  rw [←div_eq_mul_inv,←div_eq_mul_inv] at he
  change _ = _ * RatFunc.eval _ _ (f^n/g^m)
  rw [hx,he]
  simp [tame,m,n]

end
end OMA.S_mo_366286
end

section
noncomputable section
namespace OMA.S_mo_366286





def goodPair (f g : RatFunc ℂ) : Prop :=
  ∀ x : ℂ, tame f g x = 1 ∨ tame f g x = -1



lemma original_iff (f g : RatFunc ℂ) : goodPair f g ↔ rowHolds (leading g) (solve f g) := by
  classical
  rw [solve,compressRows_iff]
  constructor
  · intro hg q hm
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hm
    exact (tame_sign_iff f g x).mp (hg x)
  · intro hs x
    by_cases hx : x ∈ support f ∪ support g
    · exact (tame_sign_iff f g x).mpr (hs (symbolRow f g x) (List.mem_map.mpr ⟨x,Finset.mem_toList.mpr hx,rfl⟩))
    · exact Or.inl (tame_off f g x hx)

lemma count_power_fiber (n : ℕ) (hn : 0<n) (w v : ℂˣ) (hv : v^n=w) :
    Nat.card {z : ℂˣ // z^n=w} = n := by
  have hne : NeZero n := ⟨hn.ne'⟩
  let e : {z : ℂˣ // z^n=w} ≃ rootsOfUnity n ℂ := {
    toFun := fun z => ⟨z.val/v, (mem_rootsOfUnity n _).mpr (by rw [div_pow,z.property,hv,div_self'])⟩
    invFun := fun z => ⟨z.val*v,by rw [mul_pow,(mem_rootsOfUnity n _).mp z.property,hv,one_mul]⟩
    left_inv := fun z => Subtype.ext (div_mul_cancel _ _)
    right_inv := fun z => Subtype.ext (mul_div_cancel_right _ _)
  }
  exact (Nat.card_congr e).trans (Complex.card_rootsOfUnity n)

end OMA.S_mo_366286
end

section
noncomputable section
namespace OMA.S_mo_366286



lemma withLeading_iff (f g : RatFunc ℂ) (hg : g ≠ 0) (c : ℂˣ) :
    goodPair f (withLeading g c) ↔ rowHolds c (solve f g) := by
  rw [original_iff]
  have same : solve f (withLeading g c) = solve f g := by
    unfold solve symbolRows withLeading
    rw [support_scale]
    have eqrow : symbolRow f (scale (c / leading g) g) = symbolRow f g := by
      funext x
      simp [symbolRow,ord_scale,normalizedUnit_scale _ hg]
    rw [eqrow]
  rw [same]
  unfold withLeading
  rw [leading_scale _ hg]
  simp

theorem classification (f g : RatFunc ℂ) (_hf : f ≠ 0) (hg : g ≠ 0) :
    (goodPair f g ↔ rowHolds (leading g) (solve f g)) ∧
    (∀ c : ℂˣ, goodPair f (withLeading g c) ↔ rowHolds c (solve f g)) ∧
    ∀ (n : ℤ) (w : ℂˣ), solve f g = some (n,w) →
      n = (exponentGCD (symbolRows f g) : ℤ) ∧
      (∃ c₀ : ℂˣ, ∀ c : ℂˣ, goodPair f (withLeading g c) ↔ (c/c₀)^n = 1) ∧
      (0<n → Nat.card { c : ℂˣ // goodPair f (withLeading g c) } = n.toNat) := by
  refine ⟨original_iff _ _,withLeading_iff f g hg,?_⟩
  intro n w hw
  obtain ⟨v,hv⟩ := compressed_has_root hw
  change v^n=w at hv
  have hconst (c : ℂˣ) : goodPair f (withLeading g c) ↔ c^n=w := by
    rw [withLeading_iff f g hg,hw]
    rfl
  refine ⟨compressRows_exponent hw,⟨v,fun c => (hconst c).trans (all_roots v c w n hv)⟩,?_⟩
  intro hn
  have hnat : n = (n.toNat : ℤ) := by omega
  have eqn (z : ℂˣ) : z^n = z^n.toNat := by conv_lhs => rw [hnat,zpow_natCast]
  have e := Equiv.subtypeEquivRight (fun c => (hconst c).trans (by rw [eqn]))
  exact (Nat.card_congr e).trans (count_power_fiber n.toNat (by omega) w v (by rwa [←eqn]))

end OMA.S_mo_366286
end

section
noncomputable section
namespace OMA.S_mo_366286



private lemma valid_iff (f g : RatFunc ℂ) (hf : f≠0) (hg : g≠0) :
    sourcePair f g ↔ goodPair f g := by
  unfold sourcePair goodPair
  apply forall_congr'
  intro x
  dsimp only
  rw [←tame_is_original f g hf hg x]
  constructor
  · rintro (h|h)
    · exact Or.inl (Units.ext h)
    · exact Or.inr (Units.ext h)
  · rintro (h|h)
    · simp [h]
    · simp [h]

theorem source_classification (f g : RatFunc ℂ) (hf : f ≠ 0) (hg : g ≠ 0) :
    (sourcePair f g ↔ rowHolds (leading g) (solve f g)) ∧
    (∀ c : ℂˣ, sourcePair f (withLeading g c) ↔ rowHolds c (solve f g)) ∧
    ∀ (n : ℤ) (w : ℂˣ), solve f g = some (n,w) →
      n = (exponentGCD (symbolRows f g) : ℤ) ∧
      (∃ c₀ : ℂˣ, ∀ c : ℂˣ, sourcePair f (withLeading g c) ↔ (c/c₀)^n = 1) ∧
      (0<n → Nat.card { c : ℂˣ // sourcePair f (withLeading g c) } = n.toNat) := by
  have hs (c : ℂˣ) : sourcePair f (withLeading g c) ↔ goodPair f (withLeading g c) :=
    valid_iff _ _ hf (scale_ne_zero _ hg)
  simp_rw [valid_iff f g hf hg,hs]
  exact classification f g hf hg

end OMA.S_mo_366286
end
theorem OMA.solution : type_of% @OMA.S_mo_366286.main := OMA.S_mo_366286.source_classification
