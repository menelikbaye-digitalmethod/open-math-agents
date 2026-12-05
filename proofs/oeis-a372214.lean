import OMAStatements.S_oeis_a372214

-- Credit: @erickxsan

-- CyclotomicFractions

namespace A372214.Cyclotomic
open PowerSeries

/-- Precision index e corresponds to reduction modulo p^(e+1). -/
abbrev Res (p e : ℕ) := ZMod (p^(e+1))

def reduce (p e E : ℕ) (h : e ≤ E) : Res p E →+* Res p e :=
  ZMod.castHom (pow_dvd_pow _ (Nat.succ_le_succ h)) _

def unitIndex {p : ℕ} (hp : p.Prime) (e k : ℕ) (hk : ¬p∣k) : (Res p e)ˣ :=
  ZMod.unitOfCoprime k ((hp.coprime_iff_not_dvd.mpr hk).symm.pow_right _)

noncomputable def weight (p e j k : ℕ) : Res p e :=
  if p ∣ k then 0 else (k : Res p e)⁻¹ ^ j

lemma reduce_weight {p e E : ℕ} (hp : p.Prime) (h : e ≤ E) (j k : ℕ) :
    reduce p e E h (weight p E j k) = weight p e j k := by
  by_cases hk : p∣k
  · simp [weight,hk]
  simp only [weight,if_neg hk,map_pow]
  congr 1
  let u := unitIndex hp E k hk
  have hu : (u : Res p E) = k := ZMod.coe_unitOfCoprime ..
  rw [←hu,ZMod.inv_coe_unit]
  let v := Units.map (reduce p e E h).toMonoidHom u
  have hv : (v : Res p e) = k := by change (reduce p e E h) (u : Res p E) = _; simp [hu]
  rw [←hv,ZMod.inv_coe_unit]
  exact congrArg Units.val (map_inv (Units.map (reduce p e E h).toMonoidHom) u)

lemma period (p e j k : ℕ) :
    weight p e j (k+p^(e+1)) = weight p e j k := by
  have hd : p ∣ p^(e+1) := dvd_pow_self _ (by omega)
  simp [weight, Nat.dvd_add_left hd, Nat.cast_add]

noncomputable def P (p e j : ℕ) : PowerSeries (Res p e) :=
  mk (weight p e j)

theorem compatible {p e E : ℕ} (hp : p.Prime) (h : e ≤ E) (j : ℕ) :
    map (reduce p e E h) (P p E j) = P p e j := by
  ext k
  simpa [P] using reduce_weight hp h j k

noncomputable def numerator (p e j : ℕ) : Polynomial (Res p e) :=
  trunc (p^(e+1)) (P p e j)

/-- The expansion is represented by a single period over a geometric denominator. -/
theorem fraction (p e j : ℕ) :
    P p e j * (1-X^(p^(e+1))) = (numerator p e j : PowerSeries (Res p e)) := by
  ext k
  rw [mul_sub,mul_one,map_sub,coeff_mul_X_pow',Polynomial.coeff_coe,numerator,coeff_trunc]
  by_cases h : p^(e+1) ≤ k
  · simp only [if_pos h,if_neg (by omega : ¬k<p^(e+1)),P,coeff_mk]
    apply sub_eq_zero.mpr
    simpa [Nat.sub_add_cancel h] using period p e j (k-p^(e+1))
  · simp [h, Nat.lt_of_not_ge h]

noncomputable def theta {R : Type*} [CommRing R] (F : PowerSeries R) : PowerSeries R :=
  mk fun k => (k:R)*coeff k F

theorem theta_P {p : ℕ} (hp : p.Prime) (e j : ℕ) :
    theta (P p e (j+1)) = P p e j := by
  ext k
  simp only [theta,P,coeff_mk,weight]
  by_cases hk : p∣k
  · simp [hk]
  simp only [if_neg hk]
  let u := unitIndex hp e k hk
  have hu : (u : Res p e) = k := ZMod.coe_unitOfCoprime ..
  rw [←hu,ZMod.inv_coe_unit,pow_succ' _ j,←mul_assoc,u.mul_inv,one_mul]

end A372214.Cyclotomic

-- CyclotomicLocalization

namespace A372214.Cyclotomic
open Polynomial
variable {S T : Type*} [CommRing S] [CommRing T]

theorem denominator_unit {p : ℕ} (hp : p.Prime) (hn : IsNilpotent (p:S))
    (z : S) (hz : IsUnit (1-z)) (m : ℕ) : IsUnit (1-z^(p^m)) := by
  obtain ⟨r,hr⟩ := exists_add_pow_prime_pow_eq hp (1-z) z m
  rw [sub_add_cancel,one_pow] at hr
  have he : 1-z^(p^m) = (1-z)^(p^m) + (p:S)*((1-z)*z*r) := by
    linear_combination hr
  rw [he]
  have hn' : IsNilpotent ((p:S)*((1-z)*z*r)) := by
    obtain ⟨a,ha⟩ := hn
    exact ⟨a,by simp [mul_pow,ha]⟩
  exact hn'.isUnit_add_left_of_commute (hz.pow _) (Commute.all ..)

noncomputable def den (p e : ℕ) : Polynomial (Res p e) := 1-X^(p^(e+1))

theorem cross {p e E : ℕ} (hp : p.Prime) (h : e≤E) (j : ℕ) :
    (numerator p E j).map (reduce p e E h) * den p e =
    numerator p e j * (den p E).map (reduce p e E h) := by
  apply Polynomial.coe_injective (R := Res p e)
  push_cast
  have hbig := congrArg (PowerSeries.map (reduce p e E h)) (fraction p E j)
  simp only [map_mul,map_sub,map_one,map_pow,PowerSeries.map_X,compatible hp h] at hbig
  simp only [den,Polynomial.map_sub,Polynomial.map_one,Polynomial.map_pow,Polynomial.map_X,
    Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_pow,Polynomial.coe_X]
  have hm : ((numerator p E j).map (reduce p e E h) : PowerSeries (Res p e)) =
      PowerSeries.map (reduce p e E h) (numerator p E j : PowerSeries (Res p E)) := by
    ext k
    simp
  rw [hm, ←hbig, ←fraction p e j]
  ring

noncomputable def evaluate (p e j : ℕ) (c : Res p e →+* S) (z : S)
    (h : IsUnit (1-z^(p^(e+1)))) : S :=
  (numerator p e j).eval₂ c z * ↑h.unit⁻¹

theorem eval_mul_den (p e j : ℕ) (c : Res p e →+* S) (z : S)
    (h : IsUnit (1-z^(p^(e+1)))) :
    evaluate p e j c z h * (1-z^(p^(e+1))) = (numerator p e j).eval₂ c z := by
  unfold evaluate
  rw [mul_assoc, show (↑h.unit⁻¹ : S) * (1-z^(p^(e+1))) = 1 from h.unit.inv_mul, mul_one]

theorem eval_compatible {p e E : ℕ} (hp : p.Prime) (hle : e≤E) (j : ℕ)
    (c : Res p E →+* S) (c' : Res p e →+* T) (g : S →+* T)
    (hc : g.comp c = c'.comp (reduce p e E hle)) (z : S)
    (h : IsUnit (1-z^(p^(E+1)))) (h' : IsUnit (1-(g z)^(p^(e+1)))) :
    g (evaluate p E j c z h) = evaluate p e j c' (g z) h' := by
  have hm := congrArg (fun a : Polynomial (Res p e) => a.eval₂ c' (g z)) (cross hp hle j)
  simp only [eval₂_mul, eval₂_map, den, eval₂_sub,eval₂_one,eval₂_pow,eval₂_X,
    ←hc, ← map_pow, ← map_one g, ← map_sub g] at hm
  apply (h.map g).mul_left_cancel
  apply h'.mul_left_cancel
  have hbig := congrArg g (eval_mul_den p E j c z h)
  rw [map_mul, Polynomial.hom_eval₂] at hbig
  have hsmall := eval_mul_den p e j c' (g z) h'
  rw [map_sub g, map_one, map_pow] at hm
  linear_combination (1-(g z)^(p^(e+1)))*hbig + hm - g (1-z^(p^(E+1)))*hsmall

end A372214.Cyclotomic

-- CompatibleLaurent

namespace A372214.Cyclotomic
open PowerSeries
noncomputable section

def scalars (p : ℕ) : Subring (∀ n : ℕ, ZMod (p^n)) where
  carrier := {a | ∀ i j (h : i≤j), ZMod.castHom (pow_dvd_pow p h) _ (a j) = a i}
  zero_mem' := by intros i j h; exact map_zero _
  one_mem' := by intros i j h; exact map_one _
  add_mem' := by intro a b ha hb i j h; exact (map_add ..).trans (congrArg₂ _ (ha i j h) (hb i j h))
  neg_mem' := by intro a ha i j h; exact (map_neg ..).trans (congrArg _ (ha i j h))
  mul_mem' := by intro a b ha hb i j h; exact (map_mul ..).trans (congrArg₂ _ (ha i j h) (hb i j h))

def proj (p n : ℕ) : scalars p →+* ZMod (p^n) :=
  (Pi.evalRingHom _ n).comp (scalars p).subtype

lemma proj_compatible (p i j : ℕ) (h : i≤j) :
    (ZMod.castHom (pow_dvd_pow p h) _).comp (proj p j) = proj p i := by
  ext x
  exact x.property i j h

def coeffLimit {p : ℕ} [Fact p.Prime] : scalars p →+* ℤ_[p] :=
  PadicInt.lift (proj_compatible p)

lemma limit_spec {p : ℕ} [Fact p.Prime] (a : scalars p) (n : ℕ) :
    PadicInt.toZModPow n (coeffLimit a) = a.val n :=
  DFunLike.congr_fun (PadicInt.lift_spec (proj_compatible p) n) a

abbrev LaurentAt (p e : ℕ) := LaurentSeries (Res p e)

def LaurentCompatible {p : ℕ} (F : ∀ e, LaurentAt p e) : Prop :=
  ∀ e E (h : e≤E) (k : ℤ), reduce p e E h ((F E).coeff k) = (F e).coeff k

def scalarAt {p : ℕ} {F : ∀ e, LaurentAt p e} (hF : LaurentCompatible F) (k : ℤ) :
    scalars p := by
  let a : ∀ n, ZMod (p^n) := fun n => match n with
    | 0 => 0
    | e+1 => (F e).coeff k
  refine ⟨a,?_⟩
  intro i j h
  cases i with
  | zero =>
    have : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim .. 
  | succ e =>
    cases j with
    | zero => omega
    | succ E => exact hF e E (by omega) k

/-- A Laurent family whose Euler derivative has zero negative coefficients
at every precision has no negative coefficients at any precision. -/
theorem negative_vanish {p : ℕ} [Fact p.Prime] {F : ∀ e, LaurentAt p e}
    (hF : LaurentCompatible F)
    (hd : ∀ e (k : ℤ), k<0 → (k : Res p e)*(F e).coeff k=0)
    (e : ℕ) (k : ℤ) (hk : k<0) : (F e).coeff k=0 := by
  let a := scalarAt hF k
  have hz : (k:ℤ_[p]) * coeffLimit a = 0 := by
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    cases n with
    | zero =>
      have : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
      exact Subsingleton.elim ..
    | succ d =>
      rw [map_mul,map_intCast,limit_spec,map_zero]
      exact hd d k hk
  have hzero := (mul_eq_zero.mp hz).resolve_left (Int.cast_ne_zero.mpr (by omega))
  change a.val (e+1) = 0
  rw [←limit_spec,hzero,map_zero]

def regularPart {p : ℕ} [Fact p.Prime] {F : ∀ e, LaurentAt p e}
    (hF : LaurentCompatible F) : PowerSeries ℤ_[p] :=
  mk fun n => coeffLimit (scalarAt hF n)

theorem regularPart_coeff {p : ℕ} [Fact p.Prime] {F : ∀ e, LaurentAt p e}
    (hF : LaurentCompatible F) (e n : ℕ) :
    PadicInt.toZModPow (e+1) (coeff n (regularPart hF)) = (F e).coeff n := by
  rw [regularPart,coeff_mk]
  exact limit_spec (scalarAt hF n) (e+1)

end
end A372214.Cyclotomic

-- SymmetricCoordinate

namespace A372214.Symmetric
open PowerSeries
noncomputable section
variable {R : Type*} [CommRing R]

private def den : PowerSeries R := (1+X)^4 + (1+X)^2 + 1

private lemma cc_den : constantCoeff (den : PowerSeries R) = 3 := by
  simp [den, constantCoeff_X]
  norm_num

private def parameter (h3 : IsUnit (3:R)) : PowerSeries R :=
  X*((2+X)*(1+X)*den.invOfUnit h3.unit)

private lemma cc_param (h3 : IsUnit (3:R)) : constantCoeff (parameter h3)=0 := by
  simp [parameter,constantCoeff_X]

private lemma linear_param (h2 : IsUnit (2:R)) (h3 : IsUnit (3:R)) :
    IsUnit (coeff 1 (parameter h3)) := by
  simpa [parameter,coeff_one_mul,coeff_one_X,constantCoeff_X,constantCoeff_invOfUnit,map_ofNat] using h2.mul h3.unit⁻¹.isUnit

def rootMinusOne (h2 : IsUnit (2:R)) (h3 : IsUnit (3:R)) : PowerSeries R :=
  (parameter h3).substInvOfIsUnit (linear_param h2 h3)

def w (h2 : IsUnit (2:R)) (h3 : IsUnit (3:R)) : PowerSeries R := 1+rootMinusOne h2 h3

def z (h2 : IsUnit (2:R)) (h3 : IsUnit (3:R)) : PowerSeries R := (w h2 h3)^2

theorem cc_w (h2 : IsUnit (2:R)) (h3 : IsUnit (3:R)) :
    constantCoeff (w h2 h3)=1 := by
  simp [w,rootMinusOne,constantCoeff_substInvOfIsUnit]

theorem cc_z (h2 : IsUnit (2:R)) (h3 : IsUnit (3:R)) :
    constantCoeff (z h2 h3)=1 := by simp [z,cc_w]

/-- With s the formal indeterminate, s(z²+z+1)=(z-1)√z. -/
theorem branch (h2 : IsUnit (2:R)) (h3 : IsUnit (3:R)) :
    X*((z h2 h3)^2 + z h2 h3 + 1)=(z h2 h3-1)*w h2 h3 := by
  let t := rootMinusOne h2 h3
  have ht : HasSubst t := HasSubst.substInvOfIsUnit ..
  let g := substAlgHom (R := R) ht (S := R)
  have hg : g (parameter h3) = X := by
    dsimp only [g]
    rw [coe_substAlgHom]
    exact subst_substInvOfIsUnit_right _ (cc_param h3) (linear_param h2 h3)
  have hprod : parameter h3 * den = X*(2+X)*(1+X) := by
    unfold parameter
    simp only [mul_assoc,invOfUnit_mul _ _ (cc_den.trans h3.unit_spec.symm),mul_one]
  have hh := congrArg g hprod
  simp only [map_mul, hg,den,map_add,map_pow,map_one,map_ofNat,substAlgHom_X,g] at hh
  change X*(((1+t)^2)^2+(1+t)^2+1) = ((1+t)^2-1)*(1+t)
  linear_combination hh

theorem linear_z (h2 : IsUnit (2:R)) (h3 : IsUnit (3:R)) : coeff 1 (z h2 h3)=3 := by
  have hh := congrArg (coeff 1) (branch h2 h3)
  simp [coeff_one_mul,cc_z,cc_w] at hh
  linear_combination -hh

end
end A372214.Symmetric

-- LaurentCalculus

namespace A372214.Cyclotomic
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S]

def mapL (g : R →+* S) : LaurentSeries R →+* LaurentSeries S where
  toFun x := x.map g
  map_zero' := HahnSeries.map_zero g.toZeroHom
  map_one' := HahnSeries.map_one g.toMonoidWithZeroHom
  map_add' _ _ := HahnSeries.map_add g.toAddMonoidHom
  map_mul' _ _ := HahnSeries.map_mul g.toNonUnitalRingHom

@[simp] theorem coeff_mapL (g : R →+* S) (F : LaurentSeries R) (k : ℤ) :
    (mapL g F).coeff k = g (F.coeff k) := rfl

def eulerL (F : LaurentSeries R) : LaurentSeries R where
  coeff k := (k:R)*F.coeff k
  isPWO_support' := F.isPWO_support.mono (by
    intro k hk hzero
    exact hk (by simp [hzero]))

@[simp] theorem coeff_eulerL (F : LaurentSeries R) (k : ℤ) :
    (eulerL F).coeff k = (k:R)*F.coeff k := rfl

private lemma support_eulerL (F : LaurentSeries R) :
    (eulerL F).support ⊆ F.support := by
  intro k hk hz
  exact hk (by simp [hz])

lemma eulerL_add (F G : LaurentSeries R) : eulerL (F+G)=eulerL F+eulerL G := by
  ext k
  simp [mul_add]

lemma eulerL_mul (F G : LaurentSeries R) :
    eulerL (F*G)=eulerL F*G+F*eulerL G := by
  classical
  ext k
  rw [coeff_eulerL,HahnSeries.coeff_add,HahnSeries.coeff_mul,
    HahnSeries.coeff_mul_left' F.isPWO_support (support_eulerL F),
    HahnSeries.coeff_mul_right' G.isPWO_support (support_eulerL G),
    Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ij hij
  have he : ij.1+ij.2=k := (Finset.mem_antidiagonal.mp hij).2.2
  rw [←he,Int.cast_add,coeff_eulerL,coeff_eulerL]
  ring

def laurentRing (p : ℕ) : Subring (∀ e, LaurentAt p e) where
  carrier := { F | LaurentCompatible F }
  zero_mem' := by intro e E h k; simp
  one_mem' := by
    intro e E h k
    exact congrArg (fun v : LaurentAt p e => v.coeff k) (map_one (mapL (reduce p e E h)))
  add_mem' := by intro a b ha hb e E h k; exact (map_add ..).trans (congrArg₂ _ (ha e E h k) (hb e E h k))
  neg_mem' := by intro a ha e E h k; exact (map_neg ..).trans (congrArg _ (ha e E h k))
  mul_mem' := by
    intro a b ha hb e E h k
    have ha' : mapL (reduce p e E h) (a E) = a e := HahnSeries.ext (funext (ha e E h))
    have hb' : mapL (reduce p e E h) (b E) = b e := HahnSeries.ext (funext (hb e E h))
    exact congrArg (fun v : LaurentAt p e => v.coeff k) ((map_mul ..).trans (congrArg₂ (·*·) ha' hb'))

def euler {p : ℕ} (F : laurentRing p) : laurentRing p :=
  ⟨fun e => eulerL (F.val e), by
    intro e E h k
    simp only [coeff_eulerL,map_mul,map_intCast,F.property e E h k]⟩

lemma euler_add {p : ℕ} (F G : laurentRing p) : euler (F+G) = euler F+euler G :=
  Subtype.ext (funext fun e => eulerL_add (F.val e) (G.val e))

lemma euler_mul {p : ℕ} (F G : laurentRing p) : euler (F*G) = euler F*G+F*euler G :=
  Subtype.ext (funext fun e => eulerL_mul (F.val e) (G.val e))

end
end A372214.Cyclotomic

-- BranchLocalization

namespace A372214.Cyclotomic
open PowerSeries HahnSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem padic_unit_of_lt {k : ℕ} (hk : 0<k) (hlt : k<p) : IsUnit (k:ℤ_[p]) := by
  by_contra h
  obtain ⟨v,hv⟩ := (PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp h)
  have hmod := congrArg PadicInt.toZMod hv
  simp only [map_natCast,map_mul,ZMod.natCast_self,zero_mul] at hmod
  exact (Nat.not_dvd_of_pos_of_lt hk hlt) ((ZMod.natCast_eq_zero_iff ..).mp hmod)

def branchZ (hp : 5≤p) : PowerSeries ℤ_[p] :=
  A372214.Symmetric.z (by exact_mod_cast padic_unit_of_lt (p:=p) (k:=2) (by decide) (by omega))
    (by exact_mod_cast padic_unit_of_lt (p:=p) (k:=3) (by decide) (by omega))

abbrev place (e : ℕ) : PowerSeries ℤ_[p] →+* LaurentAt p e :=
  (ofPowerSeries ℤ _).comp (PowerSeries.map (PadicInt.toZModPow (e+1)))

lemma neg_coeff_regular {R : Type*} [CommRing R] (F : PowerSeries R) {k : ℤ} (hk : k<0) :
    ((ofPowerSeries ℤ R) F).coeff k=0 := by
  rw [ofPowerSeries_apply]
  apply embDomain_of_notMem_range
  intro ⟨n,hn⟩
  change (n:ℤ)=k at hn
  omega

lemma place_compatible (F : PowerSeries ℤ_[p]) :
    LaurentCompatible (fun e => place e F) := by
  intro e E h k
  by_cases hk : k<0
  · simp only [place,RingHom.comp_apply,neg_coeff_regular _ hk,map_zero]
  · lift k to ℕ using (by omega) with k
    simp only [place,RingHom.comp_apply,ofPowerSeries_apply_coeff,PowerSeries.coeff_map]
    exact DFunLike.congr_fun (PadicInt.zmod_cast_comp_toZModPow _ _ (Nat.succ_le_succ h)) _

lemma local_unit {R : Type*} [CommRing R] (F : PowerSeries R)
    (hc : constantCoeff F=0) (hl : IsUnit (coeff 1 F)) :
    IsUnit (ofPowerSeries ℤ R F) := by
  obtain ⟨V,h⟩ := X_dvd_iff.mpr hc
  have hv : IsUnit V := isUnit_iff_constantCoeff.mpr (by simpa [h,coeff_one_mul] using hl)
  rw [h,map_mul,ofPowerSeries_X]
  apply IsUnit.mul _ (hv.map _)
  apply isUnit_iff_exists_inv.mpr
  refine ⟨single (-1:ℤ) (1:R),?_⟩
  rw [single_mul_single]
  norm_num

lemma coeff_one_pow_at_one {R : Type*} [CommRing R] (F : PowerSeries R) (hc : constantCoeff F=1)
    (a : ℕ) : coeff 1 (F^a) = (a:R)*coeff 1 F := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ,coeff_one_mul,ih]; simp [hc]; ring

lemma branch_den_unit (hp : 5≤p) (a : ℕ) (ha : 0<a) (hap : a<p) (e m : ℕ) :
    IsUnit (1-(place e (branchZ hp)^a)^(p^m)) := by
  let c := PadicInt.toZModPow (p:=p) (e+1)
  let Z := branchZ hp
  have cc : constantCoeff Z=1 := A372214.Symmetric.cc_z _ _
  have lin : coeff 1 Z=3 := A372214.Symmetric.linear_z _ _
  apply denominator_unit Fact.out
  · refine ⟨e+1,?_⟩
    have h : (p:Res p e)^(e+1)=0 := by rw [←Nat.cast_pow]; exact ZMod.natCast_self _
    simpa only [map_pow,map_natCast,map_zero] using congrArg (HahnSeries.C (Γ:=ℤ)) h
  · change IsUnit (1-(place e Z)^a)
    rw [←map_pow, ←map_one (place e), ←map_sub]
    change IsUnit (ofPowerSeries ℤ _ (PowerSeries.map c (1-Z^a)))
    apply local_unit
    · rw [←coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_map,coeff_zero_eq_constantCoeff_apply]
      simp [cc]
    · have hl : IsUnit (coeff 1 (1-Z^a)) := by
        simpa [coeff_one_pow_at_one Z cc,lin] using
          ((padic_unit_of_lt ha hap).mul (show IsUnit (3:ℤ_[p]) by
            exact_mod_cast padic_unit_of_lt (p:=p) (k:=3) (by decide) (by omega))).neg
      rw [PowerSeries.coeff_map]
      exact hl.map c

def branchFraction (hp : 5≤p) (a : ℕ) (ha : 0<a) (hap : a<p) (j : ℕ) : laurentRing p := by
  let Z := branchZ hp
  let v (e : ℕ) := evaluate p e j (HahnSeries.C (Γ:=ℤ)) ((place e Z)^a)
    (branch_den_unit hp a ha hap e (e+1))
  refine ⟨v,?_⟩
  intro e E h k
  let g := mapL (reduce p e E h)
  have hz : g (place E Z) = place e Z := HahnSeries.ext (funext (place_compatible Z e E h))
  have hza : g ((place E Z)^a) = (place e Z)^a := by rw [map_pow,hz]
  have hc : g.comp (HahnSeries.C (Γ:=ℤ)) = (HahnSeries.C (Γ:=ℤ)).comp (reduce p e E h) := by
    ext c : 1
    exact HahnSeries.map_C c _
  have he := eval_compatible Fact.out h j _ _ g hc ((place E Z)^a)
    (branch_den_unit hp a ha hap E (E+1)) (hza ▸ branch_den_unit hp a ha hap e (e+1))
  simp only [hza] at he
  exact congrArg (fun u : LaurentAt p e => u.coeff k) he

end
end A372214.Cyclotomic

-- FormalPrimitive

namespace A372214.Primitive
open PowerSeries
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def integral (F : PowerSeries K) : PowerSeries K :=
  mk fun n => coeff n F / (n:K)

theorem theta_integral (F : PowerSeries K) (hF : constantCoeff F=0) :
    Cyclotomic.theta (integral F)=F := by
  ext n
  simp only [Cyclotomic.theta,integral,coeff_mk]
  cases n with
  | zero => simpa [coeff_zero_eq_constantCoeff_apply] using hF.symm
  | succ n => field_simp

theorem integral_unique {F A : PowerSeries K} (hz : constantCoeff A=0)
    (h : Cyclotomic.theta A=F) : integral F=A := by
  subst F
  ext n
  simp only [integral,Cyclotomic.theta,coeff_mk]
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply,hz]
  | succ n => field_simp

variable {p : ℕ} [Fact p.Prime]

def zQ (hp : 5≤p) : PowerSeries ℚ_[p] :=
  PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (Cyclotomic.branchZ hp)

lemma cc_zQ (hp : 5≤p) : constantCoeff (zQ hp)=1 := by
  rw [←coeff_zero_eq_constantCoeff_apply,zQ,coeff_map,coeff_zero_eq_constantCoeff_apply]
  simp [Cyclotomic.branchZ,Symmetric.cc_z]

def logZ (hp : 5≤p) : PowerSeries ℚ_[p] := logOf (zQ hp)

def defect (hp : 5≤p) : PowerSeries ℚ_[p] :=
  logZ hp - C ((p:ℚ_[p])⁻¹) * expand p (Fact.out : p.Prime).ne_zero (logZ hp)

lemma cc_defect (hp : 5≤p) : constantCoeff (defect hp)=0 := by
  have hl : constantCoeff (logZ hp)=0 := constantCoeff_logOf (cc_zQ hp)
  have he : constantCoeff (expand p (Fact.out : p.Prime).ne_zero (logZ hp))=0 := by
    rw [←coeff_zero_eq_constantCoeff_apply,coeff_expand,if_pos (dvd_zero _),Nat.zero_div,
      coeff_zero_eq_constantCoeff_apply,hl]
  simp [defect,hl,he]

def canonical (hp : 5≤p) := integral (defect hp)

theorem theta_canonical (hp : 5≤p) :
    Cyclotomic.theta (canonical hp)=defect hp :=
  theta_integral _ (cc_defect hp)

theorem canonical_zero (hp : 5≤p) : constantCoeff (canonical hp)=0 := by
  rw [←coeff_zero_eq_constantCoeff_apply,canonical,integral,coeff_mk]
  simp

end
end A372214.Primitive

-- FramingCalculus

/-! Formal Euler-derivative rules adapted from the local proof of OEIS A372215. -/
namespace A372214.Framing
open PowerSeries Finset A372214.Cyclotomic
noncomputable section
variable {R : Type*} [CommRing R]
@[simp] theorem coeff_theta (A : R⟦X⟧) (n : ℕ) : coeff n (theta A) = n * coeff n A := by
  simp [theta]

theorem theta_add (A B : R⟦X⟧) : theta (A + B) = theta A + theta B := by
  ext n; simp [mul_add]

theorem theta_sub (A B : R⟦X⟧) : theta (A - B) = theta A - theta B := by
  ext n; simp [mul_sub]

theorem theta_smul (c : R) (A : R⟦X⟧) : theta (c • A) = c • theta A := by
  ext n; simp; ring

theorem theta_sum {ι : Type*} (s : Finset ι) (f : ι → R⟦X⟧) :
    theta (∑ i ∈ s, f i) = ∑ i ∈ s, theta (f i) := by
  ext n; simp [Finset.mul_sum]

theorem theta_C (c : R) : theta (C c) = 0 := by
  ext n; simp only [coeff_theta, coeff_C, map_zero]; split_ifs with h <;> simp [h]

theorem theta_one : theta (1 : R⟦X⟧) = 0 := by
  simpa using theta_C (R := R) 1

theorem theta_X : theta (X : R⟦X⟧) = X := by
  ext n; simp only [coeff_theta, coeff_X]; split_ifs with h <;> simp [h]

theorem theta_mul (A B : R⟦X⟧) : theta (A * B) = theta A * B + A * theta B := by
  ext n
  simp only [coeff_theta, map_add, coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [← hx]; push_cast; ring

theorem theta_pow (A : R⟦X⟧) (n : ℕ) :
    theta (A ^ (n + 1)) = ((n + 1 : ℕ) : R⟦X⟧) * A ^ n * theta A := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, theta_mul, ih]; push_cast; ring

theorem theta_expand (A : R⟦X⟧) :
    ∀ (p : ℕ) (hp : p ≠ 0), theta (expand p hp A) = (p : R⟦X⟧) * expand p hp (theta A) := by
  intro p hp
  ext n
  rw [coeff_theta, coeff_expand, ← map_natCast (C (R := R)), coeff_C_mul, coeff_expand]
  split_ifs with h
  · rw [coeff_theta]
    obtain ⟨m, rfl⟩ := h
    rw [Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hp)]
    push_cast; ring
  · ring

def HasLD (u : R⟦X⟧ˣ) (L : R⟦X⟧) : Prop := theta (u : R⟦X⟧) = L * u

theorem HasLD.congr {u : R⟦X⟧ˣ} {L M : R⟦X⟧} (hu : HasLD u L) (h : L = M) : HasLD u M :=
  h ▸ hu

theorem HasLD.mul {u v : R⟦X⟧ˣ} {L M : R⟦X⟧} (hu : HasLD u L) (hv : HasLD v M) :
    HasLD (u * v) (L + M) := by
  unfold HasLD at hu hv ⊢
  rw [Units.val_mul, theta_mul, hu, hv]; ring

theorem HasLD.inv {u : R⟦X⟧ˣ} {L : R⟦X⟧} (hu : HasLD u L) : HasLD u⁻¹ (-L) := by
  unfold HasLD at hu ⊢
  have h1 : theta ((u : R⟦X⟧) * ((u⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) = 0 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, theta_one]
  rw [theta_mul, hu] at h1
  have h2 : (u : R⟦X⟧) * (theta ((u⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) + L * ((u⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) = 0 := by
    linear_combination h1
  have h3 := congrArg (((u⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) * ·) h2
  simp only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, mul_zero] at h3
  linear_combination h3

theorem HasLD.pow {u : R⟦X⟧ˣ} {L : R⟦X⟧} (hu : HasLD u L) (n : ℕ) :
    HasLD (u ^ n) ((n : R⟦X⟧) * L) := by
  induction n with
  | zero => simp [HasLD, theta_one]
  | succ n ih =>
    rw [pow_succ]
    refine (ih.mul hu).congr ?_
    push_cast; ring

theorem HasLD.zpow {u : R⟦X⟧ˣ} {L : R⟦X⟧} (hu : HasLD u L) (k : ℤ) :
    HasLD (u ^ k) ((k : R⟦X⟧) * L) := by
  cases k with
  | ofNat n => simpa using hu.pow n
  | negSucc n =>
    rw [zpow_negSucc, pow_succ]
    refine (((hu.pow n).mul hu).inv).congr ?_
    push_cast; ring

noncomputable def exU (p : ℕ) (hp : p ≠ 0) : R⟦X⟧ˣ →* R⟦X⟧ˣ :=
  Units.map (expand p hp).toRingHom.toMonoidHom

@[simp] theorem val_exU (p : ℕ) (hp : p ≠ 0) (u : R⟦X⟧ˣ) :
    ((exU p hp u : R⟦X⟧ˣ) : R⟦X⟧) = expand p hp u := rfl

theorem HasLD.expand (p : ℕ) (hp : p ≠ 0) {u : R⟦X⟧ˣ} {L : R⟦X⟧} (hu : HasLD u L) :
    HasLD (exU p hp u) ((p : R⟦X⟧) * PowerSeries.expand p hp L) := by
  unfold HasLD at hu ⊢
  rw [val_exU, theta_expand _ p hp, hu, map_mul]; ring


lemma theta_deriv (F : PowerSeries R) : theta F=X*derivative R F := by
  ext n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply,theta,constantCoeff_X]
  | succ n =>
    rw [coeff_theta,←pow_one (X : PowerSeries R),coeff_X_pow_mul',if_pos (by omega)]
    simp [coeff_derivative,mul_comm]

lemma cc_subst_eq {t : PowerSeries R} (ht : constantCoeff t=0) (F : PowerSeries R) :
    constantCoeff (subst t F)=constantCoeff F := by
  have hg : HasSubst t := HasSubst.of_constantCoeff_zero ht
  have h := constantCoeff_subst_eq_zero (show MvPowerSeries.constantCoeff t=0 from ht)
    (F-C (constantCoeff F)) (by simp)
  change constantCoeff (subst t (F-C (constantCoeff F)))=0 at h
  rw [subst_sub hg,subst_C,map_sub] at h
  change constantCoeff (subst t F) - constantCoeff (C (constantCoeff F)) = 0 at h
  simpa using sub_eq_zero.mp h

lemma subst_const {t : PowerSeries R} (_ht : HasSubst t) (c : R) :
    subst t (C c)=C c := by
  exact PowerSeries.subst_C c

lemma theta_eq_zero [IsDomain R] [CharZero R] {F : PowerSeries R} (h : theta F=0) :
    F=C (constantCoeff F) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    have hn := congrArg (coeff (n+1)) h
    simp only [coeff_theta,map_zero,mul_eq_zero] at hn
    simpa using hn.resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))

lemma ld_unique [IsDomain R] [CharZero R] {u v : (PowerSeries R)ˣ} {L : PowerSeries R}
    (hu : HasLD u L) (hv : HasLD v L) (hc : constantCoeff (u:PowerSeries R)=constantCoeff (v:PowerSeries R)) :
    u=v := by
  have hld := hu.mul hv.inv
  have hzero : theta ((u*v⁻¹ : (PowerSeries R)ˣ):PowerSeries R)=0 := by
    simpa [HasLD] using hld
  have eq := theta_eq_zero hzero
  have hone : constantCoeff ((u*v⁻¹ : (PowerSeries R)ˣ):PowerSeries R)=1 := by
    rw [Units.val_mul,map_mul,hc,←map_mul,v.mul_inv,map_one]
  rw [hone,map_one] at eq
  apply mul_right_cancel (b:=v⁻¹)
  apply Units.ext
  simpa using eq

end
end A372214.Framing

-- FramingResidue

namespace A372214.Framing
open PowerSeries Finset A372214.Cyclotomic
noncomputable section
variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
/-- Finite truncation, from the local A372215 proof. -/
lemma trunc_eq {R : Type*} [CommRing R] (A : R⟦X⟧) (N : ℕ) :
    ∃ Rr : R⟦X⟧, A = (∑ i ∈ range (N + 1), C (coeff i A) * X ^ i) + X ^ (N + 1) * Rr := by
  refine ⟨PowerSeries.mk fun k => coeff (k + (N + 1)) A, ?_⟩
  ext n
  rw [map_add, map_sum]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hn : n < N + 1
  · have hzero : coeff n (X ^ (N + 1) * PowerSeries.mk fun k => coeff (k + (N + 1)) A) = 0 :=
      (X_pow_dvd_iff.mp (dvd_mul_right _ _)) n hn
    rw [hzero, add_zero, Finset.sum_eq_single n]
    · simp
    · intro i _ hne; simp [Ne.symm hne]
    · intro hnot; exfalso; exact hnot (mem_range.mpr hn)
  · have hge : N + 1 ≤ n := by omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
    have hc : coeff (N + 1 + k) (X ^ (N + 1) * PowerSeries.mk fun m => coeff (m + (N + 1)) A) =
        coeff (k + (N + 1)) A := by
      rw [coeff_mul]
      have hsingle : ∀ x ∈ antidiagonal (N + 1 + k),
          x ≠ (N + 1, k) → coeff x.1 (X ^ (N + 1) : R⟦X⟧) *
            coeff x.2 (PowerSeries.mk fun m => coeff (m + (N + 1)) A) = 0 := by
        intro x hx hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        rw [coeff_X_pow]
        split_ifs with h1
        · exfalso; apply hne; ext <;> [exact h1; omega]
        · ring
      rw [Finset.sum_eq_single (N + 1, k) (fun x hx hne => hsingle x hx hne) (by
        intro hnot; exfalso; apply hnot
        rw [Finset.HasAntidiagonal.mem_antidiagonal])]
      simp [coeff_X_pow]
    have hsum0 : (∑ i ∈ range (N + 1), if N + 1 + k = i then coeff i A else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [mem_range] at hi
      simp [show N + 1 + k ≠ i by omega]
    rw [hsum0, zero_add, hc, add_comm k (N + 1)]


lemma substitute_coeff (U : (PowerSeries R)ˣ) (b t F : (PowerSeries R)) (n : ℕ) (hu : HasLD U b)
    (h0 : constantCoeff t=0) (hb : constantCoeff b=0) (he : t*(U:(PowerSeries R))=X) :
    coeff n (subst t F*((U:(PowerSeries R))^n*(1-b)))=coeff n F := by
  let ht : HasSubst t := HasSubst.of_constantCoeff_zero h0
  let g := substAlgHom (R:=R) ht
  let W := (U:(PowerSeries R))^n*(1-b)
  obtain ⟨T,hT⟩ := trunc_eq F n
  have hgp : g X=t := substAlgHom_X ht
  have hgc (r:R) : g (C r)=C r := by
    dsimp only [g]; rw [coe_substAlgHom]; exact subst_C r
  have hterm (i : ℕ) (hi : i≤n) :
      coeff n (g (C (coeff i F)*X^i)*W)=if i=n then coeff n F else 0 := by
    rw [map_mul g,hgc,map_pow g,hgp,mul_assoc,coeff_C_mul]
    have hh : t^i*W=X^i*((U:(PowerSeries R))^(n-i)*(1-b)) := by
      dsimp only [W]
      conv_lhs => rw [show n=i+(n-i) by omega,pow_add]
      rw [←he,mul_pow]
      ring
    rw [hh,coeff_X_pow_mul',if_pos hi]
    by_cases h : i=n
    · subst i; simp [hb]
    · rw [if_neg h]
      suffices coeff (n-i) ((U:(PowerSeries R))^(n-i)*(1-b))=0 by rw [this,mul_zero]
      have hld := hu.pow (n-i)
      have eq := congrArg (coeff (n-i)) hld
      change coeff (n-i) (theta ((U:(PowerSeries R))^(n-i)))=coeff (n-i) (((n-i:ℕ):(PowerSeries R))*b*(U:(PowerSeries R))^(n-i)) at eq
      rw [coeff_theta,←map_natCast (C (R:=R)),mul_assoc,coeff_C_mul] at eq
      have hn : ((n-i:ℕ):R)≠0 := Nat.cast_ne_zero.mpr (by omega)
      have hc := mul_left_cancel₀ hn eq
      rw [mul_sub,mul_one,mul_comm _ b,map_sub,hc,sub_self]
  rw [←coe_substAlgHom (R:=R) ht]
  change coeff n (g F*W)=_
  have htail : coeff n (g (X^(n+1)*T)*W)=0 := by
    apply (X_pow_dvd_iff.mp _) n (by omega : n<n+1)
    rw [map_mul,map_pow,hgp]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (X_dvd_iff.mpr h0) _) _) _
  conv_lhs => rw [hT,map_add,add_mul,map_add,htail,add_zero,map_sum,sum_mul,map_sum]
  rw [sum_congr rfl (fun i hi => hterm i (by have := mem_range.mp hi; omega))]
  simp

lemma framed_ld_coeff (U V : (PowerSeries R)ˣ) (b c t : (PowerSeries R)) (hU : HasLD U b) (hV : HasLD V c)
    (ht0 : constantCoeff t=0) (hb0 : constantCoeff b=0)
    (ht : t*(U:(PowerSeries R))=X) (hVt : subst t (V:(PowerSeries R))=U) (n : ℕ) (hn : 0<n) :
    coeff n c=coeff n ((U:(PowerSeries R))^n) := by
  let hs := HasSubst.of_constantCoeff_zero' ht0
  have he := congrArg theta ht
  rw [theta_mul,hU,theta_X,←ht] at he
  have htd : theta t=t*(1-b) := by
    apply U.isUnit.mul_left_cancel
    linear_combination he
  have hc := congrArg (subst t) hV
  rw [theta_deriv,subst_mul hs,subst_X hs,subst_mul hs,hVt] at hc
  have he' := congrArg (derivative R) hVt
  rw [derivative_subst hs] at he'
  have hb' : b=(subst t c)*(1-b) := by
    apply U.isUnit.mul_right_cancel
    calc
      b*(U:(PowerSeries R))=X*derivative R (U:(PowerSeries R)) := hU.symm.trans (theta_deriv _)
      _=theta t * subst t (derivative R (V:(PowerSeries R))) := by rw [←he',theta_deriv]; ring
      _=subst t c*(1-b)*(U:(PowerSeries R)) := by rw [htd]; linear_combination (1-b)*hc
  rw [←substitute_coeff U b t c n hU ht0 hb0 ht]
  rw [show subst t c*((U:(PowerSeries R))^n*(1-b))=((subst t c)*(1-b))*(U:(PowerSeries R))^n by ring,←hb']
  have eq := congrArg (coeff n) (hU.pow n)
  change coeff n (theta ((U:(PowerSeries R))^n))=coeff n ((n:(PowerSeries R))*b*(U:(PowerSeries R))^n) at eq
  rw [coeff_theta,←map_natCast (C (R:=R)),mul_assoc,coeff_C_mul] at eq
  exact (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne') eq).symm

end
end A372214.Framing

-- IntegralExponential

namespace A372214.Primitive
open PowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

lemma unit_of_not_dvd {k : ℕ} (hk : ¬p∣k) : IsUnit (k:ℤ_[p]) := by
  by_contra h
  obtain ⟨w,hw⟩ := (PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp h)
  have hm := congrArg PadicInt.toZMod hw
  simp only [map_natCast,map_mul,ZMod.natCast_self,zero_mul] at hm
  exact hk ((ZMod.natCast_eq_zero_iff ..).mp hm)

lemma factorial_divides (hp : 5≤p) (N : ℤ_[p]) (hN : (p:ℤ_[p])∣N) (j : ℕ) :
    (((j+2).factorial:ℕ):ℤ_[p]) ∣ N^j := by
  let k := (j+2).factorial
  let v := padicValNat p k
  have hk : k≠0 := Nat.factorial_ne_zero _
  obtain ⟨u,hu⟩ := (pow_padicValNat_dvd (p:=p) (n:=k))
  have hunit : ¬p∣u := by
    intro hd
    apply pow_succ_padicValNat_not_dvd hk (p:=p)
    rw [pow_succ]
    exact (Nat.mul_dvd_mul_left _ hd).trans (dvd_of_eq hu.symm)
  have hval := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (n:=j+2) (by omega)
  have hb := Nat.mul_le_mul_right (padicValNat p k) (show 4≤p-1 by omega)
  have hv : v≤j := by dsimp [v,k] at *; omega
  have hcast : (k:ℤ_[p])=(p:ℤ_[p])^v*(u:ℤ_[p]) := by exact_mod_cast hu
  change (k:ℤ_[p]) ∣ _
  rw [hcast]
  have h : (p:ℤ_[p])^v∣N^j := (pow_dvd_pow _ hv).trans (pow_dvd_pow_of_dvd hN _)
  obtain ⟨t,ht⟩ := h
  let uU := (unit_of_not_dvd hunit).unit
  refine ⟨↑uU⁻¹*t,?_⟩
  change N^j=(p:ℤ_[p])^v*↑uU*(↑uU⁻¹*t)
  simp [mul_assoc,←mul_assoc (uU:ℤ_[p]),ht]

def expTail (hp : 5≤p) (N : ℤ_[p]) (hN : (p:ℤ_[p])∣N) (j : ℕ) : ℤ_[p] :=
  (factorial_divides hp N hN j).choose

def expCoeff (hp : 5≤p) (N : ℤ_[p]) (hN : (p:ℤ_[p])∣N) : ℕ → ℤ_[p]
  | 0 => 1
  | 1 => N
  | j+2 => N^2*expTail hp N hN j

lemma factorial_mul_coeff (hp : 5≤p) (N : ℤ_[p]) (hN : (p:ℤ_[p])∣N) (k : ℕ) :
    (k.factorial:ℤ_[p])*expCoeff hp N hN k = N^k := by
  match k with
  | 0 | 1 => simp [expCoeff]
  | j+2 =>
    have h := (factorial_divides hp N hN j).choose_spec
    change N^j = _ * expTail hp N hN j at h
    rw [pow_add,h]
    simp [expCoeff]
    ring

def smallExp (hp : 5≤p) (N : ℤ_[p]) (hN : (p:ℤ_[p])∣N) : PowerSeries ℤ_[p] :=
  mk (expCoeff hp N hN)

theorem deriv_smallExp (hp : 5≤p) (N : ℤ_[p]) (hN : (p:ℤ_[p])∣N) :
    derivative _ (smallExp hp N hN)=C N*smallExp hp N hN := by
  ext k
  simp only [coeff_derivative,smallExp,coeff_mk,coeff_C_mul]
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k) :
      (k.factorial:ℤ_[p])≠0)
  have hs := factorial_mul_coeff hp N hN (k+1)
  rw [Nat.factorial_succ,Nat.cast_mul,pow_succ] at hs
  have h := factorial_mul_coeff hp N hN k
  push_cast at hs
  linear_combination hs-N*h

theorem expand_smallExp (hp : 5≤p) (N : ℤ_[p]) (hN : (p:ℤ_[p])∣N) :
    smallExp hp N hN = 1+C N*X+C (N^2)*(X^2*mk (expTail hp N hN)) := by
  ext k
  match k with
  | 0 => simp [smallExp,expCoeff,constantCoeff_X]
  | 1 => simp [smallExp,expCoeff,coeff_X_pow_mul',coeff_one_mul]
  | k+2 => simp [-map_pow,smallExp,expCoeff,coeff_X_pow_mul',coeff_one]

end
end A372214.Primitive

-- QuadraticDiagonal

namespace A372214.Framing
open PowerSeries A372214.Cyclotomic A372214.Primitive
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def Bounded (U : (PowerSeries (ℤ_[p]))ˣ) : Prop :=
  ∃ b A : (PowerSeries (ℤ_[p])), HasLD U b ∧ theta (theta A) = b-expand p (Fact.out : p.Prime).ne_zero b

lemma datum_of_coeff {U : (PowerSeries (ℤ_[p]))ˣ} {b : (PowerSeries (ℤ_[p]))} (h : HasLD U b)
    (hd : ∀ M : ℕ, 0<M → ((p*M:ℕ):(ℤ_[p]))^2 ∣ coeff (p*M) b - coeff M b) : Bounded U := by
  let F := b-expand p (Fact.out : p.Prime).ne_zero b
  have div (n : ℕ) : (n:(ℤ_[p]))^2 ∣ coeff n F := by
    simp only [F,map_sub,coeff_expand]
    by_cases hen : p∣n
    · obtain ⟨k,rfl⟩ := hen
      rw [if_pos (dvd_mul_right p k),Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos]
      rcases Nat.eq_zero_or_pos k with rfl|hk
      · simp
      · exact hd _ hk
    · exact ((unit_of_not_dvd hen).pow 2).dvd
  refine ⟨b,mk fun n => (div n).choose,h,?_⟩
  ext n
  simp only [coeff_theta,coeff_mk]
  simpa [F,pow_two,mul_assoc] using (div n).choose_spec.symm

lemma bounded_mul {U V : (PowerSeries (ℤ_[p]))ˣ} (hU : Bounded U) (hV : Bounded V) : Bounded (U*V) := by
  obtain ⟨b,A,hu,ha⟩ := hU
  obtain ⟨c,B,hv,hb⟩ := hV
  refine ⟨b+c,A+B,hu.mul hv,?_⟩
  rw [theta_add,theta_add,ha,hb,map_add]; ring

lemma exp_subst_ld (hp : 5≤p) (N : (ℤ_[p])) (hN : (p:(ℤ_[p]))∣N) (L : (PowerSeries (ℤ_[p]))) (hc : constantCoeff L=0) :
    theta (subst L (smallExp hp N hN))=C N*theta L*subst L (smallExp hp N hN) := by
  have ht : HasSubst L := HasSubst.of_constantCoeff_zero hc
  rw [theta_deriv,derivative_subst ht,deriv_smallExp,subst_mul ht,subst_const ht,theta_deriv]
  ring

theorem diagonal {U : (PowerSeries (ℤ_[p]))ˣ} (hp : 5≤p) (hU : Bounded U) (hc : constantCoeff (U:(PowerSeries (ℤ_[p])))=1) (M : ℕ) :
    ((p*M:ℕ):(ℤ_[p]))^2 ∣ coeff (p*M) ((U:(PowerSeries (ℤ_[p])))^(p*M))-coeff M ((U:(PowerSeries (ℤ_[p])))^M) := by
  obtain ⟨b,A,hu,ha⟩ := hU
  let n := p*M
  let N : (ℤ_[p]) := n
  have hN : (p:(ℤ_[p]))∣N := by dsimp [N,n]; simp
  let L := theta A
  have hl0 : constantCoeff L=0 := by rw [←coeff_zero_eq_constantCoeff_apply]; simp [L]
  let ht : HasSubst L := HasSubst.of_constantCoeff_zero hl0
  let S := subst L (smallExp hp N hN)
  have hs0 : constantCoeff S=1 := by rw [cc_subst_eq hl0]; simp [smallExp,expCoeff,←coeff_zero_eq_constantCoeff_apply]
  let sU := (isUnit_iff_constantCoeff.mpr (hs0 ▸ isUnit_one) : IsUnit S).unit
  have hs : HasLD sU (C N*theta L) := exp_subst_ld hp N hN L hl0
  let P := (exU p (Fact.out : p.Prime).ne_zero U)^M
  have hP : HasLD P (C N*expand p (Fact.out : p.Prime).ne_zero b) := by
    have := (hu.expand p (Fact.out : p.Prime).ne_zero).pow M
    convert this using 1
    simp [N,n]; ring
  have big : U^n=P*sU := by
    apply ld_unique (hu.pow n) ((hP.mul hs).congr ?_)
    · simp only [Units.val_pow_eq_pow_val,Units.val_mul,map_mul,map_pow,hc,one_pow]
      change _ = constantCoeff ((expand p (Fact.out : p.Prime).ne_zero (U:(PowerSeries (ℤ_[p]))))^M) * constantCoeff S
      rw [map_pow]
      rw [hs0,←coeff_zero_eq_constantCoeff_apply,coeff_expand,if_pos (dvd_zero _),Nat.zero_div,
        coeff_zero_eq_constantCoeff_apply,hc,one_pow,one_mul]
    · change C N*_+C N*theta (theta A)=_
      rw [ha]
      simp [N]; ring
  have eq : (U:(PowerSeries (ℤ_[p])))^n = (P:(PowerSeries (ℤ_[p])))*S := congrArg Units.val big
  have extP : (P:(PowerSeries (ℤ_[p])))=expand p (Fact.out : p.Prime).ne_zero ((U:(PowerSeries (ℤ_[p])))^M) := by
    simp [P]
  have hpcoeff : coeff n (P:(PowerSeries (ℤ_[p])))=coeff M ((U:(PowerSeries (ℤ_[p])))^M) := by
    rw [extP,coeff_expand,if_pos (dvd_mul_right _ _),Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos]
  have hex : ∃ T : (PowerSeries (ℤ_[p])), S=1+C N*L+C (N^2)*T := by
    refine ⟨subst L (X^2*mk (expTail hp N hN)),?_⟩
    dsimp only [S]
    rw [expand_smallExp,←coe_substAlgHom ht]
    simp only [map_add,map_one,map_mul,substAlgHom_X,coe_substAlgHom,subst_const ht]
  obtain ⟨T,hT⟩ := hex
  change N^2 ∣ coeff n ((U:(PowerSeries (ℤ_[p])))^n)-coeff M ((U:(PowerSeries (ℤ_[p])))^M)
  rw [eq,hT,←hpcoeff]
  have parts := congrArg (coeff n) (theta_mul (P:(PowerSeries (ℤ_[p]))) A)
  have hpder : theta (P:(PowerSeries (ℤ_[p])))=C N*expand p (Fact.out : p.Prime).ne_zero b*(P:(PowerSeries (ℤ_[p]))) := hP
  rw [hpder,coeff_theta,map_add] at parts
  refine ⟨coeff n ((P:(PowerSeries (ℤ_[p])))*A)-coeff n (expand p (Fact.out : p.Prime).ne_zero b*(P:(PowerSeries (ℤ_[p])))*A)+coeff n ((P:(PowerSeries (ℤ_[p])))*T),?_⟩
  rw [show (P:(PowerSeries (ℤ_[p])))*(1+C N*L+C (N^2)*T)=(P:(PowerSeries (ℤ_[p])))+C N*((P:(PowerSeries (ℤ_[p])))*L)+C (N^2)*((P:(PowerSeries (ℤ_[p])))*T) by ring,
    map_add,map_add,coeff_C_mul,coeff_C_mul]
  rw [show C N*expand p (Fact.out : p.Prime).ne_zero b*(P:(PowerSeries (ℤ_[p])))*A=C N*(expand p (Fact.out : p.Prime).ne_zero b*(P:(PowerSeries (ℤ_[p])))*A) by ring, coeff_C_mul] at parts
  change N*_= _ + coeff n ((P:(PowerSeries (ℤ_[p])))*L) at parts
  linear_combination -N*parts

end
end A372214.Framing

-- QuadraticFraming

namespace A372214.Framing
open PowerSeries A372214.Cyclotomic A372214.Primitive
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def ld {R : Type*} [CommRing R] (U : (PowerSeries R)ˣ) : PowerSeries R :=
  theta (U:PowerSeries R)*(↑U⁻¹:PowerSeries R)

lemma has_ld {R : Type*} [CommRing R] (U : (PowerSeries R)ˣ) : HasLD U (ld U) := by
  simp [HasLD,ld,mul_assoc]

lemma ld_unique_value {R : Type*} [CommRing R] (U : (PowerSeries R)ˣ) {b : PowerSeries R}
    (h : HasLD U b) : b=ld U := by
  apply U.isUnit.mul_right_cancel
  exact h.symm.trans (has_ld U)

lemma cc_ld (U : (PowerSeries (ℤ_[p]))ˣ) : constantCoeff (ld U)=0 := by
  rw [ld,map_mul,←coeff_zero_eq_constantCoeff_apply,coeff_theta]; simp

lemma bounded_inverse {U : (PowerSeries (ℤ_[p]))ˣ} (h : Bounded U) : Bounded U⁻¹ := by
  obtain ⟨b,A,hu,ha⟩ := h
  have neg (F : (PowerSeries (ℤ_[p]))) : theta (-F) = -theta F := by ext n; simp
  exact ⟨-b,-A,hu.inv,by rw [neg,neg,ha,map_neg]; ring⟩

lemma bounded_sqrt (hp : 5≤p) {U : (PowerSeries (ℤ_[p]))ˣ} (h : Bounded (U^2)) : Bounded U := by
  obtain ⟨b,A,hb,ha⟩ := h
  let t := (unit_of_not_dvd (show ¬p∣2 by intro h; have := Nat.le_of_dvd (by decide : 0<2) h; omega)).unit
  have ht : (t:(ℤ_[p]))=2 := rfl
  have hld := (has_ld U).pow 2
  have he : b = 2*ld U := (ld_unique_value _ hb).trans (ld_unique_value _ hld).symm
  have scale (F : (PowerSeries (ℤ_[p]))) : theta (C (↑t⁻¹:(ℤ_[p]))*F)=C (↑t⁻¹:(ℤ_[p]))*theta F := by
    rw [theta_mul,theta_C,zero_mul,zero_add]
  have hi : C (↑t⁻¹:(ℤ_[p]))*2 = (1:(PowerSeries (ℤ_[p]))) := by
    rw [←map_ofNat (C (R:=(ℤ_[p]))) 2, ←ht,←map_mul,t.inv_mul,map_one]
  refine ⟨ld U,C (↑t⁻¹:(ℤ_[p]))*A,has_ld U,?_⟩
  rw [scale,scale,ha,he,map_mul,map_ofNat,mul_sub,←mul_assoc,←mul_assoc,hi,one_mul,one_mul]

lemma frame {U V : (PowerSeries (ℤ_[p]))ˣ} (hp : 5≤p) (hU : Bounded U) (hc : constantCoeff (U:(PowerSeries (ℤ_[p])))=1)
    (t : (PowerSeries (ℤ_[p]))) (ht : constantCoeff t=0) (hx : t*(U:(PowerSeries (ℤ_[p])))=X) (hv : subst t (V:(PowerSeries (ℤ_[p])))=U) :
    Bounded V := by
  apply datum_of_coeff (has_ld V)
  intro M hM
  rw [framed_ld_coeff U V _ _ _ (has_ld U) (has_ld V) ht (cc_ld U) hx hv _ (Nat.mul_pos (Fact.out : p.Prime).pos hM),
    framed_ld_coeff U V _ _ _ (has_ld U) (has_ld V) ht (cc_ld U) hx hv _ hM]
  exact diagonal hp hU hc M

def cycloUnit (a : ℕ) (ha : 0<a) : (PowerSeries (ℤ_[p]))ˣ :=
  (isUnit_iff_constantCoeff.mpr (show IsUnit (constantCoeff (1-(X:(PowerSeries (ℤ_[p])))^a)) by
    simp [constantCoeff_X,zero_pow ha.ne'])).unit

lemma bounded_cyclo (a : ℕ) (ha : 0<a) (hcop : Nat.Coprime a p) :
    Bounded (cycloUnit a ha : (PowerSeries (ℤ_[p]))ˣ) := by
  let b : (PowerSeries (ℤ_[p])) := mk fun k => if 0<k ∧ a∣k then -(a:(ℤ_[p])) else 0
  have hb : HasLD (cycloUnit a ha) b := by
    change theta (1-X^a)=b*(1-X^a)
    ext k
    rw [coeff_theta,map_sub,mul_sub b,mul_one,map_sub,coeff_mul_X_pow']
    simp only [b,coeff_mk,coeff_one,coeff_X_pow]
    by_cases h : a≤k
    · rw [if_pos h]
      have hk : 0<k := by omega
      have div : a∣k-a ↔ a∣k := Nat.dvd_sub_iff_left h dvd_rfl
      by_cases he : k=a
      · subst k; simp [ha,ha.ne']
      · have hk' : 0<k-a := by omega
        simp [hk, hk.ne', hk',he, div]
    · have hka : k≠a := by omega
      by_cases hk : k=0
      · simp [hk,ha.ne']
      · have hn : ¬a∣k := fun h' => h (Nat.le_of_dvd (by omega) h')
        simp [hk,hn,h,hka]
  apply datum_of_coeff hb
  intro M hm
  have hd : a∣p*M ↔ a∣M := hcop.dvd_mul_left
  simp [b,Nat.mul_pos (Fact.out : p.Prime).pos hm,hm,hd]

end
end A372214.Framing

-- FrameCoordinate

namespace A372214.Framing
open PowerSeries
noncomputable section
variable {R : Type*} [CommRing R]

def substitution (t : (PowerSeries R)) (ht : constantCoeff t=0) : (PowerSeries R) →+* (PowerSeries R) :=
  (substAlgHom (R:=R) (HasSubst.of_constantCoeff_zero' ht)).toRingHom

lemma sub_apply (t : (PowerSeries R)) (ht : constantCoeff t=0) (A : (PowerSeries R)) :
    substitution t ht A=subst t A := by
  dsimp only [substitution,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom]
  exact congrFun (coe_substAlgHom _) _

@[simp] lemma sub_X (t : (PowerSeries R)) (ht : constantCoeff t=0) : substitution t ht X=t := by
  rw [sub_apply,subst_X (HasSubst.of_constantCoeff_zero' ht)]

def param (U : (PowerSeries R)ˣ) := X*(↑U⁻¹:(PowerSeries R))
@[simp] lemma param_zero (U : (PowerSeries R)ˣ) : constantCoeff (param U)=0 := by simp [param,constantCoeff_X]
lemma param_linear (U : (PowerSeries R)ˣ) : IsUnit (coeff 1 (param U)) := by
  simpa [param,coeff_one_mul] using U⁻¹.isUnit.map constantCoeff

def inverseParam (U : (PowerSeries R)ˣ) := (param U).substInvOfIsUnit (param_linear U)
@[simp] lemma inverse_zero (U : (PowerSeries R)ˣ) : constantCoeff (inverseParam U)=0 := constantCoeff_substInvOfIsUnit ..

def into (U : (PowerSeries R)ˣ) := substitution (param U) (param_zero U)
def out (U : (PowerSeries R)ˣ) := substitution (inverseParam U) (inverse_zero U)

@[simp] lemma into_out (U : (PowerSeries R)ˣ) (F : (PowerSeries R)) : into U (out U F)=F := by
  simp only [into,out,sub_apply]
  rw [subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' (inverse_zero U))
    (HasSubst.of_constantCoeff_zero' (param_zero U)),inverseParam,
    subst_substInvOfIsUnit_left _ (param_zero U) _,X_subst]

@[simp] lemma out_into (U : (PowerSeries R)ˣ) (F : (PowerSeries R)) : out U (into U F)=F := by
  simp only [into,out,sub_apply]
  rw [subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' (param_zero U))
    (HasSubst.of_constantCoeff_zero' (inverse_zero U)),inverseParam,
    subst_substInvOfIsUnit_right _ (param_zero U) _,X_subst]

@[simp] lemma into_X (U : (PowerSeries R)ˣ) : into U X=param U := sub_X ..
@[simp] lemma out_X (U : (PowerSeries R)ˣ) : out U X=inverseParam U := sub_X ..

def framed (U : (PowerSeries R)ˣ) := Units.map (out U).toMonoidHom U
@[simp] lemma val_framed (U : (PowerSeries R)ˣ) : (framed U:(PowerSeries R))=out U (U:(PowerSeries R)) := rfl

lemma into_inj (U : (PowerSeries R)ˣ) : Function.Injective (into U) :=
  fun _ _ h => by simpa using congrArg (out U) h

lemma param_mul (U : (PowerSeries R)ˣ) : param U*(U:(PowerSeries R))=X := by simp [param,mul_assoc]

lemma framed_cc (U : (PowerSeries R)ˣ) : constantCoeff (framed U:(PowerSeries R))=constantCoeff (U:(PowerSeries R)) := by
  rw [val_framed,out,sub_apply,cc_subst_eq (inverse_zero U)]

variable {p : ℕ} [Fact p.Prime]
lemma bounded_framed {U : (PowerSeries ℤ_[p])ˣ} (hp : 5≤p) (h : Bounded U)
    (hc : constantCoeff (U:PowerSeries ℤ_[p])=1) : Bounded (framed U) := by
  apply frame hp h hc (param U) (param_zero U) (param_mul U)
  rw [←sub_apply _ (param_zero U)]
  exact into_out U _

lemma bounded_unframe {U : (PowerSeries ℤ_[p])ˣ} (hp : 5≤p) (h : Bounded (framed U))
    (hc : constantCoeff (U:PowerSeries ℤ_[p])=1) : Bounded U := by
  have hi := bounded_inverse h
  have hc' : constantCoeff (↑((framed U)⁻¹):PowerSeries ℤ_[p])=1 := by
    have eq := congrArg constantCoeff (framed U).mul_inv
    simpa only [map_mul,framed_cc,hc,one_mul,map_one] using eq
  have ht : inverseParam U * (↑((framed U)⁻¹):PowerSeries ℤ_[p])=X := by
    have h := out_into U X
    rw [into_X,param,map_mul,out_X] at h
    exact h
  have hsub : subst (inverseParam U) (↑(U⁻¹):PowerSeries ℤ_[p])=(↑((framed U)⁻¹):PowerSeries ℤ_[p]) := by
    rw [←sub_apply _ (inverse_zero U)]
    exact congrArg Units.val (map_inv (Units.map (out U).toMonoidHom) U)
  simpa only [inv_inv] using bounded_inverse (frame hp hi hc' _ (inverse_zero U) ht hsub)

end
end A372214.Framing

-- BoundedBranch

namespace A372214.Framing
open PowerSeries A372214.Cyclotomic
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def e1 : (PowerSeries (ℤ_[p]))ˣ := cycloUnit 1 (by decide)
def plus : (PowerSeries (ℤ_[p]))ˣ := (isUnit_iff_constantCoeff.mpr (show IsUnit (constantCoeff (1+(X:(PowerSeries (ℤ_[p]))))) by simp)).unit
def phi : (PowerSeries (ℤ_[p]))ˣ := cycloUnit 3 (by decide) * ((e1:(PowerSeries (ℤ_[p]))ˣ)⁻¹)^2

lemma e1val : ((e1:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))=1-X := by change 1-X^1=_; rw [pow_one]
lemma plus_val : ((plus:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))=1+X := rfl

lemma phi_product : ((phi:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))*(1-X)=1+X+X^2 := by
  have h : (phi:(PowerSeries (ℤ_[p]))ˣ)*e1^2=cycloUnit 3 (by decide) := by simp [phi,mul_assoc]
  have eq := congrArg Units.val h
  change ((phi:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))*(((e1:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))^2)=1-X^3 at eq
  rw [e1val] at eq
  apply (show IsUnit (1-(X:(PowerSeries (ℤ_[p])))) by rw [←e1val]; exact Units.isUnit _).mul_right_cancel
  linear_combination eq

lemma phi_zero : constantCoeff ((phi:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))=1 := by
  have h := congrArg constantCoeff (phi_product (p:=p))
  simpa using h

lemma bounded_phi (hp : 5≤p) : Bounded (phi:(PowerSeries (ℤ_[p]))ˣ) := by
  have hb : Bounded (e1:(PowerSeries (ℤ_[p]))ˣ) := bounded_cyclo 1 (by decide) (by simp)
  have h3 := bounded_cyclo (p:=p) 3 (by decide) ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (by intro h; have := Nat.le_of_dvd (by decide : 0<3) h; omega)).symm
  simpa [phi,pow_two] using bounded_mul h3 (bounded_mul (bounded_inverse hb) (bounded_inverse hb))

lemma bounded_plus (hp : 5≤p) : Bounded (plus:(PowerSeries (ℤ_[p]))ˣ) := by
  have h2 := bounded_cyclo (p:=p) 2 (by decide) ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (by intro h; have := Nat.le_of_dvd (by decide : 0<2) h; omega)).symm
  have eq : (plus:(PowerSeries (ℤ_[p]))ˣ) = cycloUnit 2 (by decide)*e1⁻¹ := by
    apply mul_right_cancel (b:=e1)
    rw [mul_assoc,inv_mul_cancel,mul_one]
    apply Units.ext
    change (1+X)*((e1:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))=1-X^2
    rw [e1val]; ring
  rw [eq]
  exact bounded_mul h2 (bounded_inverse (bounded_cyclo 1 (by decide) (by simp)))

def W (hp : 5≤p) : (PowerSeries (ℤ_[p]))ˣ :=
  (isUnit_iff_constantCoeff.mpr (show IsUnit (constantCoeff (Symmetric.w
      (R:=(ℤ_[p])) (by exact_mod_cast padic_unit_of_lt (p:=p) (k:=2) (by decide) (by omega))
      (by exact_mod_cast padic_unit_of_lt (p:=p) (k:=3) (by decide) (by omega)))) by
    rw [Symmetric.cc_w]; exact isUnit_one)).unit

lemma ccW (hp : 5≤p) : constantCoeff (W hp:(PowerSeries (ℤ_[p])))=1 := Symmetric.cc_w _ _
lemma sqW (hp : 5≤p) : (W hp:(PowerSeries (ℤ_[p])))^2=branchZ hp := rfl

theorem identify (hp : 5≤p) : (framed (W hp))^2=plus*framed (phi:(PowerSeries (ℤ_[p]))ˣ) := by
  let W := W (p:=p) hp
  let x := param W
  let Z : (PowerSeries (ℤ_[p])) := W.val^2
  let B := Units.map (into W).toMonoidHom (plus:(PowerSeries (ℤ_[p]))ˣ)
  have hB : (B:(PowerSeries (ℤ_[p])))=1+x := by change into W ((plus:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))=_; rw [plus_val,map_add,map_one,into_X]
  let F : (PowerSeries (ℤ_[p])) := Z*↑B⁻¹
  have hF : F*(1+x)=Z := by rw [←hB]; simp [F,mul_assoc]
  let y := x*F
  have hc : constantCoeff y=0 := by simp [y,x]
  let g := substitution y hc
  have gX : g X=y := sub_X .. 
  have hx : x*(Z^2+Z+1)=Z-1 := by
    apply W.isUnit.mul_right_cancel
    have hW := param_mul W
    have branch : X*(Z^2+Z+1)=(Z-1)*(W:(PowerSeries (ℤ_[p]))) := Symmetric.branch _ _
    calc
      _ = (param W*(W:(PowerSeries (ℤ_[p]))))*(Z^2+Z+1) := by dsimp [x]; ring
      _ = _ := by rw [hW,branch]
  have poly : F*(1-y)=1+y+y^2 := by
    apply (show IsUnit (1+x) from hB ▸ B.isUnit).mul_right_cancel
    rw [←hF] at hx
    dsimp [y]
    linear_combination -hx
  have hy : g ((phi:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))=F := by
    have h := congrArg g (phi_product (p:=p))
    simp only [map_mul,map_sub,map_add,map_pow,map_one,gX] at h
    have unit : IsUnit (1-y) := isUnit_iff_constantCoeff.mpr (by simp [hc])
    exact unit.mul_right_cancel (h.trans poly.symm)
  have hyx : g (param (phi:(PowerSeries (ℤ_[p]))ˣ))=x := by
    apply (phi.isUnit.map g).mul_right_cancel
    rw [←map_mul,param_mul,gX,hy]
  have hcomp (A : (PowerSeries (ℤ_[p]))) : g (into (phi:(PowerSeries (ℤ_[p]))ˣ) A)=into W A := by
    change substitution y hc (substitution _ _ A) = substitution _ _ A
    simp only [sub_apply]
    rw [subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' (param_zero _)) (HasSubst.of_constantCoeff_zero' hc)]
    rw [←sub_apply _ hc,hyx]
  apply Units.ext
  apply into_inj W
  change into W ((framed W:(PowerSeries (ℤ_[p])))^2) = into W (((plus:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))*(framed (phi:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p]))))
  rw [map_pow,val_framed,into_out,map_mul,←hcomp (framed (phi:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p]))), val_framed,into_out,hy]
  change Z=(B:(PowerSeries (ℤ_[p])))*F
  rw [hB,mul_comm,hF]

theorem bounded_branch (hp : 5≤p) :
    ∃ b A : (PowerSeries (ℤ_[p])), theta (branchZ hp)=b*branchZ hp ∧
      theta (theta A)=b-expand p (Fact.out : p.Prime).ne_zero b := by
  have hh := bounded_mul (bounded_plus hp) (bounded_framed hp (bounded_phi hp) phi_zero)
  rw [←identify hp] at hh
  have hw := bounded_unframe hp (bounded_sqrt hp hh) (ccW hp)
  have hz := bounded_mul hw hw
  simpa only [Bounded,HasLD,Units.val_mul,←sq,Units.val_pow_eq_pow_val,sqW] using hz

end
end A372214.Framing

-- FirstPrimitive

namespace A372214.Primitive
open PowerSeries A372214.Cyclotomic A372214.Framing
noncomputable section
variable {p : ℕ} [Fact p.Prime]

private lemma deriv_log_mul {R : Type*} [CommRing R] [Algebra ℚ R] :
    derivative R (log R)*(1+X)=1 := by
  ext n
  rw [deriv_log,mul_add,mul_one,map_add,←pow_one (X : PowerSeries R),coeff_mul_X_pow']
  cases n with
  | zero => simp
  | succ n => simp [pow_succ,coeff_one]

private theorem theta_logOf_mul {R : Type*} [CommRing R] [Algebra ℚ R]
    (F : PowerSeries R) (hc : constantCoeff F=1) :
    theta (logOf F)*F=theta F := by
  have ht : HasSubst (F-1) := HasSubst.of_constantCoeff_zero' (by simp [hc])
  have he := congrArg (substAlgHom (R:=R) ht) (deriv_log_mul (R:=R))
  rw [map_mul,map_add,map_one,substAlgHom_X,coe_substAlgHom] at he
  rw [show 1+(F-1)=F by ring] at he
  rw [theta_deriv,logOf_eq,derivative_subst ht,map_sub,derivative_one,sub_zero,theta_deriv]
  linear_combination (X*derivative R F)*he

private lemma theta_map {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S) (F : PowerSeries R) :
    theta (map g F)=map g (theta F) := by ext k; simp [coeff_theta]

private lemma map_expand {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S)
    (p : ℕ) (hp : p≠0) (F : PowerSeries R) : map g (expand p hp F)=expand p hp (map g F) := by
  ext k
  simp only [coeff_map, coeff_expand]
  split_ifs <;> simp

private theorem descent (hp : 5≤p) (A b : PowerSeries (ℤ_[p]))
    (hb : theta (branchZ hp)=b*branchZ hp)
    (ha : theta (theta A)=b-expand p (Fact.out : p.Prime).ne_zero b) :
    theta (map (algebraMap (ℤ_[p]) (ℚ_[p])) A)=defect hp := by
  let g := algebraMap (ℤ_[p]) (ℚ_[p])
  have hz : IsUnit (zQ hp) := isUnit_iff_constantCoeff.mpr (by rw [cc_zQ]; exact isUnit_one)
  have hlog : theta (logZ hp)= map g b := by
    apply hz.mul_right_cancel
    rw [logZ,theta_logOf_mul _ (cc_zQ hp),zQ,theta_map,hb,map_mul]
  have hp0 := (Fact.out : p.Prime).ne_zero
  have hdiff : theta (theta (map g A)-defect hp)=0 := by
    rw [theta_sub,theta_map,theta_map,ha,map_sub,map_expand,defect,theta_sub,theta_mul,
      theta_C,zero_mul,zero_add,hlog,theta_expand,hlog]
    have hcancel : C ((p:(ℚ_[p]))⁻¹)*(p:PowerSeries (ℚ_[p]))=1 := by
      rw [←map_natCast (C (R:=(ℚ_[p]))),←map_mul,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp0),map_one]
    rw [←mul_assoc,hcancel,one_mul,sub_self]
  have hh := theta_eq_zero hdiff
  have h0 : constantCoeff (theta (map g A)-defect hp)=0 := by
    rw [map_sub,cc_defect,sub_zero,←coeff_zero_eq_constantCoeff_apply,coeff_theta]; simp
  rw [h0,map_zero] at hh
  exact sub_eq_zero.mp hh

/-- Identify the logarithmic defect for any bounded branch datum. -/
theorem defect_of_bounded (hp : 5≤p) (A b : PowerSeries (ℤ_[p]))
    (hb : theta (branchZ hp)=b*branchZ hp)
    (ha : theta (theta A)=b-expand p (Fact.out : p.Prime).ne_zero b) :
    theta (map (algebraMap (ℤ_[p]) (ℚ_[p])) A)=defect hp := descent hp A b hb ha

/-- The actual logarithmic Frobenius defect on the symmetric branch has a
normalized primitive over the p-adic integers. -/
theorem first_primitive (hp : 5≤p) :
    ∃ A : PowerSeries (ℤ_[p]), constantCoeff A=0 ∧
      theta (map (algebraMap (ℤ_[p]) (ℚ_[p])) A)=defect hp := by
  obtain ⟨b,A,hb,ha⟩ := bounded_branch hp
  refine ⟨A-C (constantCoeff A),by simp,?_⟩
  rw [map_sub,PowerSeries.map_C,theta_sub,theta_C,sub_zero]
  exact descent hp A b hb ha

/-- Every coefficient of the uniquely normalized primitive lies in ℤ_p. -/
theorem canonical_integral (hp : 5≤p) :
    ∃ A : PowerSeries (ℤ_[p]), map (algebraMap (ℤ_[p]) (ℚ_[p])) A = canonical hp := by
  obtain ⟨A,hc,hd⟩ := first_primitive hp
  refine ⟨A,(integral_unique ?_ hd).symm⟩
  rw [←coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,hc,map_zero]

end
end A372214.Primitive

-- LocalizedDerivative

namespace A372214.Cyclotomic
noncomputable section
open Polynomial
variable {R : Type*} [CommRing R]

private lemma eulerL_C (c : R) : eulerL (HahnSeries.C (Γ:=ℤ) c)=0 := by
  ext k
  change (k:R)*(HahnSeries.single (0:ℤ) c).coeff k=0
  rw [HahnSeries.coeff_single]
  split_ifs with h
  · subst k; simp
  · simp

private lemma eulerL_one : eulerL (1:LaurentSeries R)=0 := by
  simpa only [map_one] using eulerL_C (1:R)

private lemma eulerL_sub (A B : LaurentSeries R) : eulerL (A-B)=eulerL A-eulerL B := by
  ext k; simp [mul_sub]

private lemma eulerL_pow_succ (z : LaurentSeries R) (n : ℕ) :
    eulerL (z^(n+1))=(n+1:ℕ)*z^n*eulerL z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ z (n+1),eulerL_mul,ih,pow_succ]
    push_cast; ring

private lemma eval_derivative (F : Polynomial R) (z : LaurentSeries R) :
    eulerL (F.eval₂ HahnSeries.C z) = (F.derivative.eval₂ HahnSeries.C z)*eulerL z := by
  induction F using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [Polynomial.eval₂_add,eulerL_add,hf,hg,derivative_add,Polynomial.eval₂_add,add_mul]
  | monomial k c =>
    rw [Polynomial.eval₂_monomial,eulerL_mul,eulerL_C,zero_mul,zero_add,derivative_monomial]
    cases k with
    | zero => simp [eulerL_one]
    | succ k =>
      rw [eulerL_pow_succ,Polynomial.eval₂_monomial]
      push_cast
      simp only [map_add,map_mul,map_one,map_natCast]
      ring

lemma numerator_derivative {p : ℕ} (hp : p.Prime) (e j : ℕ) :
    X * (numerator p e (j+1)).derivative = numerator p e j := by
  ext k
  have hh := congrArg (PowerSeries.coeff k) (theta_P hp e j)
  simp only [theta,PowerSeries.coeff_mk] at hh
  cases k with
  | zero =>
    simp [numerator,PowerSeries.coeff_trunc,P,weight]
  | succ k =>
    rw [coeff_X_mul,coeff_derivative]
    simp only [numerator,PowerSeries.coeff_trunc]
    split_ifs <;> simp_all [mul_comm]

/-- The denominator has Euler derivative zero at its working precision. -/
theorem evaluated_derivative {p : ℕ} (hp : p.Prime) (e j : ℕ) (z : LaurentAt p e)
    (h : IsUnit (1-z^(p^(e+1)))) :
    z*eulerL (evaluate p e (j+1) HahnSeries.C z h) =
      evaluate p e j HahnSeries.C z h * eulerL z := by
  let N := p^(e+1)
  have hn : 0<N := pow_pos hp.pos _
  have hz : (N:LaurentAt p e)=0 := by
    have hh : (N:Res p e)=0 := ZMod.natCast_self _
    simpa only [map_natCast,map_zero] using congrArg (HahnSeries.C (Γ:=ℤ)) hh
  have hed : eulerL (1-z^N)=0 := by
    rw [eulerL_sub,eulerL_one,show N=(N-1)+1 by omega,eulerL_pow_succ,
      Nat.sub_add_cancel (by omega : 1≤N),hz]
    simp
  have hh := congrArg eulerL (eval_mul_den p e (j+1) HahnSeries.C z h)
  rw [eulerL_mul,hed,mul_zero,add_zero,eval_derivative] at hh
  have ht := congrArg (fun F : Polynomial (Res p e) => F.eval₂ HahnSeries.C z)
    (numerator_derivative hp e j)
  simp only [eval₂_mul,eval₂_X] at ht
  have hs := eval_mul_den p e j HahnSeries.C z h
  apply h.mul_right_cancel
  linear_combination z*hh + eulerL z*ht - eulerL z*hs

end
end A372214.Cyclotomic

-- B1

namespace A372214.B1
open PowerSeries A372214.Cyclotomic A372214.Primitive

/-- Simultaneous realization over the p-adic integers and in the projective
system of Laurent series, with support in nonnegative degrees. -/
theorem regular_first_primitive {p : ℕ} [Fact p.Prime] (hp : 5≤p) :
    ∃ A : PowerSeries ℤ_[p], constantCoeff A=0 ∧
      theta (map (algebraMap ℤ_[p] ℚ_[p]) A)=defect hp ∧
      LaurentCompatible (fun e => place e A) ∧
      ∀ e (k : ℤ), k<0 → ((place e) A).coeff k=0 := by
  obtain ⟨A,h0,he⟩ := first_primitive hp
  exact ⟨A,h0,he,place_compatible A,fun _ _ hk => neg_coeff_regular _ hk⟩

end A372214.B1

-- B2Completion

namespace A372214.Completion
open A372214.Cyclotomic PowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def regular : PowerSeries ℤ_[p] →+* (laurentRing p) where
  toFun F := ⟨fun e => place e F,place_compatible F⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_one' := Subtype.ext (funext fun _ => map_one _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add ..)
  map_mul' _ _ := Subtype.ext (funext fun _ => map_mul ..)

def scalar : ℤ_[p] →+* (laurentRing p) := regular.comp C

def project (e : ℕ) : (laurentRing p) →+* LaurentAt p e := (Pi.evalRingHom _ e).comp (laurentRing p).subtype

lemma coeff_scalar (c : ℤ_[p]) (e : ℕ) : project e (scalar c) =
    HahnSeries.C (PadicInt.toZModPow (e+1) c) := by
  change HahnSeries.ofPowerSeries ℤ _ (PowerSeries.map _ (C c))=_
  rw [PowerSeries.map_C,HahnSeries.ofPowerSeries_C]

lemma euler_regular (A : PowerSeries ℤ_[p]) : euler (regular A)=regular (theta A) := by
  apply Subtype.ext
  funext e
  ext k
  by_cases hk : k<0
  · change (k:Res p e)*((place e) A).coeff k=((place e) (theta A)).coeff k
    simp only [place,RingHom.comp_apply,neg_coeff_regular _ hk,mul_zero]
  · lift k to ℕ using (by omega) with k
    change ((k:ℤ):Res p e)*((place e) A).coeff k=((place e) (theta A)).coeff k
    simp [place,HahnSeries.ofPowerSeries_apply_coeff,theta]

lemma coeffLift (F : (laurentRing p)) (k : ℤ) (e : ℕ) :
    PadicInt.toZModPow (e+1) (coeffLimit (scalarAt F.property k))=(project e F).coeff k :=
  limit_spec _ _

omit [Fact p.Prime] in
lemma extL {F G : (laurentRing p)} (h : ∀ e, project e F = project e G) : F=G :=
  Subtype.ext (funext h)

lemma int_torsion (n : ℤ) (hn : n≠0) (F : (laurentRing p)) (h : (n:(laurentRing p))*F=0) : F=0 := by
  apply extL; intro e; ext k
  let y := coeffLimit (scalarAt F.property k)
  have hh : (n:ℤ_[p])*y=0 := by
    apply PadicInt.ext_of_toZModPow.mp
    intro d
    cases d with
    | zero =>
      have : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
      exact Subsingleton.elim ..
    | succ d =>
      rw [map_mul,map_intCast,map_zero,show PadicInt.toZModPow (d+1) y=(project d F).coeff k from coeffLift ..]
      have he := congrArg (fun x : (laurentRing p) => (project d x).coeff k) h
      simp only [map_mul,map_intCast,map_zero,HahnSeries.coeff_zero] at he
      simpa only [←map_intCast (HahnSeries.C (Γ:=ℤ) (R:=Res p d)),HahnSeries.C_apply,HahnSeries.coeff_single_zero_mul] using he
  have hy := (mul_eq_zero.mp hh).resolve_left (Int.cast_ne_zero.mpr hn)
  change (project e F).coeff k=_
  rw [←coeffLift,show coeffLimit (scalarAt F.property k)=0 from hy,map_zero,map_zero,HahnSeries.coeff_zero]

lemma regular_of_derivative (F : (laurentRing p)) (L : PowerSeries ℤ_[p]) (h : euler F=regular L) :
    F=regular (regularPart F.property) := by
  apply extL; intro e; ext k
  by_cases hk : k<0
  · have hz : ∀ d (i : ℤ), i<0 → (i:Res p d)*(F.val d).coeff i=0 := by
      intro d i hi
      have eq := congrArg (fun x : (laurentRing p) => (project d x).coeff i) h
      exact eq.trans (neg_coeff_regular _ hi)
    exact (negative_vanish F.property hz e k hk).trans (neg_coeff_regular _ hk).symm
  · lift k to ℕ using (by omega) with k
    change (F.val e).coeff k = (HahnSeries.ofPowerSeries ℤ _ (PowerSeries.map _ _)).coeff k
    rw [HahnSeries.ofPowerSeries_apply_coeff,coeff_map]
    exact (regularPart_coeff F.property e k).symm

end
end A372214.Completion

-- B2Restricted

namespace A372214.Completion
open PowerSeries A372214.Cyclotomic
noncomputable section
variable {p : ℕ}

def Restricted (F : PowerSeries (laurentRing p)) := ∀ e, ∃ P : Polynomial (LaurentAt p e),
    (P : PowerSeries (LaurentAt p e)) = PowerSeries.map (project e) F

abbrev restricted (p : ℕ) : Subring (PowerSeries (laurentRing p)) where
  carrier := {F | Restricted F}
  zero_mem' := fun _ => ⟨0,by simp⟩
  one_mem' := fun _ => ⟨1,by simp⟩
  add_mem' := fun {F G} hF hG e => ⟨(hF e).choose+(hG e).choose,by
    simpa only [Polynomial.coe_add,map_add] using congrArg₂ (·+·) (hF e).choose_spec (hG e).choose_spec⟩
  neg_mem' := fun {F} hF e => ⟨-(hF e).choose,by
    simpa only [Polynomial.coe_neg,map_neg] using congrArg Neg.neg (hF e).choose_spec⟩
  mul_mem' := fun {F G} hF hG e => ⟨(hF e).choose*(hG e).choose,by
    simpa only [Polynomial.coe_mul,map_mul] using congrArg₂ (·*·) (hF e).choose_spec (hG e).choose_spec⟩

abbrev pol (e : ℕ) (F : restricted p) := (F.property e).choose

lemma pol_spec (e : ℕ) (F : restricted p) :
    ((pol e F) : PowerSeries (LaurentAt p e))=PowerSeries.map (project e) F.val := (F.property e).choose_spec

lemma pol_coeff (e n : ℕ) (F : restricted p) :
    (pol e F).coeff n=project e (coeff n F.val) := by
  simpa only [Polynomial.coeff_coe,coeff_map] using congrArg (coeff n) (pol_spec e F)

def polHom (e : ℕ) : restricted p →+* Polynomial (LaurentAt p e) where
  toFun := pol e
  map_zero' := by ext n; simp [pol_coeff]
  map_one' := by
    apply Polynomial.coe_injective
    rw [pol_spec,Polynomial.coe_one]; exact map_one _
  map_add' F G := by ext n; simp [pol_coeff]
  map_mul' F G := by
    apply Polynomial.coe_injective
    rw [Polynomial.coe_mul,pol_spec,pol_spec,pol_spec]; exact map_mul ..

lemma project_reduce (x : (laurentRing p)) {e E : ℕ} (h : e≤E) :
    mapL (reduce p e E h) (project E x) = project e x := HahnSeries.ext (funext (x.property e E h))

def atPoint (x : (laurentRing p)) : restricted p →+* (laurentRing p) where
  toFun F := ⟨fun e => (pol e F).eval (project e x), by
    intro e E h k
    let r := mapL (reduce p e E h)
    have he : (pol E F).map r=pol e F := by
      ext n
      rw [Polynomial.coeff_map,pol_coeff,pol_coeff,project_reduce]
    have hh : r ((pol E F).eval (project E x))=(pol e F).eval (project e x) := by
      rw [←he,←project_reduce x h,Polynomial.eval_map,Polynomial.eval,Polynomial.hom_eval₂]; rfl
    exact congrArg (fun z : LaurentAt p e => z.coeff k) hh⟩
  map_zero' := extL fun e => map_zero ((Polynomial.evalRingHom (project e x)).comp (polHom e))
  map_one' := extL fun e => map_one ((Polynomial.evalRingHom (project e x)).comp (polHom e))
  map_add' F G := extL fun e => map_add ((Polynomial.evalRingHom (project e x)).comp (polHom e)) F G
  map_mul' F G := extL fun e => map_mul ((Polynomial.evalRingHom (project e x)).comp (polHom e)) F G

lemma restricted_of_decay (F : PowerSeries (laurentRing p))
    (h : ∀ e, ∃ N : ℕ, ∀ n≥N, project e (coeff n F)=0) : Restricted F := by
  intro e
  obtain ⟨N,hN⟩ := h e
  refine ⟨trunc N (PowerSeries.map (project e) F),?_⟩
  ext n
  by_cases hn : n<N
  · simp [coeff_trunc,hn]
  · simp [coeff_trunc,hn,hN n (by omega)]


def const (a : (laurentRing p)) : restricted p :=
  ⟨C a,fun e => ⟨Polynomial.C (project e a),by rw [PowerSeries.map_C,Polynomial.coe_C]⟩⟩

lemma const_at (a x : (laurentRing p)) : atPoint x (const a)=a := by
  apply extL; intro e
  have h : pol e (const a)=Polynomial.C (project e a) := by
    apply Polynomial.coe_injective
    rw [pol_spec,Polynomial.coe_C]
    exact PowerSeries.map_C ..
  change (pol e (const a)).eval _=_
  rw [h,Polynomial.eval_C]

def var (p : ℕ) : restricted p :=
  ⟨X,fun e => ⟨Polynomial.X,by rw [PowerSeries.map_X,Polynomial.coe_X]⟩⟩

lemma var_at (x : (laurentRing p)) : atPoint x (var p)=x := by
  apply extL; intro e
  have h : pol e (var p)=Polynomial.X := by
    apply Polynomial.coe_injective
    rw [pol_spec,Polynomial.coe_X]
    exact PowerSeries.map_X _
  change (pol e (var p)).eval _=_
  rw [h,Polynomial.eval_X]

lemma comp_spec (F G : restricted p) (h : constantCoeff G.val=0) (e : ℕ) :
    (((pol e F).comp (pol e G)):PowerSeries (LaurentAt p e))=PowerSeries.map (project e) (subst G.val F.val) := by
  have hG : constantCoeff ((pol e G):PowerSeries (LaurentAt p e))=0 := by
    rw [pol_spec,←coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,h,map_zero]
  have hm : PowerSeries.map (project e) (subst G.val F.val)=subst (PowerSeries.map (project e) G.val) (PowerSeries.map (project e) F.val) :=
    PowerSeries.map_subst (h:=project e) (HasSubst.of_constantCoeff_zero' h) F.val
  rw [hm,←pol_spec,←pol_spec,
    PowerSeries.subst_coe (HasSubst.of_constantCoeff_zero' hG)]
  change _=Polynomial.eval₂ C _ _
  induction pol e F using Polynomial.induction_on' with
  | add f g hf hg => simp only [Polynomial.add_comp,Polynomial.coe_add,Polynomial.eval₂_add,hf,hg]
  | monomial k a => simp [Polynomial.monomial_comp,Polynomial.eval₂_monomial]

def compR (F G : restricted p) (h : constantCoeff G.val=0) : restricted p :=
  ⟨subst G.val F.val, fun e => ⟨_,comp_spec F G h e⟩⟩

lemma comp_at (F G : restricted p) (h : constantCoeff G.val=0) (x : (laurentRing p)) :
    atPoint x (compR F G h)=atPoint (atPoint x G) F := by
  apply extL; intro e
  have he : pol e (compR F G h)=(pol e F).comp (pol e G) := by
    apply Polynomial.coe_injective
    exact (pol_spec e _).trans (comp_spec F G h e).symm
  change (pol e (compR F G h)).eval _=(pol e F).eval ((pol e G).eval _)
  rw [he,Polynomial.eval_comp]

end
end A372214.Completion

-- B2Chain

namespace A372214.Completion
open PowerSeries A372214.Cyclotomic
noncomputable section

variable {R : Type*} [CommRing R]
def coefficientDiff (d : R →+ R) (F : Polynomial R) : Polynomial R :=
  ⟨⟨Finsupp.mapRange d d.map_zero F.toFinsupp.coeff⟩⟩

lemma coefficientDiff_coeff (d : R →+ R) (F : Polynomial R) (i : ℕ) :
    (coefficientDiff d F).coeff i=d (F.coeff i) := rfl

lemma chain_poly (d : R →+ R) (h1 : d 1=0)
    (hprod : ∀ a b, d (a*b)=d a*b+a*d b) (F : Polynomial R) (x : R) :
    d (F.eval x)=(coefficientDiff d F).eval x+F.derivative.eval x*d x := by
  have hp (n : ℕ) : d (x^(n+1))=(n+1:ℕ)*x^n*d x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ _ (n+1),hprod,ih,pow_succ]; push_cast; ring
  induction F using Polynomial.induction_on' with
  | add F G hf hg =>
    have h : coefficientDiff d (F+G)=coefficientDiff d F+coefficientDiff d G := by
      ext i; simp [coefficientDiff_coeff]
    rw [Polynomial.eval_add,map_add,h,Polynomial.eval_add,Polynomial.derivative_add,Polynomial.eval_add,hf,hg]
    ring
  | monomial n c =>
    have h : coefficientDiff d (Polynomial.monomial n c)=Polynomial.monomial n (d c) := by
      ext i; simp only [coefficientDiff_coeff,Polynomial.coeff_monomial]
      split_ifs <;> simp
    rw [h,Polynomial.derivative_monomial]
    simp only [Polynomial.eval_monomial,hprod]
    cases n with
    | zero => simp [h1]
    | succ n => rw [hp]; simp; ring

def diffL : LaurentSeries R →+ LaurentSeries R where
  toFun := eulerL
  map_zero' := by ext k; simp
  map_add' := eulerL_add

def diff {p : ℕ} : laurentRing p →+ laurentRing p where
  toFun := euler
  map_zero' := extL fun _ => diffL.map_zero
  map_add' := euler_add

lemma diff_one {p : ℕ} : diff (1:laurentRing p)=0 := by
  have h := euler_mul (1:laurentRing p) 1
  simp only [one_mul,mul_one] at h
  change euler (1:laurentRing p)=0
  linear_combination -h

lemma diff_scalar {p : ℕ} [Fact p.Prime] (a : ℤ_[p]) : diff (scalar a)=0 := by
  change euler (regular (C a))=0
  rw [euler_regular,Framing.theta_C,map_zero]

lemma atPoint_chain {p : ℕ} (x : laurentRing p) (F G H : restricted p)
    (hg : ∀ n, coeff n G.val=diff (coeff n F.val))
    (hh : H.val=derivative _ F.val) :
    diff (atPoint x F)=atPoint x G+atPoint x H*diff x := by
  apply extL; intro e
  have hG : pol e G=coefficientDiff diffL (pol e F) := by
    ext i : 1
    rw [pol_coeff,coefficientDiff_coeff,pol_coeff,hg]
    rfl
  have hH : pol e H=(pol e F).derivative := by
    ext i : 1
    rw [pol_coeff,Polynomial.coeff_derivative,pol_coeff,hh,coeff_derivative,map_mul,map_add,map_natCast,map_one]
  change diffL ((pol e F).eval (project e x))=(pol e G).eval _+(pol e H).eval _*diffL (project e x)
  rw [hG,hH]
  apply chain_poly _ _ eulerL_mul
  have h := eulerL_mul (1:LaurentAt p e) 1
  simpa [diffL] using h

end
end A372214.Completion

-- B2Polylogs

namespace A372214.Primitive
open PowerSeries A372214.Cyclotomic A372214.Completion A372214.Framing
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def polyG (hp : 5≤p) : (laurentRing p) := ((-2:ℤ):(laurentRing p))*branchFraction hp 1 (by decide) (by omega) 1+
  branchFraction hp 3 (by decide) (by omega) 1

def third (hp : 5≤p) : (ℤ_[p]) := ↑(padic_unit_of_lt (p:=p) (k:=3) (by decide) (by omega)).unit⁻¹

lemma third_spec (hp : 5≤p) : (3:(ℤ_[p]))*third hp=1 :=
  (padic_unit_of_lt (p:=p) (k:=3) (by decide) (by omega)).unit.mul_inv

def polyH (hp : 5≤p) : (laurentRing p) := ((-2:ℤ):(laurentRing p))*branchFraction hp 1 (by decide) (by omega) 2+
  scalar (third hp)*branchFraction hp 3 (by decide) (by omega) 2

def polyT (hp : 5≤p) : (laurentRing p) := ((-2:ℤ):(laurentRing p))*branchFraction hp 1 (by decide) (by omega) 3+
  scalar (third hp)^2*branchFraction hp 3 (by decide) (by omega) 3

lemma diff_fraction (hp : 5≤p) (a : ℕ) (ha : 0<a) (hap : a<p) (j : ℕ)
    (b : PowerSeries (ℤ_[p])) (hb : theta (branchZ hp)=b*branchZ hp) :
    diff (branchFraction hp a ha hap (j+1))=
      (a:(laurentRing p))*regular b*branchFraction hp a ha hap j := by
  let Z := branchZ hp
  have hU : IsUnit Z := isUnit_iff_constantCoeff.mpr (by rw [show constantCoeff Z=1 from Symmetric.cc_z _ _]; exact isUnit_one)
  have hpow : theta (Z^a)=(a:PowerSeries (ℤ_[p]))*b*Z^a := by
    have h : HasLD hU.unit b := hb
    exact h.pow a
  apply extL; intro e
  have hz : eulerL ((place e Z)^a)=(a:LaurentAt p e)*place e b*(place e Z)^a := by
    have eq := congrArg (project e) (euler_regular (Z^a))
    change eulerL (place e (Z^a))=place e (theta (Z^a)) at eq
    simpa [hpow] using eq
  have he := evaluated_derivative (Fact.out : p.Prime) e j ((place e Z)^a) (branch_den_unit hp a ha hap e (e+1))
  apply ((hU.map (place e)).pow a).mul_left_cancel
  rw [hz] at he
  change (place e Z)^a*eulerL _=(place e Z)^a*project e _
  rw [map_mul,map_mul,map_natCast]
  exact he.trans (show _ = _ from by
    change project e (branchFraction hp a ha hap j)*((a:LaurentAt p e)*place e b*(place e Z)^a) = _
    change _=(place e Z)^a*((a:LaurentAt p e)*place e b*project e (branchFraction hp a ha hap j))
    ring)

lemma diff_int_mul (n : ℤ) (F : (laurentRing p)) : diff ((n:(laurentRing p))*F)=(n:(laurentRing p))*diff F := by
  simpa only [zsmul_eq_mul] using map_zsmul (diff (p:=p)) n F

lemma diff_scalar_mul (a : (ℤ_[p])) (F : (laurentRing p)) : diff (scalar a*F)=scalar a*diff F := by
  change euler _=_
  rw [euler_mul,show euler (scalar a)=0 from diff_scalar a,zero_mul,zero_add]; rfl

lemma diff_H (hp : 5≤p) (b : PowerSeries (ℤ_[p])) (hb : theta (branchZ hp)=b*branchZ hp) :
    diff (polyH hp)=polyG hp*regular b := by
  have ht := congrArg (scalar (p:=p)) (third_spec hp)
  rw [map_mul,map_ofNat,map_one] at ht
  unfold polyH
  rw [map_add,diff_int_mul,diff_scalar_mul,diff_fraction hp 1 _ _ 1 b hb,diff_fraction hp 3 _ _ 1 b hb]
  dsimp only [polyG]
  push_cast
  linear_combination regular b*branchFraction hp 3 (by decide) (by omega) 1*ht

lemma diff_T (hp : 5≤p) (b : PowerSeries (ℤ_[p])) (hb : theta (branchZ hp)=b*branchZ hp) :
    diff (polyT hp)=polyH hp*regular b := by
  have ht := congrArg (scalar (p:=p)) (third_spec hp)
  rw [map_mul,map_ofNat,map_one] at ht
  unfold polyT
  rw [←map_pow,map_add,diff_int_mul,diff_scalar_mul,diff_fraction hp 1 _ _ 2 b hb,diff_fraction hp 3 _ _ 2 b hb,map_pow]
  dsimp only [polyH]
  push_cast
  linear_combination scalar (third hp)*regular b*branchFraction hp 3 (by decide) (by omega) 2*ht

end
end A372214.Primitive

-- B2FreeLog

namespace A372214.Primitive
open PowerSeries A372214.Cyclotomic A372214.Framing
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def freeP : (PowerSeries (ℤ_[p])) := mk fun k =>
  if h : p∣k then 0 else ↑(unit_of_not_dvd h).unit⁻¹

lemma freeP_reduce (e : ℕ) : PowerSeries.map (PadicInt.toZModPow (e+1)) (freeP (p:=p))=P p e 1 := by
  ext k
  rw [coeff_map]
  simp only [freeP,P,coeff_mk,weight]
  split_ifs with h
  · simp
  let u := (unit_of_not_dvd (p:=p) h).unit
  let c := PadicInt.toZModPow (p:=p) (e+1)
  let v := Units.map c.toMonoidHom u
  have hv : (v:Res p e)=k := map_natCast c k
  rw [pow_one,←hv,ZMod.inv_coe_unit]
  exact congrArg Units.val (map_inv (Units.map c.toMonoidHom) u)

lemma freeP_zero : constantCoeff (freeP (p:=p))=0 := by
  rw [←coeff_zero_eq_constantCoeff_apply]; simp [freeP]

def freeBeta : (PowerSeries (ℤ_[p])) := mk fun k => if 0<k then -1 else 0

lemma freeBeta_ld : HasLD (cycloUnit 1 (by decide) : (PowerSeries (ℤ_[p]))ˣ) freeBeta := by
  change theta (1-X^1)=freeBeta*(1-X^1)
  rw [pow_one,mul_sub,mul_one,theta_sub,theta_one,theta_X]
  ext k
  rw [map_sub,map_sub,←pow_one (X:(PowerSeries (ℤ_[p]))),coeff_mul_X_pow']
  cases k with
  | zero => simp [freeBeta]
  | succ n => cases n <;> simp [freeBeta,coeff_X]

lemma freeP_deriv : theta (-freeP (p:=p))=freeBeta-expand p (Fact.out : p.Prime).ne_zero freeBeta := by
  ext k
  simp only [coeff_theta,map_neg,map_sub,coeff_expand,freeP,freeBeta,coeff_mk]
  by_cases hk : p∣k
  · rw [dif_pos hk,if_pos hk,neg_zero,mul_zero]
    obtain ⟨n,rfl⟩ := hk
    rw [Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos]
    cases n with
    | zero => simp
    | succ n => simp [Nat.mul_pos (Fact.out : p.Prime).pos]
  · rw [dif_neg hk,if_neg hk,sub_zero,if_pos (Nat.pos_of_ne_zero (fun (h : k=0) => hk (h.symm ▸ dvd_zero _)))]
    let u := (unit_of_not_dvd (p:=p) hk).unit
    change (u:(ℤ_[p]))* -(↑u⁻¹:(ℤ_[p]))= -1
    rw [mul_neg,u.mul_inv]

theorem exponential_ratio (hp : 5≤p) (U : (PowerSeries (ℤ_[p]))ˣ) (hc : constantCoeff (U:(PowerSeries (ℤ_[p])))=1)
    (b L : (PowerSeries (ℤ_[p]))) (hb : HasLD U b) (hl : theta L=b-expand p (Fact.out : p.Prime).ne_zero b)
    (h0 : constantCoeff L=0) :
    (U:(PowerSeries (ℤ_[p])))^p=expand p (Fact.out : p.Prime).ne_zero (U:(PowerSeries (ℤ_[p])))*subst L (smallExp hp (p:(ℤ_[p])) (dvd_refl _)) := by
  let E := subst L (smallExp hp (p:(ℤ_[p])) (dvd_refl _))
  have he : constantCoeff E=1 := by
    rw [show constantCoeff E=constantCoeff (smallExp hp (p:(ℤ_[p])) (dvd_refl _)) from cc_subst_eq h0 _]
    simp [smallExp,expCoeff,←coeff_zero_eq_constantCoeff_apply]
  let V := (isUnit_iff_constantCoeff.mpr (he ▸ isUnit_one) : IsUnit E).unit
  have hv : HasLD V (C (p:(ℤ_[p]))*theta L) := exp_subst_ld hp _ _ L h0
  let W := exU p (Fact.out : p.Prime).ne_zero U
  have hw := (hb.expand p (Fact.out : p.Prime).ne_zero).mul hv
  have heq : U^p=W*V := by
    apply ld_unique (hb.pow p) (hw.congr ?_)
    · change constantCoeff ((U:(PowerSeries (ℤ_[p])))^p)=constantCoeff (expand p _ (U:(PowerSeries (ℤ_[p])))*E)
      rw [map_mul,he,mul_one,map_pow,hc,one_pow,←coeff_zero_eq_constantCoeff_apply,coeff_expand,if_pos (dvd_zero _),Nat.zero_div,coeff_zero_eq_constantCoeff_apply,hc]
    · rw [hl,map_natCast]; ring
  exact congrArg Units.val heq

def freeG : (PowerSeries (ℤ_[p])) := -2*freeP+expand 3 (by decide) (freeP (p:=p))

def freeHUnit : (PowerSeries (ℤ_[p]))ˣ := (cycloUnit 1 (by decide))^2*(exU 3 (by decide) (cycloUnit 1 (by decide)))⁻¹

lemma free_ratio (hp : 5≤p) :
    (1-(X:(PowerSeries (ℤ_[p]))))^(2*p)*(1-X^(3*p))=
      subst freeG (smallExp hp (p:(ℤ_[p])) (dvd_refl _))*(1-X^p)^2*(1-X^3)^p := by
  let U : (PowerSeries (ℤ_[p]))ˣ := cycloUnit 1 (by decide)
  let V := exU 3 (by decide) U
  let W := freeHUnit (p:=p)
  let b := (2:(PowerSeries (ℤ_[p])))*freeBeta-3*expand 3 (by decide) (freeBeta (p:=p))
  have hU : (U:(PowerSeries (ℤ_[p])))=1-X := by change 1-X^1=_; rw [pow_one]
  have hV : (V:(PowerSeries (ℤ_[p])))=1-X^3 := by
    change expand 3 _ (U:(PowerSeries (ℤ_[p])))=_
    rw [hU,map_sub,map_one,expand_X]
  have hW : (W:(PowerSeries (ℤ_[p])))*(1-X^3)=(1-X)^2 := by
    rw [←hU,←hV]; change ((U:(PowerSeries (ℤ_[p])))^2*↑V⁻¹)*(V:(PowerSeries (ℤ_[p])))=_
    rw [mul_assoc,V.inv_mul,mul_one]
  have hc : constantCoeff (W:(PowerSeries (ℤ_[p])))=1 := by simpa using congrArg constantCoeff hW
  have hb : HasLD W b := by
    apply (((freeBeta_ld (p:=p)).pow 2).mul ((freeBeta_ld (p:=p)).expand 3 (by decide)).inv).congr
    simp only [b,sub_eq_add_neg]; norm_num
  have hL : theta (freeG (p:=p))=b-expand p (Fact.out : p.Prime).ne_zero b := by
    have h := freeP_deriv (p:=p)
    rw [show -freeP (p:=p)=0-freeP by simp,theta_sub,show theta (0:(PowerSeries (ℤ_[p])))=0 by simpa only [map_zero] using theta_C (0:(ℤ_[p]))] at h
    have hc' : expand 3 (by decide) (expand p (Fact.out : p.Prime).ne_zero (freeBeta (p:=p)))=
        expand p (Fact.out : p.Prime).ne_zero (expand 3 (by decide) freeBeta) := by
      simp only [←expand_mul,Nat.mul_comm 3 p]
    have hd : theta (freeP (p:=p))= expand p (Fact.out : p.Prime).ne_zero freeBeta-freeBeta := by linear_combination -h
    unfold freeG b
    rw [theta_add,theta_mul,show theta (-2:(PowerSeries (ℤ_[p])))=0 by simpa only [map_neg,map_ofNat] using theta_C (-2:(ℤ_[p])),theta_expand,hd,map_sub,map_sub,map_mul,map_mul,hc']
    simp only [map_ofNat]; push_cast; ring
  have hl0 : constantCoeff (freeG (p:=p))=0 := by
    rw [freeG,map_add,map_mul,freeP_zero,mul_zero,zero_add,←coeff_zero_eq_constantCoeff_apply,
      coeff_expand,if_pos (dvd_zero _),Nat.zero_div,coeff_zero_eq_constantCoeff_apply,freeP_zero]
  have eq := exponential_ratio hp W hc b freeG hb hL hl0
  have ew := congrArg (expand p (Fact.out : p.Prime).ne_zero) hW
  simp only [map_mul,map_sub,map_pow,map_one,expand_X,←pow_mul] at ew
  have hwP := congrArg (fun A : (PowerSeries (ℤ_[p])) => A^p) hW
  simp only [mul_pow,←pow_mul] at hwP
  rw [Nat.mul_comm p 3] at ew
  rw [←hwP,eq]
  linear_combination subst freeG (smallExp hp (p:(ℤ_[p])) (dvd_refl _))*(1-X^3)^p*ew


end
end A372214.Primitive

-- B2Exponential

namespace A372214.Primitive
open PowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]
lemma factorial_three (hp : 5≤p) (N : ℤ_[p]) (hN : (p:ℤ_[p])∣N) (j : ℕ) :
    (((j+3).factorial:ℕ):ℤ_[p]) ∣ N^j := by
  let k := (j+3).factorial
  let v := padicValNat p k
  have hk : k≠0 := Nat.factorial_ne_zero _
  obtain ⟨u,hu⟩ := (pow_padicValNat_dvd (p:=p) (n:=k))
  have hunit : ¬p∣u := by
    intro hd
    apply pow_succ_padicValNat_not_dvd hk (p:=p)
    rw [pow_succ]
    exact (Nat.mul_dvd_mul_left _ hd).trans (dvd_of_eq hu.symm)
  have hval := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (n:=j+3) (by omega)
  have hb := Nat.mul_le_mul_right (padicValNat p k) (show 4≤p-1 by omega)
  have hv : v≤j := by dsimp [v,k] at *; omega
  have hcast : (k:ℤ_[p])=(p:ℤ_[p])^v*(u:ℤ_[p]) := by exact_mod_cast hu
  change (k:ℤ_[p]) ∣ _
  rw [hcast]
  have h : (p:ℤ_[p])^v∣N^j := (pow_dvd_pow _ hv).trans (pow_dvd_pow_of_dvd hN _)
  obtain ⟨t,ht⟩ := h
  let uU := (unit_of_not_dvd hunit).unit
  refine ⟨↑uU⁻¹*t,?_⟩
  change N^j=(p:ℤ_[p])^v*↑uU*(↑uU⁻¹*t)
  simp [mul_assoc,←mul_assoc (uU:ℤ_[p]),ht]


lemma cubic_expansion (hp : 5≤p) (N : ℤ_[p]) (hN : (p:ℤ_[p])∣N)
    (c : ℤ_[p]) (hc : 2*c=1) :
    ∃ T : PowerSeries ℤ_[p], smallExp hp N hN =
      1+C N*X+C (N^2*c)*X^2+C (N^3)*T := by
  let T := mk (fun n => match n with
    | 0 | 1 | 2 => (0:ℤ_[p])
    | k+3 => (factorial_three hp N hN k).choose)
  refine ⟨T,?_⟩
  ext k
  simp only [smallExp,coeff_mk,map_add,coeff_C_mul,coeff_X,coeff_X_pow,coeff_one]
  match k with
  | 0 | 1 => simp [T,expCoeff]
  | 2 =>
    have h := factorial_mul_coeff hp N hN 2
    norm_num [Nat.factorial] at h
    simp [T]
    linear_combination c*h-expCoeff hp N hN 2*hc
  | k+3 =>
    simp [T]
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _) :
      (((k+3).factorial:ℕ):ℤ_[p])≠0)
    rw [factorial_mul_coeff]
    have hh := (factorial_three hp N hN k).choose_spec
    rw [pow_add]
    linear_combination N^3*hh

end
end A372214.Primitive

-- B2TaylorCoefficients

namespace A372214.Taylor
open A372214.Primitive A372214.Completion A372214.Cyclotomic
noncomputable section
variable {p : ℕ} [Fact p.Prime]

lemma factorial_bound (hp : 5≤p) (d j : ℕ) (hd : d≤3) :
    (((j+d).factorial:ℕ):(ℤ_[p]))∣(p:(ℤ_[p]))^j := by
  have h : (j+d).factorial∣(j+3).factorial := Nat.factorial_dvd_factorial (by omega)
  exact (show (((j+d).factorial:ℕ):(ℤ_[p]))∣(((j+3).factorial:ℕ):(ℤ_[p])) by exact (Nat.castRingHom (ℤ_[p])).map_dvd h).trans
    (factorial_three hp _ (dvd_refl _) j)

def divided (hp : 5≤p) (d : ℕ) (hd : d≤3) (j : ℕ) : (ℤ_[p]) := (factorial_bound hp d j hd).choose

lemma divided_spec (hp : 5≤p) (d : ℕ) (hd : d≤3) (j : ℕ) :
    ((j+d).factorial:(ℤ_[p]))*divided hp d hd j=(p:(ℤ_[p]))^j := (factorial_bound hp d j hd).choose_spec.symm

lemma divided_vanish (hp : 5≤p) (d : ℕ) (hd : d≤3) (e j : ℕ) (hj : 4*(e+2)≤j) :
    PadicInt.toZModPow (e+1) (divided hp d hd j)=0 := by
  let k := (j+d).factorial
  let v := padicValNat p k
  have hk : k≠0 := Nat.factorial_ne_zero _
  obtain ⟨u,hu⟩ := (pow_padicValNat_dvd (p:=p) (n:=k))
  have hunit : ¬p∣u := by
    intro h
    apply pow_succ_padicValNat_not_dvd hk (p:=p)
    rw [pow_succ]
    exact (Nat.mul_dvd_mul_left _ h).trans (dvd_of_eq hu.symm)
  have hval := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (n:=j+d) (by omega)
  have hb := Nat.mul_le_mul_right (padicValNat p k) (show 4≤p-1 by omega)
  have hv : v+(e+1)≤j := by dsimp [v,k] at *; omega
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hv
  let U := (unit_of_not_dvd (p:=p) hunit).unit
  have hcast : ((j+d).factorial:(ℤ_[p]))=(p:(ℤ_[p]))^v*↑U := by
    change (k:(ℤ_[p]))=(p:(ℤ_[p]))^v*(u:(ℤ_[p]))
    exact_mod_cast hu
  have eq := divided_spec hp d hd j
  rw [hcast,mul_assoc] at eq
  nth_rw 2 [ht] at eq
  rw [pow_add,pow_add,mul_assoc] at eq
  have he := mul_left_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) eq
  change divided hp d hd j ∈ RingHom.ker (PadicInt.toZModPow (e+1))
  rw [PadicInt.ker_toZModPow,Ideal.mem_span_singleton]
  refine ⟨(↑U⁻¹:(ℤ_[p]))*(p:(ℤ_[p]))^t,?_⟩
  apply U.isUnit.mul_left_cancel
  rw [he]
  linear_combination -((p:(ℤ_[p]))^(e+1)*(p:(ℤ_[p]))^t)*U.mul_inv

lemma divided_shift (hp : 5≤p) (d : ℕ) (hd : d+1≤3) (j : ℕ) :
    (j+d+1:ℕ)*divided hp (d+1) hd j=divided hp d (by omega) j := by
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j+d)) :
    ((j+d).factorial:(ℤ_[p]))≠0)
  rw [divided_spec]
  have h := divided_spec hp (d+1) hd j
  rw [←Nat.add_assoc,Nat.factorial_succ,Nat.cast_mul] at h
  linear_combination h

lemma divided_raise (hp : 5≤p) (d : ℕ) (hd : d+1≤3) (j : ℕ) :
    (p:(ℤ_[p]))*divided hp (d+1) hd j=divided hp d (by omega) (j+1) := by
  have he : j+1+d=j+(d+1) := by omega
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j+1+d)) :
    ((j+1+d).factorial:(ℤ_[p]))≠0)
  rw [divided_spec,he,pow_succ]
  linear_combination (p:(ℤ_[p]))*divided_spec hp (d+1) hd j

end
end A372214.Taylor

-- B2Tails

namespace A372214.Taylor
open A372214.Completion A372214.Cyclotomic PowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def tailSeries (hp : 5≤p) (d : ℕ) (hd : d≤3) (D : ℕ → (laurentRing p)) : PowerSeries (laurentRing p) :=
  X^d*mk (fun j => scalar (divided hp d hd j)*D j)

lemma tail_coeff_add (hp : 5≤p) (d : ℕ) (hd : d≤3) (D : ℕ → (laurentRing p)) (j : ℕ) :
    coeff (j+d) (tailSeries hp d hd D)=scalar (divided hp d hd j)*D j := by
  simp [tailSeries,coeff_X_pow_mul']

lemma tail_coeff_lt (hp : 5≤p) (d : ℕ) (hd : d≤3) (D : ℕ → (laurentRing p)) (j : ℕ) (hj : j<d) :
    coeff j (tailSeries hp d hd D)=0 := by simp [tailSeries,coeff_X_pow_mul',Nat.not_le.mpr hj]

def tail (hp : 5≤p) (d : ℕ) (hd : d≤3) (D : ℕ → (laurentRing p)) : restricted p :=
  ⟨tailSeries hp d hd D,restricted_of_decay _ (fun e => by
    refine ⟨4*(e+2)+d,?_⟩
    intro n hn
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show d≤n by omega)
    rw [Nat.add_comm d j,tail_coeff_add,map_mul,coeff_scalar,divided_vanish hp d hd e j (by omega),map_zero,zero_mul])⟩

theorem deriv_tail (hp : 5≤p) (d : ℕ) (hd : d+1≤3) (D : ℕ → (laurentRing p)) :
    derivative (laurentRing p) (tailSeries hp (d+1) hd D)=tailSeries hp d (by omega) D := by
  ext n : 1
  rw [coeff_derivative]
  by_cases h : d≤n
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm d j,Nat.add_assoc,tail_coeff_add,tail_coeff_add]
    have eq := congrArg (scalar (p:=p)) (divided_shift hp d hd j)
    rw [map_mul,map_natCast] at eq
    push_cast at eq ⊢
    linear_combination D j*eq
  · rw [tail_coeff_lt _ _ _ _ _ (by omega),tail_coeff_lt _ _ _ _ _ (by omega),zero_mul]

lemma tail_raise (hp : 5≤p) (d : ℕ) (hd : d+1≤3) (D : ℕ → (laurentRing p)) :
    C (p:(laurentRing p))*tailSeries hp (d+1) hd (fun n => D (n+1))=
      tailSeries hp d (by omega) D - C (scalar (divided hp d (by omega) 0)*D 0)*X^d := by
  ext n : 1
  rw [coeff_C_mul,map_sub,coeff_C_mul,coeff_X_pow]
  rcases lt_trichotomy n d with hl | rfl | hg
  · rw [tail_coeff_lt _ _ _ _ _ (by omega),tail_coeff_lt _ _ _ _ _ hl]
    simp [Nat.ne_of_lt hl]
  · rw [tail_coeff_lt _ _ _ _ _ (by omega)]
    simp [show coeff n (tailSeries hp n (by omega) D)=_ from (by simpa using tail_coeff_add hp n (by omega) D 0)]
  · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show d+1≤n by omega)
    rw [show n=j+(d+1) by omega,tail_coeff_add,show j+(d+1)=j+1+d by omega,tail_coeff_add]
    have eq := congrArg (scalar (p:=p)) (divided_raise hp d hd j)
    rw [map_mul,map_natCast] at eq
    simp only [if_neg (show ¬j+1+d=d by omega),mul_zero,sub_zero,←mul_assoc,eq]
    
end
end A372214.Taylor

-- B2UniformExp

namespace A372214.Taylor
open A372214.Cyclotomic A372214.Completion A372214.Primitive PowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def expR (hp : 5≤p) : restricted p := tail hp 0 (by decide) (fun _ => 1)

lemma expR_series (hp : 5≤p) :
    (expR hp).val = PowerSeries.map scalar (smallExp hp (p:(ℤ_[p])) (dvd_refl _)) := by
  ext n : 1
  rw [coeff_map]
  change coeff n (tailSeries hp 0 (by decide) (fun _ => (1:(laurentRing p)))) = scalar (coeff n (mk (expCoeff hp (p:(ℤ_[p])) (dvd_refl _))))
  rw [coeff_mk,show coeff n (tailSeries hp 0 (by decide) (fun _ => (1:(laurentRing p))))=_ from tail_coeff_add hp 0 (by decide) (fun _ => (1:(laurentRing p))) n,mul_one]
  apply congrArg scalar
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) : (n.factorial:(ℤ_[p]))≠0)
  exact (divided_spec hp 0 (by decide) n).trans (factorial_mul_coeff hp (p:(ℤ_[p])) (dvd_refl _) n).symm

def expAt (hp : 5≤p) (x : (laurentRing p)) : (laurentRing p) := atPoint x (expR hp)

lemma expAt_quadratic (hp : 5≤p) :
    ∃ F : restricted p, ∀ x : (laurentRing p), expAt hp x=1+(p:(laurentRing p))*x+(p:(laurentRing p))^2*atPoint x F := by
  let D : ℕ → (laurentRing p) := fun _ => 1
  let F := tail hp 2 (by decide) D
  refine ⟨F,?_⟩
  have h0 := tail_raise hp 0 (by decide) D
  have h1 := tail_raise hp 1 (by decide) D
  have z : divided hp 0 (by decide) 0=1 := by simpa using divided_spec hp 0 (by decide) 0
  have u : divided hp 1 (by decide) 0=1 := by simpa using divided_spec hp 1 (by decide) 0
  simp only [D,z,u,map_one,mul_one,pow_zero,pow_one,one_mul] at h0 h1
  have eq : expR hp=1+const (p:(laurentRing p))*var p+const (p:(laurentRing p))^2*F := by
    apply Subtype.ext
    change tailSeries hp 0 _ _=1+C (p:(laurentRing p))*X+C (p:(laurentRing p))^2*tailSeries hp 2 _ _
    linear_combination -h0-C (p:(laurentRing p))*h1
  intro x
  rw [expAt,eq,map_add,map_add,map_mul,map_mul,map_pow,map_one,const_at,var_at]

theorem expAt_injective (hp : 5≤p) : Function.Injective (expAt (p:=p) hp) := by
  intro x y h
  obtain ⟨F,hF⟩ := expAt_quadratic (p:=p) hp
  rw [hF,hF] at h
  apply sub_eq_zero.mp
  apply int_torsion (p:ℤ) (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  apply extL; intro e
  let a := project e x
  let b := project e y
  let P := pol e F
  obtain ⟨t,ht⟩ := Polynomial.sub_dvd_eval_sub a b P
  have he := congrArg (project e) h
  simp only [map_add,map_one,map_pow,map_mul,map_natCast] at he
  change 1+(p:LaurentAt p e)*a+_ *P.eval a=1+_*b+_*P.eval b at he
  have nil : IsNilpotent ((p:LaurentAt p e)*t) := by
    refine ⟨e+1,?_⟩
    have hz : (p:Res p e)^(e+1)=0 := by rw [←Nat.cast_pow]; exact ZMod.natCast_self _
    rw [mul_pow,←map_natCast (HahnSeries.C (Γ:=ℤ) (R:=Res p e)),←map_pow,hz,map_zero,zero_mul]
  rw [map_mul,map_intCast,Int.cast_natCast,map_sub,map_zero]
  change (p:LaurentAt p e)*(a-b)=0
  apply nil.isUnit_one_add.mul_right_cancel
  linear_combination he-(p:LaurentAt p e)^2*ht

end
end A372214.Taylor

-- B2RationalPairs

namespace A372214.Rational
open PowerSeries Polynomial
noncomputable section
variable {R T : Type*} [CommRing R] [CommRing T]
variable (c : R →+* T) (z : T)

def Represents (a : (PowerSeries R) × T) := ∃ P Q : Polynomial R, IsUnit (Q.eval₂ c z) ∧
  a.1*(Q:(PowerSeries R))=(P:(PowerSeries R)) ∧ a.2*Q.eval₂ c z=P.eval₂ c z

lemma polynomial_pair (P : Polynomial R) : Represents c z ((P:(PowerSeries R)),P.eval₂ c z) := by
  refine ⟨P,1,by simp,by simp,by simp⟩

def pairs : Subring ((PowerSeries R) × T) where
  carrier := {a | Represents c z a}
  zero_mem' := by change Represents c z (0,0); simpa using polynomial_pair c z (0:Polynomial R)
  one_mem' := by change Represents c z (1,1); simpa using polynomial_pair c z (1:Polynomial R)
  neg_mem' := by
    rintro a ⟨P,Q,hQ,h₁,h₂⟩
    exact ⟨-P,Q,hQ,by simpa using congrArg Neg.neg h₁,by simpa using congrArg Neg.neg h₂⟩
  add_mem' := by
    rintro a b ⟨P,Q,hQ,h₁,h₂⟩ ⟨S,V,hV,h₃,h₄⟩
    refine ⟨P*V+S*Q,Q*V,by simpa using hQ.mul hV,?_,?_⟩
    · push_cast
      change (a.1+b.1)*((Q:(PowerSeries R))*V)=_
      linear_combination (V:(PowerSeries R))*h₁+(Q:(PowerSeries R))*h₃
    · simp only [Prod.snd_add,eval₂_mul,eval₂_add]
      linear_combination V.eval₂ c z*h₂+Q.eval₂ c z*h₄
  mul_mem' := by
    rintro a b ⟨P,Q,hQ,h₁,h₂⟩ ⟨S,V,hV,h₃,h₄⟩
    refine ⟨P*S,Q*V,by simpa using hQ.mul hV,?_,?_⟩
    · push_cast
      change (a.1*b.1)*((Q:(PowerSeries R))*V)=_
      linear_combination b.1*(V:(PowerSeries R))*h₁+(P:(PowerSeries R))*h₃
    · simp only [Prod.snd_mul,eval₂_mul]
      linear_combination b.2*V.eval₂ c z*h₂+P.eval₂ c z*h₄

lemma unique (a b : pairs c z) (h : a.val.1=b.val.1) : a.val.2=b.val.2 := by
  obtain ⟨P,Q,hQ,h₁,h₂⟩ := a.property
  obtain ⟨S,V,hV,h₃,h₄⟩ := b.property
  have hpoly : P*V=S*Q := by
    apply Polynomial.coe_injective
    rw [Polynomial.coe_mul,Polynomial.coe_mul,←h₁,←h₃,h]; ring
  have he := congrArg (fun F : Polynomial R => F.eval₂ c z) hpoly
  simp only [eval₂_mul] at he
  apply (hQ.mul hV).mul_right_cancel
  linear_combination V.eval₂ c z*h₂ - Q.eval₂ c z*h₄ + he

def constants : R →+* pairs c z :=
  (RingHom.prod (PowerSeries.C (R:=R)) c).codRestrict _ (fun a => by
    change Represents c z (PowerSeries.C a,c a)
    simpa using polynomial_pair c z (Polynomial.C a))

def variablePair : pairs c z := ⟨(PowerSeries.X,z),by change Represents c z (PowerSeries.X,z); simpa using polynomial_pair c z (Polynomial.X (R:=R))⟩

end
end A372214.Rational

-- B2Specialize

namespace A372214.Primitive
open PowerSeries A372214.Cyclotomic A372214.Completion A372214.Taylor A372214.Rational
noncomputable section
variable {p : ℕ} [Fact p.Prime]

lemma expPoly (hp : 5≤p) (e : ℕ) :
    ∃ P : Polynomial (Res p e), (P:PowerSeries (Res p e))=
      PowerSeries.map (PadicInt.toZModPow (e+1)) (smallExp hp (p:(ℤ_[p])) (dvd_refl _)) ∧
      P.map HahnSeries.C=pol e (expR hp) := by
  let h := PadicInt.toZModPow (p:=p) (e+1)
  let E := smallExp hp (p:(ℤ_[p])) (dvd_refl _)
  let N := 4*(e+2)
  have he (n : ℕ) : expCoeff hp (p:(ℤ_[p])) (dvd_refl _) n=divided hp 0 (by decide) n := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) : (n.factorial:(ℤ_[p]))≠0)
    exact (factorial_mul_coeff ..).trans (divided_spec hp 0 (by decide) n).symm
  have eq : ((trunc N (PowerSeries.map h E)):PowerSeries (Res p e))=PowerSeries.map h E := by
    ext n
    rw [Polynomial.coeff_coe,coeff_trunc]
    split_ifs with hn
    · rfl
    · rw [coeff_map]; change 0=h (coeff n (mk _))
      rw [coeff_mk,he,divided_vanish hp 0 (by decide) e n (by dsimp [N] at hn; omega)]
  refine ⟨_,eq,?_⟩
  ext n : 1
  have hc := congrArg (coeff n) eq
  rw [Polynomial.coeff_coe,coeff_map] at hc
  rw [Polynomial.coeff_map,hc,pol_coeff,expR_series,coeff_map,coeff_scalar]

lemma fraction_pair (hp : 5≤p) (a : ℕ) (ha : 0<a) (hap : a<p) (e : ℕ) :
    Represents HahnSeries.C (place e (branchZ hp))
      (expand a ha.ne' (P p e 1),project e (branchFraction hp a ha hap 1)) := by
  let N := numerator p e 1
  let Q := den p e
  let t := (Polynomial.X (R:=Res p e))^a
  let z := place e (branchZ hp)
  refine ⟨N.comp t,Q.comp t,?_,?_,?_⟩
  · simp only [Polynomial.eval₂_comp,Polynomial.eval₂_pow,Polynomial.eval₂_X,t,den,Q,Polynomial.eval₂_sub,
      Polynomial.eval₂_one]
    exact branch_den_unit hp a ha hap e (e+1)
  · have h := congrArg (expand a ha.ne') (fraction p e 1)
    have poly (P : Polynomial (Res p e)) : expand a ha.ne' (P:PowerSeries (Res p e))=(P.comp t:Polynomial (Res p e)) := by
      induction P using Polynomial.induction_on' with
      | add P S hP hS => simp only [Polynomial.coe_add,map_add,Polynomial.add_comp,hP,hS]
      | monomial n c => simp [Polynomial.monomial_comp,PowerSeries.monomial_eq_C_mul_X_pow,expand_C,←pow_mul,t]
    rw [←poly N,←poly Q]
    simpa only [Q,den,Polynomial.coe_sub,Polynomial.coe_pow,Polynomial.coe_one,Polynomial.coe_X,map_mul] using h
  · simp only [Polynomial.eval₂_comp,t,Polynomial.eval₂_pow,Polynomial.eval₂_X,Q,den,Polynomial.eval₂_one,Polynomial.eval₂_sub]
    exact eval_mul_den p e 1 (HahnSeries.C (Γ:=ℤ)) (z^a) (branch_den_unit hp a ha hap e (e+1))

lemma g_specialization (hp : 5≤p) :
    let z := regular (branchZ hp)
    (1-z)^(2*p)*(1-z^(3*p))=expAt hp (polyG hp)*(1-z^p)^2*(1-z^3)^p := by
  intro z
  apply extL; intro e
  let c := HahnSeries.C (Γ:=ℤ) (R:=Res p e)
  let Z := project e z
  let t := variablePair c Z
  let h := PadicInt.toZModPow (p:=p) (e+1)
  let f (a : ℕ) (ha : 0<a) (hap : a<p) : pairs c Z :=
    ⟨_,fraction_pair hp a ha hap e⟩
  let g := -2*f 1 (by decide) (by omega)+f 3 (by decide) (by omega)
  have hmapexp (F : (PowerSeries (ℤ_[p]))) : PowerSeries.map h (expand 3 (by decide) F)=expand 3 (by decide) (PowerSeries.map h F) := by
    ext n; simp only [coeff_map,coeff_expand]; split_ifs <;> simp
  have hG : g.val.1=PowerSeries.map h (freeG (p:=p)) := by
    change -2*expand 1 _ (P p e 1)+expand 3 _ (P p e 1)=_
    rw [expand_one_apply,freeG,map_add,map_mul,map_neg,map_ofNat,hmapexp,freeP_reduce]
  have hG' : g.val.2=project e (polyG hp) := by
    change -2*project e _+project e _=_
    rw [polyG,map_add,map_mul,map_intCast]; norm_num
  obtain ⟨P,hP,hP'⟩ := expPoly hp e
  let E := P.eval₂ (constants c Z) g
  let l := (RingHom.fst _ _).comp (pairs c Z).subtype
  let r := (RingHom.snd _ _).comp (pairs c Z).subtype
  have hl : l E=PowerSeries.map h (subst freeG (smallExp hp (p:(ℤ_[p])) (dvd_refl _))) := by
    have h0 : constantCoeff (freeG (p:=p))=0 := by
      rw [freeG,map_add,map_mul,freeP_zero,mul_zero,zero_add,←coeff_zero_eq_constantCoeff_apply,coeff_expand,if_pos (dvd_zero _),Nat.zero_div,coeff_zero_eq_constantCoeff_apply,freeP_zero]
    have hg0 : constantCoeff g.val.1=0 := by
      rw [hG,←coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,h0,map_zero]
    have hm : PowerSeries.map h (subst freeG (smallExp hp (p:(ℤ_[p])) (dvd_refl _)))=
        subst g.val.1 (P:PowerSeries (Res p e)) := by
      rw [hG,hP]
      exact PowerSeries.map_subst (h:=h) (HasSubst.of_constantCoeff_zero' h0) _
    rw [hm,subst_coe (HasSubst.of_constantCoeff_zero' hg0)]
    change l (P.eval₂ _ _)=P.eval₂ PowerSeries.C _
    rw [Polynomial.hom_eval₂]; rfl
  have hr : r E=project e (expAt hp (polyG hp)) := by
    change r (P.eval₂ _ _)=Polynomial.eval _ (pol e (expR hp))
    rw [←hP',Polynomial.eval_map,Polynomial.hom_eval₂]
    change P.eval₂ c g.val.2=P.eval₂ c _
    rw [hG']
  have hf := congrArg (PowerSeries.map h) (free_ratio (p:=p) hp)
  simp only [map_mul,map_pow,map_sub,map_one,PowerSeries.map_X,←hl] at hf
  let U := (1-t)^(2*p)*(1-t^(3*p))
  let V := E*(1-t^p)^2*(1-t^3)^p
  have hfst : l U=l V := by
    simpa only [U,V,map_mul,map_pow,map_sub,map_one,show l t=X from rfl] using hf
  have he : r U=r V := unique c Z U V hfst
  simp only [U,V,map_mul,map_pow,map_sub,map_one,show r t=Z from rfl] at he
  rw [hr] at he
  simpa only [map_mul,map_pow,map_sub,map_one] using he


lemma exp_regular (hp : 5≤p) (L : (PowerSeries (ℤ_[p]))) (h0 : constantCoeff L=0) :
    expAt hp (regular L)=regular (subst L (smallExp hp (p:(ℤ_[p])) (dvd_refl _))) := by
  apply extL; intro e
  obtain ⟨P,hP,hP'⟩ := expPoly hp e
  let h := PadicInt.toZModPow (p:=p) (e+1)
  let S := PowerSeries.map h L
  have hS : constantCoeff S=0 := by rw [←coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,h0,map_zero]
  have he : PowerSeries.map h (subst L (smallExp hp (p:(ℤ_[p])) (dvd_refl _)))=subst S (P:PowerSeries (Res p e)) := by
    rw [hP]; exact PowerSeries.map_subst (h:=h) (HasSubst.of_constantCoeff_zero' h0) _
  change (pol e (expR hp)).eval (place e L)=HahnSeries.ofPowerSeries ℤ _ (PowerSeries.map h _)
  rw [←hP',Polynomial.eval_map,he,subst_coe (HasSubst.of_constantCoeff_zero' hS)]
  change _=HahnSeries.ofPowerSeries ℤ _ (P.eval₂ PowerSeries.C S)
  rw [Polynomial.hom_eval₂]
  congr 1
  ext a : 1
  exact (HahnSeries.ofPowerSeries_C (Γ:=ℤ) a).symm

end
end A372214.Primitive

-- B2Cartier

namespace A372214.Cartier
open PowerSeries Finset A372214.Framing A372214.Cyclotomic
noncomputable section
variable {R : Type*} [CommRing R]

def cut (p : ℕ) (F : PowerSeries R) := mk fun n => coeff (p*n) F

@[simp] lemma coeff_cut (p n : ℕ) (F : PowerSeries R) : coeff n (cut p F)=coeff (p*n) F := coeff_mk ..

theorem coeff_p_mul_expand_mul {R : Type*} [CommRing R] (A B : R⟦X⟧) (N : ℕ) :
    ∀ (p : ℕ) (hp : p ≠ 0), coeff (p * N) (expand p hp A * B) =
      ∑ x ∈ antidiagonal N, coeff x.1 A * coeff (p * x.2) B := by
  intro p hp
  rw [coeff_mul]
  let f : ℕ × ℕ → R := fun x => coeff x.1 (expand p hp A) * coeff x.2 B
  have hzero : ∀ x ∈ antidiagonal (p * N),
      x ∉ (antidiagonal N).image (fun y => (p * y.1, p * y.2)) → f x = 0 := by
    intro x hx hnot
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    dsimp only [f]
    rw [coeff_expand]
    split_ifs with hdiv
    · exfalso; apply hnot
      rw [Finset.mem_image]
      obtain ⟨a, ha⟩ := hdiv
      have hp0 : 0 < p := Nat.pos_of_ne_zero hp
      have ha_le : p * a ≤ p * N := by omega
      have haN : a ≤ N := Nat.le_of_mul_le_mul_left ha_le hp0
      have hb' : x.2 = p * (N - a) := by
        rw [Nat.mul_sub_left_distrib]; omega
      refine ⟨(a, N - a), ?_, by ext <;> simp [ha, hb']⟩
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      omega
    · ring
  rw [← Finset.sum_subset (fun y hy => ?_) hzero]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun y _ => ?_
      dsimp only [f]
      rw [coeff_expand]
      rw [if_pos (dvd_mul_right p y.1), Nat.mul_div_cancel_left y.1 (Nat.pos_of_ne_zero hp)]
    · intro x _ y _ hxy
      have h1 : p * x.1 = p * y.1 := congrArg Prod.fst hxy
      have h2 : p * x.2 = p * y.2 := congrArg Prod.snd hxy
      have hp0 : 0 < p := Nat.pos_of_ne_zero hp
      exact Prod.ext (Nat.mul_left_cancel hp0 h1) (Nat.mul_left_cancel hp0 h2)
  · rw [Finset.mem_image] at hy
    obtain ⟨y, hy', rfl⟩ := hy
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hy' ⊢
    calc p * y.1 + p * y.2 = p * (y.1 + y.2) := by ring
      _ = p * N := by rw [hy']


lemma cut_mul (p : ℕ) (hp : p≠0) (F G : PowerSeries R) :
    cut p (expand p hp F*G)=F*cut p G := by
  ext k
  rw [coeff_cut,coeff_p_mul_expand_mul,coeff_mul]
  simp only [coeff_cut]

lemma cut_theta (p : ℕ) (F : PowerSeries R) :
    cut p (theta F)=C (p:R)*theta (cut p F) := by
  ext n
  simp only [coeff_C_mul,coeff_theta,coeff_cut,Nat.cast_mul]; ring

lemma cut_sub (p : ℕ) (F G : PowerSeries R) : cut p (F-G)=cut p F-cut p G := by ext; simp
lemma cut_C_mul (p : ℕ) (c : R) (F : PowerSeries R) : cut p (C c*F)=C c*cut p F := by ext; simp

theorem second_to_cartier {p : ℕ} (hp : p≠0) {c : R} {L b A V : PowerSeries R}
    (hv : theta V=C c*L^2-expand p hp b*A) :
    C (p:R)*theta (cut p V)=C c*cut p (L^2)-b*cut p A := by
  rw [←cut_theta,hv,cut_sub,cut_C_mul,cut_mul]

end
end A372214.Cartier

-- B2PrimitiveIdentity

namespace A372214.Primitive
open PowerSeries A372214.Cyclotomic A372214.Completion A372214.Framing A372214.Taylor
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def formulaA (hp : 5≤p) (L S₂ : (laurentRing p)) := L*polyG hp-polyH hp+S₂
def formulaV (hp : 5≤p) (c : (ℤ_[p])) (L S₃ : (laurentRing p)) := polyT hp-L*polyH hp+scalar c*L^2*polyG hp-S₃

theorem primitive_derivatives (hp : 5≤p) (c : (ℤ_[p])) (hc : 2*c=1) (L S₂ S₃ d : (laurentRing p))
    (b : PowerSeries (ℤ_[p])) (hb : theta (branchZ hp)=b*branchZ hp)
    (hg : diff (polyG hp)=1-d*regular b)
    (h₂ : diff S₂= -polyG hp*diff L+(polyG hp+L*d)*regular b)
    (h₃ : diff S₃= -S₂*diff L+(S₂-scalar c*L^2*d)*regular b) :
    diff (formulaA hp L S₂)=L ∧
    diff (formulaV hp c L S₃)=scalar c*L^2-formulaA hp L S₂*(regular b-diff L) := by
  have hc' := congrArg (scalar (p:=p)) hc
  rw [map_mul,map_ofNat,map_one] at hc'
  have hm (x y : (laurentRing p)) : diff (x*y)=diff x*y+x*diff y := euler_mul ..
  constructor
  · rw [formulaA,map_add,map_sub,hm,hg,diff_H hp b hb,h₂]; ring
  · rw [formulaV,map_sub,map_add,map_sub,hm,hm,hm,pow_two L,hm,diff_scalar,hg,diff_H hp b hb,
      diff_T hp b hb,h₃,formulaA]
    linear_combination L*polyG hp*diff L*hc'

lemma regular_inj : Function.Injective (regular (p:=p)) := by
  intro F G h
  ext n
  apply PadicInt.ext_of_toZModPow.mp
  intro e
  cases e with
  | zero =>
    have : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim ..
  | succ e =>
    have he := congrArg (fun a : (laurentRing p) => (project e a).coeff (n:ℤ)) h
    change (HahnSeries.ofPowerSeries ℤ _ (PowerSeries.map _ F)).coeff (n:ℤ)=
      (HahnSeries.ofPowerSeries ℤ _ (PowerSeries.map _ G)).coeff (n:ℤ) at he
    simpa only [HahnSeries.ofPowerSeries_apply_coeff,coeff_map] using he

theorem identify_regular (hp : 5≤p) (A : (laurentRing p)) (L : PowerSeries (ℤ_[p]))
    (hl : PowerSeries.map (algebraMap (ℤ_[p]) ℚ_[p]) L=defect hp)
    (ha : diff A=regular L) (hz : constantCoeff (regularPart A.property)=0) :
    A=regular (regularPart A.property) ∧
      PowerSeries.map (algebraMap (ℤ_[p]) ℚ_[p]) (regularPart A.property)=canonical hp := by
  have hreg := regular_of_derivative A L ha
  refine ⟨hreg,(integral_unique ?_ ?_).symm⟩
  · rw [←coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,hz,map_zero]
  · have hθ : theta (regularPart A.property)=L := by
      apply regular_inj
      rw [←euler_regular,←hreg]
      exact ha
    rw [←hl,←hθ]
    ext n; simp only [coeff_theta,coeff_map,map_mul,map_natCast]

end
end A372214.Primitive

-- B2BranchUnits

namespace A372214.Primitive
open A372214.Cyclotomic A372214.Completion A372214.Taylor PowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
lemma complete_unit (x : (laurentRing p)) (h : ∀ e, IsUnit (project e x)) : IsUnit x := by
  let y (e : ℕ) := (↑(h e).unit⁻¹:LaurentAt p e)
  have hc (e : ℕ) : project e x*y e=1 := (h e).unit.mul_inv
  have hy : LaurentCompatible y := by
    intro e E he k
    let r := mapL (reduce p e E he)
    have eq : r (y E)=y e := by
      apply (h e).mul_left_cancel
      have h' := congrArg r (hc E)
      rw [map_mul,map_one,project_reduce] at h'
      exact h'.trans (hc e).symm
    exact congrArg (fun a : LaurentAt p e => a.coeff k) eq
  exact isUnit_iff_exists_inv.mpr ⟨⟨y,hy⟩,extL (fun e => hc e)⟩

def Z (hp : 5≤p) := regular (branchZ hp)
def Vz (hp : 5≤p) := regular (expand p (Fact.out : p.Prime).ne_zero (branchZ hp))
def s (p : ℕ) [Fact p.Prime] := regular (X:PowerSeries ℤ_[p])

lemma unit_Z (hp : 5≤p) : IsUnit (Z hp) := by
  apply IsUnit.map regular
  apply isUnit_iff_constantCoeff.mpr
  rw [show constantCoeff (branchZ hp)=1 from Symmetric.cc_z _ _]; exact isUnit_one

lemma unit_s : IsUnit (s p) := by
  apply complete_unit; intro e
  change IsUnit (HahnSeries.ofPowerSeries ℤ _ (PowerSeries.map _ X))
  rw [PowerSeries.map_X]; exact local_unit _ constantCoeff_X (by simp)

lemma unit_denZ (hp : 5≤p) (a : ℕ) (ha : 0<a) (hap : a<p) (m : ℕ) :
    IsUnit (1-(Z hp^a)^(p^m)) := by
  apply complete_unit; intro e
  simp only [map_sub,map_one,map_pow]
  exact branch_den_unit hp a ha hap e m

lemma branch_square (hp : 5≤p) :
    s p^2*(1-Z hp^3)^2=Z hp*(1-Z hp)^4 := by
  let z := branchZ hp
  let w := Symmetric.w (R:=(ℤ_[p])) (by exact_mod_cast padic_unit_of_lt (p:=p) (k:=2) (by decide) (by omega))
    (by exact_mod_cast padic_unit_of_lt (p:=p) (k:=3) (by decide) (by omega))
  have h : X*(z^2+z+1)=(z-1)*w := Symmetric.branch _ _
  have hh : X*(1-z^3)= -(z-1)^2*w := by linear_combination (1-z)*h
  have sq : X^2*(1-z^3)^2=z*(1-z)^4 := by
    have he := congrArg (fun a : PowerSeries (ℤ_[p]) => a^2) hh
    change X^2*(1-z^3)^2=w^2*(1-z)^4
    linear_combination he
  simpa only [s,Z,map_mul,map_pow,map_sub,map_one] using congrArg regular sq

lemma expanded_square (hp : 5≤p) :
    (s p^p)^2*(1-Vz hp^3)^2=Vz hp*(1-Vz hp)^4 := by
  have he := branch_square hp
  have h : (X:PowerSeries (ℤ_[p]))^2*(1-branchZ hp^3)^2=branchZ hp*(1-branchZ hp)^4 := by
    apply regular_inj
    simpa only [s,Z,map_mul,map_pow,map_sub,map_one] using he
  have hx := congrArg (expand p (Fact.out : p.Prime).ne_zero) h
  simp only [map_mul,map_pow,map_sub,map_one,expand_X] at hx
  exact (show _ from by simpa only [Vz,s,map_mul,map_pow,map_sub,map_one] using congrArg regular hx)


lemma unit_denV (hp : 5≤p) (a : ℕ) (ha : 0<a) (hap : a<p) : IsUnit (1-Vz hp^a) := by
  let z := branchZ hp
  have cc : constantCoeff z=1 := Symmetric.cc_z _ _
  have lin : coeff 1 z=3 := Symmetric.linear_z _ _
  have hl : IsUnit (coeff 1 (1-z^a)) := by
    simpa [coeff_one_pow_at_one z cc,lin] using
      ((padic_unit_of_lt ha hap).mul (show IsUnit (3:(ℤ_[p])) by
        exact_mod_cast padic_unit_of_lt (p:=p) (k:=3) (by decide) (by omega))).neg
  obtain ⟨U,hU⟩ := X_dvd_iff.mpr (show constantCoeff (1-z^a)=0 by simp [cc])
  have hunit : IsUnit U := isUnit_iff_constantCoeff.mpr (by simpa [hU,coeff_one_mul] using hl)
  let h := (regular (p:=p)).comp (expand p (Fact.out : p.Prime).ne_zero).toRingHom
  have he := congrArg h hU
  simp only [map_sub,map_one,map_pow,map_mul] at he
  change IsUnit (1-(h z)^a)
  rw [he]
  have hx : IsUnit (h X) := by
    change IsUnit (regular (expand p _ X)); rw [expand_X,map_pow]; exact (unit_s (p:=p)).pow _
  exact hx.mul (hunit.map h)

end
end A372214.Primitive

-- B2Involution

namespace A372214.Completion
open A372214.Cyclotomic HahnSeries PowerSeries
noncomputable section
variable {R : Type*} [CommRing R]

def twist (F : LaurentSeries R) : LaurentSeries R where
  coeff n := (n.negOnePow:R)*F.coeff n
  isPWO_support' := F.isPWO_support.mono fun n hn hz => hn (by simp [hz])

lemma twist_coeff (F : LaurentSeries R) (n : ℤ) :
    (twist F).coeff n=(n.negOnePow:R)*F.coeff n := rfl

lemma twist_support (F : LaurentSeries R) : (twist F).support ⊆ F.support :=
  fun n hn hz => hn (by simp [twist_coeff,hz])

def reflL : LaurentSeries R →+* LaurentSeries R where
  toFun := twist
  map_zero' := by ext n; simp [twist_coeff]
  map_one' := by
    ext n
    rw [twist_coeff,HahnSeries.coeff_one]
    split_ifs with h
    · subst n; simp
    · simp
  map_add' F G := by ext n; simp [twist_coeff,mul_add]
  map_mul' F G := by
    ext k
    have hs (A : LaurentSeries R) : (twist A).support=A.support := by
      apply Set.Subset.antisymm (twist_support A)
      intro n hn hz
      change (n.negOnePow:R)*A.coeff n=0 at hz
      apply hn
      apply (n.negOnePow.isUnit.map (Int.castRingHom R)).mul_left_cancel
      rw [mul_zero]; exact hz
    simp only [twist_coeff,HahnSeries.coeff_mul,hs,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ij hij
    have he := (Finset.mem_antidiagonal.mp hij).2.2
    rw [←he,Int.negOnePow_add,Units.val_mul,Int.cast_mul] <;> try rw [twist_coeff,twist_coeff]
    ring

def reflect {p : ℕ} : laurentRing p →+* laurentRing p where
  toFun F := ⟨fun e => reflL (project e F),by
    intro e E h k
    change reduce p e E h ((k.negOnePow:Res p E)*(F.val E).coeff k)=(k.negOnePow:Res p e)*(F.val e).coeff k
    rw [map_mul,map_intCast,F.property]⟩
  map_zero' := extL fun _ => reflL.map_zero
  map_one' := extL fun _ => reflL.map_one
  map_add' F G := extL fun _ => reflL.map_add _ _
  map_mul' F G := extL fun _ => reflL.map_mul _ _

lemma reflect_regular {p : ℕ} [Fact p.Prime] (F : PowerSeries ℤ_[p]) :
    reflect (regular F)=regular (rescale (-1) F) := by
  apply extL; intro e; ext k
  change (k.negOnePow:Res p e)*(place e F).coeff k=(place e (rescale (-1) F)).coeff k
  by_cases hk : k<0
  · simp only [place,RingHom.comp_apply,neg_coeff_regular _ hk,mul_zero]
  · lift k to ℕ using (by omega) with n
    simp [place,HahnSeries.ofPowerSeries_apply_coeff]
    
lemma reflect_scalar {p : ℕ} [Fact p.Prime] (c : ℤ_[p]) : reflect (scalar c)=scalar c := by
  change reflect (regular (PowerSeries.C c))=_
  rw [reflect_regular]; apply congrArg regular
  ext n; cases n <;> simp [PowerSeries.coeff_C]

lemma odd_constant_zero {p : ℕ} [Fact p.Prime] (F : laurentRing p)
    (h : reflect F= -F) : constantCoeff (regularPart F.property)=0 := by
  have eq (a b : laurentRing p) (hb : ∀ e, (project e a).coeff 0= -(project e b).coeff 0) :
      coeffLimit (scalarAt a.property 0)= -coeffLimit (scalarAt b.property 0) := by
    apply PadicInt.ext_of_toZModPow.mp; intro n
    cases n with
    | zero =>
      have : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
      exact Subsingleton.elim ..
    | succ e => rw [map_neg,coeffLift,coeffLift]; exact hb e
  have he : ∀ e, (project e F).coeff 0= -(project e F).coeff 0 := by
    intro e
    have hh := congrArg (fun a : laurentRing p => (project e a).coeff 0) h
    change ((0:ℤ).negOnePow:Res p e)*(project e F).coeff 0=((-project e F).coeff 0) at hh
    simpa using hh
  have hh := eq F F he
  change coeffLimit (scalarAt F.property (0:ℤ))=0
  apply mul_left_cancel₀ (by norm_num : (2:ℤ_[p])≠0)
  linear_combination hh

lemma reflect_at_odd {p : ℕ} (F : restricted p) (x : laurentRing p) (hx : reflect x= -x)
    (hF : ∀ n, reflect (PowerSeries.coeff n F.val)= -((-1:laurentRing p)^n)*PowerSeries.coeff n F.val) :
    reflect (atPoint x F)= -atPoint x F := by
  apply extL; intro e
  let H := pol e F
  let t := project e x
  have h (n : ℕ) : reflL (H.coeff n)= -((-1:LaurentAt p e)^n)*H.coeff n := by
    have hh := congrArg (project e) (hF n)
    rw [map_mul,map_neg,map_pow,map_neg,map_one] at hh
    rw [show project e (reflect (PowerSeries.coeff n F.val))=reflL (project e (PowerSeries.coeff n F.val)) from rfl] at hh
    simpa only [H,pol_coeff] using hh
  have ht : reflL t= -t := (congrArg (project e) hx).trans (map_neg ..)
  change reflL (H.eval t)= -(H.eval t)
  rw [Polynomial.eval_eq_sum_range,map_sum,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro n _
  rw [map_mul,map_pow,h,ht,neg_eq_neg_one_mul t,mul_pow]
  have hsign : (-1:LaurentAt p e)^n*(-1)^n=1 := by rw [←mul_pow]; simp
  linear_combination -(H.coeff n*t^n)*hsign

end
end A372214.Completion

-- B2Symmetry

namespace A372214.Primitive
open A372214.Cyclotomic A372214.Completion A372214.Framing PowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def rootUnit (hp : 5≤p) : (PowerSeries (ℤ_[p]))ˣ :=
  (isUnit_iff_constantCoeff.mpr (show IsUnit (constantCoeff (Symmetric.w
      (R:=(ℤ_[p])) (by exact_mod_cast padic_unit_of_lt (p:=p) (k:=2) (by decide) (by omega))
      (by exact_mod_cast padic_unit_of_lt (p:=p) (k:=3) (by decide) (by omega)))) by
    rw [Symmetric.cc_w]; exact isUnit_one)).unit

lemma root_cc (hp : 5≤p) : constantCoeff (rootUnit hp:(PowerSeries (ℤ_[p])))=1 := Symmetric.cc_w _ _
lemma root_sq (hp : 5≤p) : (rootUnit hp:(PowerSeries (ℤ_[p])))^2=branchZ hp := rfl

lemma root_symmetry (hp : 5≤p) : (rescale (-1) (rootUnit hp:(PowerSeries (ℤ_[p]))))*(rootUnit hp:(PowerSeries (ℤ_[p])))=1 := by
  let a : (PowerSeries (ℤ_[p])) := rootUnit hp
  let b := rescale (-1) a
  have h : X*(a^4+a^2+1)=(a^2-1)*a := by
    have hh : X*((a^2)^2+a^2+1)=(a^2-1)*a := Symmetric.branch _ _
    simpa only [←pow_mul] using hh
  have hr := congrArg (rescale (-1:(ℤ_[p]))) h
  simp only [map_mul,map_pow,map_add,map_sub,map_one,rescale_neg_one_X] at hr
  change -X*(b^4+b^2+1)=(b^2-1)*b at hr
  let Q := a^3*b^2-a^3+a^2*b^3+2*a^2*b+2*a*b^2+a-b^3+b
  have hq : (b*a-1)*Q=0 := by
    dsimp [Q]
    linear_combination -(b^4+b^2+1)*h-(a^4+a^2+1)*hr
  have ha : constantCoeff a=1 := root_cc hp
  have hb : constantCoeff b=1 := by
    rw [←coeff_zero_eq_constantCoeff_apply,coeff_rescale,pow_zero,one_mul,coeff_zero_eq_constantCoeff_apply,ha]
  have h6 : IsUnit (6:(ℤ_[p])) := by
    have h2 := padic_unit_of_lt (p:=p) (k:=2) (by decide) (by omega)
    have h3 := padic_unit_of_lt (p:=p) (k:=3) (by decide) (by omega)
    convert h2.mul h3 using 1; norm_num
  have hu : IsUnit Q := isUnit_iff_constantCoeff.mpr (by
    simpa only [Q,map_add,map_sub,map_pow,map_mul,map_ofNat,ha,hb,one_pow,mul_one,one_mul,
      show (1:(ℤ_[p]))-1+1+2+2+1-1+1=6 by ring] using h6)
  apply sub_eq_zero.mp
  exact hu.mul_right_cancel (hq.trans (zero_mul Q).symm)

lemma z_symmetry (hp : 5≤p) : rescale (-1) (branchZ hp)*branchZ hp=1 := by
  rw [←root_sq,map_pow,←mul_pow,root_symmetry,one_pow]

lemma rescale_theta (F : (PowerSeries (ℤ_[p]))) : rescale (-1) (theta F)=theta (rescale (-1) F) := by
  ext n; simp; ring

lemma rescale_expand (hp : 5≤p) (F : (PowerSeries (ℤ_[p]))) :
    rescale (-1) (expand p (Fact.out : p.Prime).ne_zero F)=
      expand p (Fact.out : p.Prime).ne_zero (rescale (-1) F) := by
  ext n
  rw [coeff_rescale,coeff_expand,coeff_expand]
  by_cases h : p∣n
  · obtain ⟨k,rfl⟩ := h
    rw [if_pos (dvd_mul_right p k),Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos,coeff_rescale,pow_mul,
      ((Fact.out : p.Prime).odd_of_ne_two (by omega)).neg_one_pow,if_pos (dvd_mul_right p k)]
  · simp [h]

lemma input_antipodal (hp : 5≤p) (b : (PowerSeries (ℤ_[p]))) (hb : theta (branchZ hp)=b*branchZ hp) :
    rescale (-1) b+b=0 := by
  let r := rescale (-1:(ℤ_[p]))
  let z := branchZ hp
  have he := congrArg theta (z_symmetry hp)
  rw [theta_mul,←rescale_theta,hb,map_mul,theta_one] at he
  have hprod : r z*z=1 := z_symmetry hp
  have oddb : r b+b=0 := by
    change r b*r z*z+r z*(b*z)=0 at he
    rw [show r b*r z*z+r z*(b*z)=(r b+b)*(r z*z) by ring,hprod,mul_one] at he
    exact he
  exact oddb

lemma defect_odd (hp : 5≤p) (b L : (PowerSeries (ℤ_[p]))) (hb : theta (branchZ hp)=b*branchZ hp)
    (hL : theta L=b-expand p (Fact.out : p.Prime).ne_zero b) (h0 : constantCoeff L=0) :
    rescale (-1) L= -L := by
  let r := rescale (-1:(ℤ_[p]))
  have oddb : r b+b=0 := input_antipodal hp b hb
  have hh : theta (r L+L)=0 := by
    rw [theta_add,←rescale_theta,hL,map_sub,rescale_expand hp]
    have eq := congrArg (expand p (Fact.out : p.Prime).ne_zero) oddb
    rw [map_add,map_zero] at eq
    linear_combination oddb-eq
  have cc : constantCoeff (r L+L)=0 := by
    rw [map_add,←coeff_zero_eq_constantCoeff_apply,coeff_rescale,pow_zero,one_mul,coeff_zero_eq_constantCoeff_apply,h0,add_zero]
  have he := theta_eq_zero hh
  rw [cc,map_zero] at he
  exact eq_neg_of_add_eq_zero_left he

end
end A372214.Primitive

-- B2Reversal

namespace A372214.Cyclotomic
open Polynomial Finset
noncomputable section
variable {p : ℕ} [Fact p.Prime]

lemma weight_reverse (e j k : ℕ) (h : k≤p^(e+1)) :
    weight p e j (p^(e+1)-k)=(-1:Res p e)^j*weight p e j k := by
  let N := p^(e+1)
  have hd : p∣N := dvd_pow_self _ (Nat.succ_ne_zero _)
  have hmod : (N:Res p e)=0 := ZMod.natCast_self _
  have hdiv : p∣N-k ↔ p∣k := Nat.dvd_sub_iff_right h hd
  change weight p e j (N-k)=_
  unfold weight
  simp only [hdiv]
  split_ifs with hk
  · simp
  let u := unitIndex (Fact.out : p.Prime) e k hk
  have hu : (u:Res p e)=k := ZMod.coe_unitOfCoprime ..
  rw [Nat.cast_sub h,hmod,zero_sub,←hu,show -(u:Res p e)=((-u):(Res p e)ˣ) from rfl,ZMod.inv_coe_unit,ZMod.inv_coe_unit]
  rw [inv_neg,Units.val_neg,neg_eq_neg_one_mul,mul_pow]

lemma evaluate_reverse {R : Type*} [CommRing R] (e j : ℕ) (c : Res p e →+* R)
    (z : Rˣ) (h : IsUnit (1-(z:R)^(p^(e+1)))) (hi : IsUnit (1-(↑z⁻¹:R)^(p^(e+1)))) :
    evaluate p e j c (↑z⁻¹:R) hi=(-1:R)^(j+1)*evaluate p e j c (z:R) h := by
  let N := p^(e+1)
  let f := numerator p e j
  have hsum (w : R) : f.eval₂ c w=∑ k ∈ range (N+1),c (weight p e j k)*w^k := by
    have hh := PowerSeries.eval₂_trunc_eq_sum_range w c N (P p e j)
    rw [sum_range_succ]
    have hN : p∣N := dvd_pow_self _ (Nat.succ_ne_zero _)
    simp only [weight,hN,if_true,map_zero,zero_mul,add_zero]
    simpa only [f,numerator,N,P,PowerSeries.coeff_mk,weight] using hh
  have hpow (k : ℕ) (hk : k≤N) : (↑z⁻¹:R)^k*(z:R)^N=(z:R)^(N-k) := by
    nth_rw 1 [show N=k+(N-k) by omega]
    rw [pow_add,←mul_assoc,←mul_pow,z.inv_mul,one_pow,one_mul]
  have rev : f.eval₂ c (↑z⁻¹:R)*(z:R)^N=(-1:R)^j*f.eval₂ c (z:R) := by
    rw [hsum,hsum,sum_mul,mul_sum,←sum_range_reflect (fun k => (-1:R)^j*(c (weight p e j k)*(z:R)^k)) (N+1)]
    apply sum_congr rfl
    intro k hk
    have hk' : k≤N := by simpa only [mem_range,Nat.lt_succ_iff] using hk
    rw [Nat.add_sub_cancel,mul_assoc,hpow _ hk',weight_reverse e j k hk',map_mul,map_pow,map_neg,map_one]
    have hsign : (-1:R)^j*(-1)^j=1 := by rw [←mul_pow]; simp
    linear_combination -(c (weight p e j k)*(z:R)^(N-k))*hsign
  have hE := eval_mul_den p e j c (z:R) h
  have hI := eval_mul_den p e j c (↑z⁻¹:R) hi
  change evaluate _ _ _ _ _ _*(1-(z:R)^N)=f.eval₂ c (z:R) at hE
  change evaluate _ _ _ _ _ _*(1-(↑z⁻¹:R)^N)=f.eval₂ c (↑z⁻¹:R) at hI
  have hinv : (↑z⁻¹:R)^N*(z:R)^N=1 := by rw [←mul_pow,z.inv_mul,one_pow]
  apply h.mul_right_cancel
  rw [pow_succ]
  linear_combination -(z:R)^N*hI + (-1:R)^j*hE - rev - evaluate p e j c (↑z⁻¹:R) hi*hinv

end
end A372214.Cyclotomic

-- B2LogDerivatives

namespace A372214.Taylor
open Polynomial A372214.Completion
noncomputable section
variable {R : Type*} [CommRing R]

def qpoly : ℕ → Polynomial ℤ
  | 0 => X
  | n+1 => (X+X^2)*(qpoly n).derivative

def qval (n : ℕ) (x : R) : R := (qpoly n).eval₂ (Int.castRingHom R) x

lemma qval_zero (x : R) : qval 0 x=x := Polynomial.eval₂_X ..

lemma diff_q (d : R →+ R) (h1 : d 1=0) (hm : ∀ a b, d (a*b)=d a*b+a*d b)
    (x v : R) (hx : d x=v*(x+x^2)) (n : ℕ) : d (qval n x)=v*qval (n+1) x := by
  let h := Int.castRingHom R
  let P := (qpoly n).map h
  have hz : coefficientDiff d P=0 := by
    ext i
    rw [coefficientDiff_coeff,Polynomial.coeff_zero,Polynomial.coeff_map]
    change d ((qpoly n).coeff i:R)=0
    simpa only [zsmul_one,h1,zsmul_zero] using map_zsmul d ((qpoly n).coeff i) (1:R)
  have he := chain_poly d h1 hm P x
  rw [hz,Polynomial.eval_zero,zero_add,hx,show P.derivative=(qpoly n).derivative.map h from Polynomial.derivative_map ..] at he
  simp only [P,Polynomial.eval_map] at he
  change d ((qpoly n).eval₂ h x)=v*(((X+X^2)*(qpoly n).derivative).eval₂ h x)
  rw [he]; simp only [eval₂_mul,eval₂_add,eval₂_pow,eval₂_X]; ring

def logD (c x y : R) (n : ℕ) : R :=
  (if n=0 then c else 0)-2*qval n x+3^(n+1)*qval n y

lemma diff_logD (d : R →+ R) (h1 : d 1=0) (hm : ∀ a b, d (a*b)=d a*b+a*d b)
    (v c x y : R) (hc : d c=0) (hx : d x=v*(x+x^2))
    (hy : d y=(3*v)*(y+y^2)) (n : ℕ) :
    d (logD c x y n)=v*logD c x y (n+1) := by
  have hcast (k : ℕ) : d (k:R)=0 := by
    simpa only [nsmul_one,h1,nsmul_zero] using map_nsmul d k (1:R)
  have hconst : d (if n=0 then c else 0)=0 := by split_ifs <;> simp [hc]
  have h2 : d (2:R)=0 := hcast 2
  have h3 : d ((3:R)^(n+1))=0 := by exact_mod_cast hcast (3^(n+1))
  unfold logD
  rw [map_add,map_sub,hm,hm,hconst,h2,h3,diff_q d h1 hm x v hx,diff_q d h1 hm y (3*v) hy]
  simp only [Nat.add_one_ne_zero,if_false,pow_succ _ (n+1)]; ring

lemma moebius_diff (d : R →+ R) (h1 : d 1=0) (hm : ∀ a b, d (a*b)=d a*b+a*d b)
    (x u v : R) (h : x*(1-u)=u) (hu : IsUnit (1-u)) (hv : d u=v*u) :
    d x=v*(x+x^2) := by
  have he := congrArg d h
  rw [hm,map_sub,h1,hv] at he
  apply hu.mul_right_cancel
  linear_combination he-v*(x+1)*h

end
end A372214.Taylor

-- B2PathODE

namespace A372214.Taylor
open A372214.Completion A372214.Cyclotomic PowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

lemma cancel_nat (n : ℕ) (hn : n≠0) {x y : (laurentRing p)} (h : (n:(laurentRing p))*x=(n:(laurentRing p))*y) : x=y := by
  apply sub_eq_zero.mp
  apply int_torsion (n:ℤ) (Int.natCast_ne_zero.mpr hn)
  rw [Int.cast_natCast,mul_sub,h,sub_self]

lemma ode_unique {F G L : PowerSeries (laurentRing p)} (h0 : constantCoeff F=constantCoeff G)
    (hf : derivative (laurentRing p) F=L*F) (hg : derivative (laurentRing p) G=L*G) : F=G := by
  ext k : 1
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simpa only [coeff_zero_eq_constantCoeff_apply] using h0
    | succ n =>
      apply cancel_nat (n+1) (by omega)
      have eq : coeff n (L*F)=coeff n (L*G) := by
        rw [coeff_mul,coeff_mul]
        refine Finset.sum_congr rfl (fun ij hij => ?_)
        rw [ih ij.2 (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij; omega)]
      rw [←hf,←hg,coeff_derivative,coeff_derivative] at eq
      push_cast
      linear_combination eq

lemma tail_zero_deriv (hp : 5≤p) (D : ℕ → (laurentRing p)) :
    derivative (laurentRing p) (tailSeries hp 0 (by decide) D)=C (p:(laurentRing p))*tailSeries hp 0 (by decide) (fun i => D (i+1)) := by
  have h := congrArg (derivative (laurentRing p)) (tail_raise hp 0 (by decide) D)
  simp only [pow_zero,mul_one,map_sub,derivative_C,sub_zero,Derivation.leibniz,smul_eq_mul,mul_zero,add_zero,
    deriv_tail] at h
  exact h.symm

theorem moving_taylor (hp : 5≤p) (F : ℕ → PowerSeries (laurentRing p))
    (h : ∀ n, derivative (laurentRing p) (F n)=C (p:(laurentRing p))*F (n+1)) :
    F 0=tailSeries hp 0 (by decide) (fun n => constantCoeff (F n)) := by
  let D := fun n => constantCoeff (F n)
  let T := fun n => tailSeries hp 0 (by decide) (fun i => D (n+i))
  have deriv (n : ℕ) : derivative (laurentRing p) (T n)=C (p:(laurentRing p))*T (n+1) := by
    dsimp only [T]; rw [tail_zero_deriv]; simp only [Nat.add_right_comm n 1,Nat.add_assoc]
  have eq : ∀ k n : ℕ, coeff k (F n)=coeff k (T n) := by
    intro k
    induction k with
    | zero =>
      intro n
      have z : divided hp 0 (by decide) 0=1 := by simpa using divided_spec hp 0 (by decide) 0
      simp only [T,tailSeries,pow_zero,one_mul,coeff_mk,z,map_one,Nat.add_zero,D,coeff_zero_eq_constantCoeff_apply]
    | succ k ih =>
      intro n
      apply cancel_nat (k+1) (by omega)
      have he := congrArg (coeff k) (h n)
      have hd := congrArg (coeff k) (deriv n)
      rw [coeff_derivative,coeff_C_mul,ih] at he
      rw [coeff_derivative,coeff_C_mul] at hd
      push_cast
      linear_combination he-hd
  ext k : 1
  simpa only [T,D,Nat.zero_add] using eq k 0

end
end A372214.Taylor

-- B2Path

namespace A372214.Taylor
open A372214.Cyclotomic A372214.Completion A372214.Primitive PowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def pole {R : Type*} [CommRing R] (w : R) (h : IsUnit (1-w)) := w*(↑h.unit⁻¹:R)
lemma pole_spec {R : Type*} [CommRing R] (w : R) (h : IsUnit (1-w)) : pole w h*(1-w)=w := by
  change (w*↑h.unit⁻¹)*(h.unit:R)=w
  rw [mul_assoc,h.unit.inv_mul,mul_one]

lemma map_pole {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S)
    (w : R) (h : IsUnit (1-w)) (h' : IsUnit (1-g w)) :
    g (pole w h)=pole (g w) h' := by
  apply h'.mul_right_cancel
  rw [pole_spec,←map_one g,←map_sub,←map_mul,pole_spec]

lemma map_logD {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S)
    (c x y : R) (n : ℕ) : g (logD c x y n)=logD (g c) (g x) (g y) n := by
  have q (z : R) : g (qval n z)=qval n (g z) := by
    unfold qval; rw [Polynomial.hom_eval₂]; congr 1; ext; simp
  simp only [logD,map_add,map_sub,map_mul,map_pow,map_ofNat,q,apply_ite g,map_zero]

lemma deriv_expR (hp : 5≤p) : derivative (laurentRing p) (expR hp).val=C (p:(laurentRing p))*(expR hp).val :=
  tail_zero_deriv hp _

lemma cc_expR (hp : 5≤p) : constantCoeff (expR hp).val=1 := by
  rw [expR_series,←coeff_zero_eq_constantCoeff_apply,coeff_map]
  simp [smallExp,expCoeff]

set_option maxHeartbeats 1000000 in
theorem path_identity (hp : 5≤p) (c w : (laurentRing p)) (hc : 2*c=1)
    (h : IsUnit (1-w)) (h3 : IsUnit (1-w^3)) (x : (laurentRing p)) :
    let D := logD c (pole w h) (pole (w^3) h3)
    let t := atPoint x (tail hp 1 (by decide) D)
    let v := w*expAt hp x
    expAt hp t^2*(1-v^3)^2*(1-w)^4=expAt hp x*(1-v)^4*(1-w^3)^2 := by
  let E := expR (p:=p) hp
  let u := C w*E.val
  have u0 : constantCoeff u=w := by simp [u,E,cc_expR]
  have hu : IsUnit (1-u) := isUnit_iff_constantCoeff.mpr (by simpa [u0] using h)
  have hu3 : IsUnit (1-u^3) := isUnit_iff_constantCoeff.mpr (by simpa [u0] using h3)
  let a := pole u hu
  let b := pole (u^3) hu3
  let δ := derivative (laurentRing p)
  have prod (A F : (PowerSeries (laurentRing p))) : δ (A*F)=δ A*F+A*δ F := by rw [Derivation.leibniz]; simp [smul_eq_mul]; ring
  have d1 : δ 1=0 := derivative_one
  have dE : δ E.val=C (p:(laurentRing p))*E.val := deriv_expR hp
  have du : δ u=C (p:(laurentRing p))*u := by dsimp only [u]; rw [prod,derivative_C,dE]; ring
  have du3 : δ (u^3)=(3*C (p:(laurentRing p)))*u^3 := by rw [derivative_pow,du]; norm_num; ring
  have da : δ a=C (p:(laurentRing p))*(a+a^2) :=
    moebius_diff δ.toAddMonoidHom d1 prod _ _ _ (pole_spec u hu) hu du
  have db : δ b=(3*C (p:(laurentRing p)))*(b+b^2) :=
    moebius_diff δ.toAddMonoidHom d1 prod _ _ _ (pole_spec (u^3) hu3) hu3 du3
  let D := logD c (pole w h) (pole (w^3) h3)
  let F := tail hp 1 (by decide) D
  have base (n : ℕ) : constantCoeff (logD (C c) a b n)=D n := by
    rw [map_logD,constantCoeff_C]
    have ha : constantCoeff a=pole w h := (map_pole constantCoeff u hu (by simpa [u0] using h)).trans (by simp [u0])
    have hb : constantCoeff b=pole (w^3) h3 := (map_pole constantCoeff (u^3) hu3 (by simpa [u0] using h3)).trans (by simp [u0])
    rw [ha,hb]
  have dF : δ F.val=logD (C c) a b 0 := by
    have hh := moving_taylor hp (logD (C c) a b)
      (diff_logD δ.toAddMonoidHom d1 prod _ _ a b derivative_C da db)
    change derivative (laurentRing p) (tailSeries hp (0+1) (by decide) D)=_
    rw [deriv_tail hp 0 (by decide) D]
    simpa only [base] using hh.symm
  have f0 : constantCoeff F.val=0 := by
    rw [←coeff_zero_eq_constantCoeff_apply]; exact tail_coeff_lt _ _ _ _ 0 (by decide)
  let Y := compR E F f0
  have y0 : constantCoeff Y.val=1 := (Framing.cc_subst_eq f0 _).trans (cc_expR hp)
  have dY : δ Y.val=C (p:(laurentRing p))*(C c-2*a+3*b)*Y.val := by
    change derivative (laurentRing p) (subst F.val E.val)=_
    rw [derivative_subst (HasSubst.of_constantCoeff_zero' f0),dE,subst_mul (HasSubst.of_constantCoeff_zero' f0),subst_C,dF]
    change (C (p:(laurentRing p))*Y.val)*logD (C c) a b 0=_
    simp [logD,qval_zero]; ring
  let U := const w*E
  let left := Y^2*(1-U^3)^2*(1-const w)^4
  let right := E*(1-U)^4*(1-(const w)^3)^2
  have hcc : 2*C c=(1:(PowerSeries (laurentRing p))) := by simpa only [map_mul,map_ofNat,map_one] using congrArg C hc
  have hleft : δ left.val=(C (p:(laurentRing p))*(1-4*a))*left.val := by
    change δ (Y.val^2*(1-u^3)^2*(1-C w)^4)=C (p:(laurentRing p))*(1-4*a)*(Y.val^2*(1-u^3)^2*(1-C w)^4)
    rw [prod,prod,derivative_pow,derivative_pow,derivative_pow,map_sub,map_sub,derivative_C,d1,du3,dY]
    norm_num only [Nat.reduceSub,Nat.cast_ofNat]
    have hb : b*(1-u^3)=u^3 := pole_spec (u^3) hu3 
    linear_combination C (p:(laurentRing p))*Y.val^2*(1-u^3)^2*(1-C w)^4*hcc +
      6*C (p:(laurentRing p))*Y.val^2*(1-u^3)*(1-C w)^4*hb
  have hright : δ right.val=(C (p:(laurentRing p))*(1-4*a))*right.val := by
    change δ (E.val*(1-u)^4*(1-(C w)^3)^2)=C (p:(laurentRing p))*(1-4*a)*(E.val*(1-u)^4*(1-(C w)^3)^2)
    rw [prod,prod,derivative_pow,derivative_pow,map_sub,map_sub,derivative_pow,derivative_C,d1,du,dE]
    norm_num only [Nat.reduceSub,Nat.cast_ofNat]
    have ha : a*(1-u)=u := pole_spec u hu
    linear_combination 4*C (p:(laurentRing p))*E.val*(1-u)^3*(1-(C w)^3)^2*ha
  have eq : left=right := Subtype.ext (ode_unique (by
    change constantCoeff (Y.val^2*(1-u^3)^2*(1-C w)^4)=constantCoeff (E.val*(1-u)^4*(1-(C w)^3)^2)
    simp [y0,u0,E,cc_expR]; ring) hleft hright)
  have he := congrArg (atPoint x) eq
  simpa only [left,right,U,Y,E,F,D,expAt,map_mul,map_pow,map_sub,map_one,const_at,comp_at] using he

end
end A372214.Taylor

-- B2TailDifferential

namespace A372214.Taylor
open A372214.Completion A372214.Cyclotomic PowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def term (hp : 5≤p) (d : ℕ) (hd : d≤3) (D : ℕ → (laurentRing p)) (x : (laurentRing p)) := atPoint x (tail hp d hd D)

lemma term_diff (hp : 5≤p) (d : ℕ) (hd : d+1≤3) (D : ℕ → (laurentRing p)) (x b : (laurentRing p))
    (hD : ∀ n, diff (D n)=(p:(laurentRing p))*b*D (n+1)) :
    diff (term hp (d+1) hd D x)=
      b*(term hp d (by omega) D x - scalar (divided hp d (by omega) 0)*D 0*x^d)+
        term hp d (by omega) D x*diff x := by
  let D' := fun n => D (n+1)
  let F := tail hp (d+1) hd D
  let G := const ((p:(laurentRing p))*b)*tail hp (d+1) hd D'
  let H := tail hp d (by omega) D
  have hc (n : ℕ) : coeff n G.val=diff (coeff n F.val) := by
    change coeff n (C _*tailSeries hp (d+1) hd D')=diff (coeff n (tailSeries hp (d+1) hd D))
    rw [coeff_C_mul]
    by_cases hn : d+1≤n
    · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hn
      rw [show n=j+(d+1) by omega,tail_coeff_add,tail_coeff_add]
      change _=euler (_*_)
      rw [euler_mul,show euler (scalar (divided hp (d+1) hd j))=0 from diff_scalar _,zero_mul,zero_add,
        show euler (D j)=_ from hD j]; dsimp [D']; ring
    · rw [tail_coeff_lt _ _ _ _ _ (by omega),tail_coeff_lt _ _ _ _ _ (by omega),mul_zero,map_zero]
  have hr : const (p:(laurentRing p))*tail hp (d+1) hd D'=
      H-const (scalar (divided hp d (by omega) 0)*D 0)*(var p)^d :=
    Subtype.ext (tail_raise hp d hd D)
  have he := congrArg (atPoint x) hr
  simp only [map_mul,map_sub,map_pow,const_at,var_at] at he
  have h := atPoint_chain x F G H hc (deriv_tail hp d hd D).symm
  simp only [G,map_mul,const_at] at h
  change diff (atPoint x F)=b*(atPoint x H-_)+atPoint x H*diff x
  linear_combination h+b*he

theorem tail_identities (hp : 5≤p) (D : ℕ → (laurentRing p)) (L b g : (laurentRing p)) (c : ℤ_[p]) (hc : 2*c=1)
    (hD : ∀ n, diff (D n)=(p:(laurentRing p))*b*D (n+1)) (h : term hp 1 (by decide) D (-L)=g) :
    let S₂ := term hp 2 (by decide) D (-L)
    let S₃ := term hp 3 (by decide) D (-L)
    diff S₂= -g*diff L+(g+L*D 0)*b ∧
    diff S₃= -S₂*diff L+(S₂-scalar c*L^2*D 0)*b := by
  dsimp only
  have h1 : divided hp 1 (by decide) 0=1 := by simpa using divided_spec hp 1 (by decide) 0
  have h2 : divided hp 2 (by decide) 0=c := by
    have hh := divided_spec hp 2 (by decide) 0
    norm_num [Nat.factorial] at hh
    exact mul_left_cancel₀ (by norm_num : (2:ℤ_[p])≠0) (hh.trans hc.symm)
  constructor
  · rw [term_diff hp 1 (by decide) D (-L) b hD,h,h1,map_neg,map_one]; ring
  · rw [term_diff hp 2 (by decide) D (-L) b hD,h2,map_neg]; ring

end
end A372214.Taylor

-- B2TaylorIdentity

namespace A372214.Primitive
open A372214.Cyclotomic A372214.Completion A372214.Taylor A372214.Framing PowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def Wz (hp : 5≤p) := Z hp^p

lemma den_w (hp : 5≤p) : IsUnit (1-Wz hp) := by
  simpa only [Wz,pow_one] using unit_denZ hp 1 (by decide) (by omega) 1

lemma den_w3 (hp : 5≤p) : IsUnit (1-Wz hp^3) := by
  simpa only [Wz,pow_one,←pow_mul,Nat.mul_comm 3 p] using unit_denZ hp 3 (by decide) (by omega) 1

def branchD (hp : 5≤p) (c : (ℤ_[p])) := logD (scalar c) (pole (Wz hp) (den_w hp)) (pole (Wz hp^3) (den_w3 hp))

def squareValue (hp : 5≤p) : (laurentRing p) := Wz hp*(1-Wz hp)^4*(↑(den_w3 hp).unit⁻¹:(laurentRing p))^2

lemma square_spec (hp : 5≤p) : squareValue hp*(1-Wz hp^3)^2=Wz hp*(1-Wz hp)^4 := by
  change (_* (↑(den_w3 hp).unit⁻¹:(laurentRing p))^2)*((den_w3 hp).unit:(laurentRing p))^2=_
  rw [mul_assoc,←mul_pow,(den_w3 hp).unit.inv_mul,one_pow,mul_one]

lemma square_unit (hp : 5≤p) : IsUnit (squareValue hp) :=
  (((unit_Z hp).pow p).mul ((den_w hp).pow 4)).mul ((den_w3 hp).unit⁻¹.isUnit.pow 2)

lemma g_squared (hp : 5≤p) : expAt hp (polyG hp)^2*squareValue hp=(s p^p)^2 := by
  let z := Z hp
  let w := Wz hp
  let G := expAt hp (polyG hp)
  let d := (1-z^3)^p
  let a := (1-z)^p
  have hd : IsUnit d := by
    apply IsUnit.pow
    simpa only [pow_zero,pow_one,z] using unit_denZ hp 3 (by decide) (by omega) 0
  have hg : a^2*(1-w^3)=G*(1-w)^2*d := by
    simpa only [a,d,z,w,Wz,Z,G,←pow_mul,Nat.mul_comm p 2,Nat.mul_comm p 3] using g_specialization (p:=p) hp
  have hs : (s p^p)^2*d^2=w*a^4 := by
    have eq := congrArg (fun F : (laurentRing p) => F^p) (branch_square hp)
    simpa only [d,a,w,Wz,z,mul_pow,←pow_mul,Nat.mul_comm p 2,Nat.mul_comm p 4] using eq
  apply (hd.pow 2).mul_right_cancel
  rw [hs]
  apply ((den_w3 hp).pow 2).mul_right_cancel
  change G^2*squareValue hp*d^2*(1-w^3)^2=w*a^4*(1-w^3)^2
  calc
    _ = (squareValue hp*(1-w^3)^2)*G^2*d^2 := by ring
    _ = w*(G*(1-w)^2*d)^2 := by rw [square_spec]; ring
    _ = _ := by rw [←hg]; ring

lemma close_path (hp : 5≤p) (c : (ℤ_[p])) (hc : 2*c=1) (x : (laurentRing p))
    (hx : Wz hp*expAt hp x=Vz hp) :
    term hp 1 (by decide) (branchD hp c) x=polyG hp := by
  let w := Wz hp
  let v := Vz hp
  let T := term hp 1 (by decide) (branchD hp c) x
  let K := expAt hp T
  let G := expAt hp (polyG hp)
  have hc' : 2*scalar c=1 := by simpa only [map_mul,map_ofNat,map_one] using congrArg (scalar (p:=p)) hc
  have ht := path_identity hp (scalar c) w hc' (den_w hp) (den_w3 hp) x
  change K^2*(1-(w*expAt hp x)^3)^2*(1-w)^4=expAt hp x*(1-w*expAt hp x)^4*(1-w^3)^2 at ht
  rw [hx] at ht
  have ht' : K^2*squareValue hp=(s p^p)^2 := by
    apply ((unit_denV hp 3 (by decide) (by omega)).pow 2).mul_right_cancel
    rw [expanded_square]
    apply ((den_w3 hp).pow 2).mul_right_cancel
    change K^2*squareValue hp*(1-v^3)^2*(1-w^3)^2=v*(1-v)^4*(1-w^3)^2
    calc
      _ = (squareValue hp*(1-w^3)^2)*K^2*(1-v^3)^2 := by ring
      _ = w*(K^2*(1-v^3)^2*(1-w)^4) := by rw [square_spec]; ring
      _ = _ := by rw [ht,←mul_assoc,←mul_assoc,hx]
  have heq : K^2=G^2 := (square_unit hp).mul_right_cancel (ht'.trans (g_squared hp).symm)
  apply expAt_injective hp
  change K=G
  obtain ⟨F,hF⟩ := expAt_quadratic (p:=p) hp
  have two : IsUnit (2:(ℤ_[p])) := by exact_mod_cast padic_unit_of_lt (p:=p) (k:=2) (by decide) (by omega)
  have hunit : IsUnit (K+G) := by
    apply complete_unit
    intro e
    let r := project (p:=p) e
    have nil : IsNilpotent (p:LaurentAt p e) := by
      refine ⟨e+1,?_⟩
      have hz : (p:Res p e)^(e+1)=0 := by rw [←Nat.cast_pow]; exact ZMod.natCast_self _
      simpa only [map_pow,map_natCast,map_zero] using congrArg (HahnSeries.C (Γ:=ℤ)) hz
    let y := r (T+polyG hp+(p:(laurentRing p))*(atPoint T F+atPoint (polyG hp) F))
    have hy : IsNilpotent ((p:LaurentAt p e)*y) := by
      obtain ⟨k,hk⟩ := nil; exact ⟨k,by rw [mul_pow,hk,zero_mul]⟩
    have hu : IsUnit (2:LaurentAt p e) := by
      simpa only [map_ofNat] using two.map (r.comp scalar)
    have hh := hy.isUnit_add_left_of_commute hu (Commute.all ..)
    change IsUnit (r (K+G))
    convert hh using 1
    dsimp only [K,G,y]
    rw [hF,hF]; simp only [map_add,map_mul,map_pow,map_one,map_natCast]; ring
  apply hunit.mul_right_cancel
  linear_combination heq

end
end A372214.Primitive

-- B2BranchDifferential

namespace A372214.Primitive
open A372214.Cyclotomic A372214.Completion A372214.Taylor A372214.Framing PowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def rate (x a : (laurentRing p)) := diff x=a*x

omit [Fact p.Prime] in
lemma rate_mul {x y a b : (laurentRing p)} (hx : rate x a) (hy : rate y b) : rate (x*y) (a+b) := by
  change euler (x*y)=_
  rw [euler_mul,show euler x=a*x from hx,show euler y=b*y from hy]; ring

omit [Fact p.Prime] in
lemma rate_pow {x a : (laurentRing p)} (hx : rate x a) (n : ℕ) : rate (x^n) ((n:(laurentRing p))*a) := by
  induction n with
  | zero => simp only [pow_zero,Nat.cast_zero,zero_mul]; simpa only [rate,zero_mul] using diff_one (p:=p)
  | succ n ih =>
    rw [pow_succ]; simpa only [Nat.cast_succ,add_mul,one_mul] using rate_mul ih hx

omit [Fact p.Prime] in
lemma rate_den {x a : (laurentRing p)} (hx : rate x a) (h : IsUnit (1-x)) : rate (1-x) (-a*pole x h) := by
  change diff (1-x)=_
  rw [map_sub,diff_one,show diff x=_ from hx,mul_assoc,pole_spec]; ring

lemma rate_exp (hp : 5≤p) (x : (laurentRing p)) : rate (expAt hp x) ((p:(laurentRing p))*diff x) := by
  let E := expR (p:=p) hp
  have hc (n : ℕ) : coeff n (0:restricted p).val=diff (coeff n E.val) := by
    rw [show E.val=_ from expR_series hp,coeff_map,diff_scalar]; exact map_zero _
  have hd : (const (p:(laurentRing p))*E).val=derivative (laurentRing p) E.val := (deriv_expR hp).symm
  have he := atPoint_chain x E 0 (const (p:(laurentRing p))*E) hc hd
  simp only [map_zero,zero_add,map_mul,const_at] at he
  change diff (atPoint x E)=_
  rw [he]; change _=↑p*diff x*atPoint x E; ring

lemma branch_rates (hp : 5≤p) (b : (PowerSeries (ℤ_[p]))) (hb : theta (branchZ hp)=b*branchZ hp) (c : (ℤ_[p])) (hc : 2*c=1) :
    (∀ n, diff (branchD hp c n)=(p:(laurentRing p))*regular b*branchD hp c (n+1)) ∧
    diff (polyG hp)=1-branchD hp c 0*regular b := by
  let w := Wz hp
  let m := (p:(laurentRing p))*regular b
  have hz : rate (Z hp) (regular b) := by
    change euler (regular (branchZ hp))=_
    rw [euler_regular,hb,map_mul]; rfl
  have hw : rate w m := rate_pow hz p
  have hw3 : rate (w^3) (3*m) := rate_pow hw 3
  let a := pole w (den_w hp)
  let t := pole (w^3) (den_w3 hp)
  have ha : diff a=m*(a+a^2) := moebius_diff diff diff_one euler_mul a w m (pole_spec ..) (den_w hp) hw
  have ht : diff t=3*m*(t+t^2) := moebius_diff diff diff_one euler_mul t (w^3) _ (pole_spec ..) (den_w3 hp) hw3
  constructor
  · exact diff_logD diff diff_one euler_mul _ _ a t (diff_scalar c) ha ht
  · let H := expAt hp (polyG hp)^2*squareValue hp
    let d := branchD hp c 0
    have hd : d=scalar c-2*a+3*t := by simp [d,branchD,logD,qval_zero,a,t,w]
    have h2 := congrArg (scalar (p:=p)) hc
    rw [map_mul,map_ofNat,map_one] at h2
    have hn := rate_pow (rate_den hw (den_w hp)) 4
    have hd3 := rate_pow (rate_den hw3 (den_w3 hp)) 2
    have he := rate_pow (rate_exp hp (polyG hp)) 2
    have hs : rate (s p) 1 := by change euler (regular X)=_; rw [euler_regular,theta_X,one_mul]; rfl
    have hsP := rate_pow (rate_pow hs p) 2
    have eq : expAt hp (polyG hp)^2*(w*(1-w)^4)=(s p^p)^2*(1-w^3)^2 := by
      rw [←square_spec,←mul_assoc,g_squared]
    have hL := rate_mul he (rate_mul hw hn)
    have hR := rate_mul hsP hd3
    let K := (s p^p)^2*(1-w^3)^2
    have hK : IsUnit K := (((unit_s (p:=p)).pow p).pow 2).mul ((den_w3 hp).pow 2)
    change diff _=_*_ at hL hR
    rw [eq] at hL
    have hcmp := hK.mul_right_cancel (hL.symm.trans hR)
    apply cancel_nat (2*p) (Nat.mul_ne_zero (by decide) (Fact.out : p.Prime).ne_zero)
    rw [show branchD hp c 0=_ from hd]
    dsimp only [m,t,a] at hcmp ⊢
    push_cast at hcmp ⊢
    linear_combination hcmp+(p:(laurentRing p))*regular b*h2

lemma endpoint (hp : 5≤p) (b L : (PowerSeries (ℤ_[p]))) (hb : theta (branchZ hp)=b*branchZ hp)
    (hL : theta L=b-expand p (Fact.out : p.Prime).ne_zero b) (hl : constantCoeff L=0) :
    Wz hp*expAt hp (-(regular L))=Vz hp := by
  let z := branchZ hp
  have cc : constantCoeff z=1 := Symmetric.cc_z _ _
  let U := (isUnit_iff_constantCoeff.mpr (cc ▸ isUnit_one) : IsUnit z).unit
  have hz : HasLD U b := hb
  have hi : constantCoeff (↑U⁻¹:(PowerSeries (ℤ_[p])))=1 := by
    have h := congrArg constantCoeff U.inv_mul
    simpa only [map_mul,map_one,show constantCoeff (U:(PowerSeries (ℤ_[p])))=1 from cc,mul_one] using h
  have hneg : theta (-L)= -b-expand p (Fact.out : p.Prime).ne_zero (-b) := by
    rw [show -L=0-L by simp,theta_sub,show theta (0:(PowerSeries (ℤ_[p])))=0 by simpa only [map_zero] using theta_C (0:(ℤ_[p])),hL,map_neg]; ring
  have eq := exponential_ratio hp U⁻¹ hi (-b) (-L) hz.inv hneg (by simp [hl])
  let v := exU p (Fact.out : p.Prime).ne_zero U
  have hE : (U:(PowerSeries (ℤ_[p])))^p*subst (-L) (smallExp hp (p:(ℤ_[p])) (dvd_refl _))=(v:(PowerSeries (ℤ_[p]))) := by
    have he := congrArg (fun F : (PowerSeries (ℤ_[p])) => (U:(PowerSeries (ℤ_[p])))^p*(v:(PowerSeries (ℤ_[p])))*F) eq
    change (U:(PowerSeries (ℤ_[p])))^p*(v:(PowerSeries (ℤ_[p])))*(↑U⁻¹:(PowerSeries (ℤ_[p])))^p=(U:(PowerSeries (ℤ_[p])))^p*(v:(PowerSeries (ℤ_[p])))*((↑v⁻¹:(PowerSeries (ℤ_[p])))*_) at he
    rw [show (U:(PowerSeries (ℤ_[p])))^p*(v:(PowerSeries (ℤ_[p])))*(↑U⁻¹:(PowerSeries (ℤ_[p])))^p=(v:(PowerSeries (ℤ_[p]))) by rw [mul_right_comm,←mul_pow,U.mul_inv,one_pow,one_mul],
      mul_assoc ((U:(PowerSeries (ℤ_[p])))^p),←mul_assoc (v:(PowerSeries (ℤ_[p]))),v.mul_inv,one_mul] at he
    exact he.symm
  rw [←map_neg,exp_regular hp _ (by simp [hl])]
  change (branchZ hp)^p*subst (-L) (smallExp hp (p:(ℤ_[p])) (dvd_refl _))=expand p _ (branchZ hp) at hE
  simpa only [Wz,Z,Vz,map_mul,map_pow] using congrArg (regular (p:=p)) hE

end
end A372214.Primitive

-- B2BranchParity

namespace A372214.Primitive
open A372214.Cyclotomic A372214.Completion A372214.Taylor A372214.Framing PowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

lemma reflected_Z (hp : 5≤p) : reflect (Z hp)*Z hp=1 := by
  change reflect (regular _)*regular _=_
  rw [reflect_regular,←map_mul,z_symmetry,map_one]

lemma reflected_fraction (hp : 5≤p) (a : ℕ) (ha : 0<a) (hap : a<p) (j : ℕ) :
    reflect (branchFraction hp a ha hap j)=(-1:(laurentRing p))^(j+1)*branchFraction hp a ha hap j := by
  apply extL; intro e
  let c := HahnSeries.C (Γ:=ℤ) (R:=Res p e)
  let r := reflL (R:=Res p e)
  let t := (project e (Z hp))^a
  let u := (((unit_Z hp).map (project e)).pow a).unit
  have hprod := congrArg (fun x : (laurentRing p) => project e (x^a)) (reflected_Z hp)
  simp only [mul_pow,map_pow,map_mul,one_pow,map_one] at hprod
  have hr : r t=↑u⁻¹ := by
    apply u.isUnit.mul_right_cancel
    rw [u.inv_mul]
    change r ((project e (Z hp))^a)*(project e (Z hp))^a=1
    rw [map_pow]
    exact hprod
  have hden : IsUnit (1-(u:LaurentAt p e)^(p^(e+1))) := branch_den_unit hp a ha hap e (e+1)
  have hdenI : IsUnit (1-(↑u⁻¹:LaurentAt p e)^(p^(e+1))) := by
    rw [←hr,←map_pow,←map_one r,←map_sub r]; exact hden.map r
  have he := evaluate_reverse (p:=p) e j c u hden hdenI
  have hh : r.comp c=c := by
    ext y : 1
    ext k
    change (k.negOnePow:Res p e)*(c y).coeff k=(c y).coeff k
    change _=(HahnSeries.single (0:ℤ) y).coeff k
    change (k.negOnePow:Res p e)*(HahnSeries.single (0:ℤ) y).coeff k=_
    rw [HahnSeries.coeff_single]; split_ifs with h
    · subst k; simp
    · simp
  have hm := congrArg r (eval_mul_den p e j c t hden)
  rw [map_mul,map_sub,map_one,map_pow,hr,Polynomial.hom_eval₂,hh,hr] at hm
  have hi := eval_mul_den p e j c (↑u⁻¹:LaurentAt p e) hdenI
  have hu := hdenI.mul_right_cancel (hm.trans hi.symm)
  rw [he] at hu
  rw [map_mul,map_pow,map_neg,map_one]
  exact hu

lemma even_g (hp : 5≤p) : reflect (polyG hp)=polyG hp := by
  rw [polyG,map_add,map_mul,map_intCast,reflected_fraction,reflected_fraction]; norm_num

lemma odd_H (hp : 5≤p) : reflect (polyH hp)= -polyH hp := by
  rw [polyH,map_add,map_mul,map_mul,map_intCast,reflect_scalar,reflected_fraction,reflected_fraction]
  norm_num; ring

omit [Fact p.Prime] in
lemma reflect_diff (F : (laurentRing p)) : reflect (diff F)=diff (reflect F) := by
  apply extL; intro e; ext k
  change (k.negOnePow:Res p e)*((k:Res p e)*(project e F).coeff k)=
    (k:Res p e)*((k.negOnePow:Res p e)*(project e F).coeff k)
  ring

omit [Fact p.Prime] in
lemma reflection_pole (w : (laurentRing p)) (h : IsUnit (1-w)) (hr : reflect w*w=1) :
    reflect (pole w h)= -1-pole w h := by
  apply h.mul_right_cancel
  have he := congrArg reflect (pole_spec w h)
  rw [map_mul,map_sub,map_one] at he
  linear_combination -w*he-(1+reflect (pole w h))*hr+pole_spec w h

lemma branch_b_unit (hp : 5≤p) (b : (PowerSeries (ℤ_[p]))) (hb : theta (branchZ hp)=b*branchZ hp) : IsUnit (regular b) := by
  have cc : constantCoeff (branchZ hp)=1 := Symmetric.cc_z _ _
  have lin : coeff 1 (branchZ hp)=3 := Symmetric.linear_z _ _
  have b0 := congrArg (coeff 0) hb
  simp only [coeff_theta,Nat.cast_zero,coeff_zero_eq_constantCoeff_apply,map_mul,cc,mul_one] at b0
  have b1 := congrArg (coeff 1) hb
  simp only [coeff_theta,Nat.cast_one,one_mul,coeff_one_mul,cc,b0.symm,mul_zero,add_zero,mul_one,lin] at b1
  apply complete_unit; intro e
  change IsUnit (HahnSeries.ofPowerSeries ℤ _ (PowerSeries.map _ b))
  apply local_unit
  · rw [←coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,←b0,map_zero]
  · rw [coeff_map,b1.symm]
    exact (show IsUnit (3:(ℤ_[p])) by exact_mod_cast padic_unit_of_lt (p:=p) (k:=3) (by decide) (by omega)).map _


lemma odd_tail (hp : 5≤p) (b L : (PowerSeries (ℤ_[p]))) (hb : theta (branchZ hp)=b*branchZ hp)
    (hL : theta L=b-expand p (Fact.out : p.Prime).ne_zero b) (h0 : constantCoeff L=0)
    (c : (ℤ_[p])) (hc : 2*c=1) :
    let D := branchD hp c
    let S := term hp 2 (by decide) D (-regular L)
    reflect S= -S := by
  intro D S
  let w := Wz hp
  have hr : reflect w*w=1 := by
    change reflect (Z hp^p)*Z hp^p=1
    rw [map_pow,←mul_pow,reflected_Z,one_pow]
  have hr3 : reflect (w^3)*w^3=1 := by rw [map_pow,←mul_pow,hr,one_pow]
  have hc' := congrArg (scalar (p:=p)) hc
  rw [map_mul,map_ofNat,map_one] at hc'
  have hb' : reflect (regular b)= -(regular b) := by
    rw [reflect_regular,eq_neg_of_add_eq_zero_left (input_antipodal hp b hb),map_neg]
  have hsign : ∀ j, reflect (D j)=(-1:(laurentRing p))^(j+1)*D j := by
    intro j
    induction j with
    | zero =>
      change reflect (logD (scalar c) (pole w _) (pole (w^3) _) 0)=(-1:(laurentRing p))^1*logD _ _ _ 0
      simp only [logD,if_true,qval_zero,pow_one,map_add,map_sub,map_mul,map_ofNat,reflect_scalar,
        reflection_pole w (den_w hp) hr,reflection_pole (w^3) (den_w3 hp) hr3]
      norm_num only [if_true,Nat.reduceAdd,pow_one]
      simp only [map_ofNat]
      linear_combination hc'
    | succ j ih =>
      let m := (p:(laurentRing p))*regular b
      have hstep (i : ℕ) : diff (D i)=m*D (i+1) := (branch_rates hp b hb c hc).1 i
      have he := congrArg reflect (hstep j)
      rw [reflect_diff,ih,map_mul reflect,show reflect m= -m by dsimp [m]; rw [map_mul,map_natCast,hb',mul_neg]] at he
      have hh : diff ((-1:(laurentRing p))^(j+1)*D j)=(-1:(laurentRing p))^(j+1)*diff (D j) := by
        simpa only [Int.cast_pow,Int.cast_neg,Int.cast_one] using diff_int_mul ((-1:ℤ)^(j+1)) (D j)
      rw [hh,hstep] at he
      apply cancel_nat p (Fact.out : p.Prime).ne_zero
      apply (branch_b_unit hp b hb).mul_left_cancel
      dsimp only [m] at he
      rw [pow_succ _ (j+1)]
      linear_combination he
  apply reflect_at_odd
  · rw [map_neg,reflect_regular,defect_odd hp b L hb hL h0,map_neg]
  · intro n
    change reflect (coeff n (tailSeries hp 2 (by decide) D))=_*coeff n (tailSeries hp 2 (by decide) D)
    rcases n with _ | n
    · simp [tail_coeff_lt hp 2 (by decide) D 0 (by decide)]
    rcases n with _ | j
    · simp [tail_coeff_lt hp 2 (by decide) D 1 (by decide)]
    rw [show j+1+1=j+2 by omega,tail_coeff_add hp 2 (by decide) D j,map_mul,reflect_scalar,hsign]
    rw [pow_add (-1:(laurentRing p)) j 2,pow_succ (-1:(laurentRing p)) j]
    ring

theorem formula_zero (hp : 5≤p) (b L : (PowerSeries (ℤ_[p]))) (hb : theta (branchZ hp)=b*branchZ hp)
    (hL : theta L=b-expand p (Fact.out : p.Prime).ne_zero b) (h0 : constantCoeff L=0)
    (c : (ℤ_[p])) (hc : 2*c=1) :
    constantCoeff (regularPart (formulaA hp (regular L)
      (term hp 2 (by decide) (branchD hp c) (-regular L))).property)=0 := by
  apply odd_constant_zero
  rw [formulaA,map_add,map_sub,map_mul,reflect_regular,defect_odd hp b L hb hL h0,map_neg,
    even_g,odd_H,odd_tail hp b L hb hL h0 c hc]
  ring

end
end A372214.Primitive

-- B2Defect

namespace A372214.Cartier
open PowerSeries A372214.Primitive A372214.Framing A372214.Cyclotomic
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def obstruction (c : (ℤ_[p])) (b A : (PowerSeries (ℤ_[p]))) : (PowerSeries (ℤ_[p])) :=
  (1-b)*cut p A + C c*cut p ((theta A)^2)

theorem cubic_defect (hp : 5≤p) (c : (ℤ_[p])) (hc2 : 2*c=1) (U : (PowerSeries (ℤ_[p]))ˣ)
    (b A : (PowerSeries (ℤ_[p]))) (hu : HasLD U b) (ha : theta (theta A)=b-expand p (Fact.out : p.Prime).ne_zero b)
    (hc : constantCoeff (U:(PowerSeries (ℤ_[p])))=1) (M : ℕ) :
    ∃ t : (ℤ_[p]), coeff (p*M) ((U:(PowerSeries (ℤ_[p])))^(p*M))-coeff M ((U:(PowerSeries (ℤ_[p])))^M) =
      ((p*M:ℕ):(ℤ_[p]))^2*coeff M ((U:(PowerSeries (ℤ_[p])))^M*obstruction c b A) + ((p*M:ℕ):(ℤ_[p]))^3*t := by
  let n := p*M
  let N : (ℤ_[p]) := n
  have hN : (p:(ℤ_[p]))∣N := by dsimp [N,n]; simp
  let L := theta A
  have hl0 : constantCoeff L=0 := by rw [←coeff_zero_eq_constantCoeff_apply]; simp [L]
  let ht : HasSubst L := HasSubst.of_constantCoeff_zero hl0
  let S := subst L (smallExp hp N hN)
  have hs0 : constantCoeff S=1 := by rw [cc_subst_eq hl0]; simp [smallExp,expCoeff,←coeff_zero_eq_constantCoeff_apply]
  let sU := (isUnit_iff_constantCoeff.mpr (hs0 ▸ isUnit_one) : IsUnit S).unit
  have hs : HasLD sU (C N*theta L) := exp_subst_ld hp N hN L hl0
  let P := (exU p (Fact.out : p.Prime).ne_zero U)^M
  have hP : HasLD P (C N*expand p (Fact.out : p.Prime).ne_zero b) := by
    have := (hu.expand p (Fact.out : p.Prime).ne_zero).pow M
    convert this using 1
    simp [N,n]; ring
  have big : U^n=P*sU := by
    apply ld_unique (hu.pow n) ((hP.mul hs).congr ?_)
    · simp only [Units.val_pow_eq_pow_val,Units.val_mul,map_mul,map_pow,hc,one_pow]
      change _ = constantCoeff ((expand p (Fact.out : p.Prime).ne_zero (U:(PowerSeries (ℤ_[p]))))^M) * constantCoeff S
      rw [map_pow]
      rw [hs0,←coeff_zero_eq_constantCoeff_apply,coeff_expand,if_pos (dvd_zero _),Nat.zero_div,
        coeff_zero_eq_constantCoeff_apply,hc,one_pow,one_mul]
    · change C N*_+C N*theta (theta A)=_
      rw [ha]
      simp [N]; ring
  have eq : (U:(PowerSeries (ℤ_[p])))^n = (P:(PowerSeries (ℤ_[p])))*S := congrArg Units.val big
  have extP : (P:(PowerSeries (ℤ_[p])))=expand p (Fact.out : p.Prime).ne_zero ((U:(PowerSeries (ℤ_[p])))^M) := by
    simp [P]
  have hpcoeff : coeff n (P:(PowerSeries (ℤ_[p])))=coeff M ((U:(PowerSeries (ℤ_[p])))^M) := by
    rw [extP,coeff_expand,if_pos (dvd_mul_right _ _),Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos]

  obtain ⟨Tail,hh⟩ := cubic_expansion hp N hN c hc2
  have he : S=1+C N*L+C (N^2*c)*L^2+C (N^3)*subst L Tail := by
    dsimp only [S]
    rw [hh,←coe_substAlgHom ht]
    simp only [map_add,map_mul,map_pow,map_one,substAlgHom_X,coe_substAlgHom,subst_const ht]
  let V := (U:(PowerSeries (ℤ_[p])))^M
  have cutprod (D : (PowerSeries (ℤ_[p]))) : coeff n ((P:(PowerSeries (ℤ_[p])))*D)=coeff M (V*cut p D) := by
    rw [extP,←cut_mul p (Fact.out : p.Prime).ne_zero,coeff_cut]
  have parts := congrArg (coeff n) (theta_mul (P:(PowerSeries (ℤ_[p]))) A)
  have hpder : theta (P:(PowerSeries (ℤ_[p])))=C N*expand p (Fact.out : p.Prime).ne_zero b*(P:(PowerSeries (ℤ_[p]))) := hP
  rw [hpder,coeff_theta,map_add,
    show C N*expand p (Fact.out : p.Prime).ne_zero b*(P:(PowerSeries (ℤ_[p])))*A=
      C N*((P:(PowerSeries (ℤ_[p])))*expand p (Fact.out : p.Prime).ne_zero b*A) by ring, coeff_C_mul,
    mul_assoc (P:(PowerSeries (ℤ_[p]))),cutprod,cutprod,cut_mul,cutprod] at parts
  change N*_=N*_+coeff M (V*cut p L) at parts
  refine ⟨coeff n ((P:(PowerSeries (ℤ_[p])))*subst L Tail),?_⟩
  change coeff n ((U:(PowerSeries (ℤ_[p])))^n)-coeff M V=N^2*coeff M (V*obstruction c b A)+N^3*_
  rw [eq,he,←hpcoeff]
  rw [show (P:(PowerSeries (ℤ_[p])))*(1+C N*L+C (N^2*c)*L^2+C (N^3)*subst L Tail) =
    (P:(PowerSeries (ℤ_[p])))+C N*((P:(PowerSeries (ℤ_[p])))*L)+C (N^2*c)*((P:(PowerSeries (ℤ_[p])))*L^2)+C (N^3)*((P:(PowerSeries (ℤ_[p])))*subst L Tail) by ring]
  simp only [map_add,coeff_C_mul]
  rw [cutprod,cutprod]
  have hj : V*obstruction c b A=V*cut p A-V*(b*cut p A)+C c*(V*cut p (L^2)) := by
    unfold obstruction
    dsimp only [L]
    ring
  rw [hj,map_add,map_sub,coeff_C_mul]
  linear_combination -N*parts

end
end A372214.Cartier

-- B2Criterion

namespace A372214.Cartier
open PowerSeries A372214.Cyclotomic A372214.Framing
noncomputable section

variable {R : Type*} [CommRing R]

def Integrable (p : ℕ) (J : (PowerSeries R)) : Prop := ∃ B : (PowerSeries R), J=C (p:R)*theta B

lemma integrable_iff_coeff (p : ℕ) (J : (PowerSeries R)) :
    Integrable p J ↔ ∀ M : ℕ, ((p*M:ℕ):R) ∣ coeff M J := by
  constructor
  · rintro ⟨B,rfl⟩ M
    exact ⟨coeff M B,by simp only [coeff_C_mul,coeff_theta,Nat.cast_mul]; ring⟩
  · intro h
    refine ⟨mk fun M => (h M).choose,?_⟩
    ext k
    rw [coeff_C_mul,coeff_theta,coeff_mk,←mul_assoc,←Nat.cast_mul]
    exact (h k).choose_spec

lemma theta_into {U : (PowerSeries R)ˣ} {b : (PowerSeries R)} (hU : HasLD U b) (F : (PowerSeries R)) :
    theta (into U F) = into U (theta F)*(1-b) := by
  have hh := congrArg theta (param_mul U)
  rw [theta_mul,hU,theta_X,←param_mul U] at hh
  have hp : theta (param U)=param U*(1-b) := by
    apply U.isUnit.mul_right_cancel
    linear_combination hh
  let ht := HasSubst.of_constantCoeff_zero' (param_zero U)
  rw [theta_deriv F,map_mul,into_X,theta_deriv,into,Framing.sub_apply,derivative_subst ht]
  simp only [Framing.sub_apply]
  rw [theta_deriv] at hp
  linear_combination subst (param U) (derivative R F)*hp

lemma integrable_into (p : ℕ) {U : (PowerSeries R)ˣ} {b : (PowerSeries R)} (hU : HasLD U b)
    (hjac : IsUnit (1-b)) (J : (PowerSeries R)) :
    Integrable p (into U J*(1-b)) ↔ Integrable p J := by
  have hc : into U (C (p:R))= C (p:R) := by rw [into,Framing.sub_apply]; exact subst_C _
  constructor
  · rintro ⟨B,hB⟩
    refine ⟨out U B,into_inj U (hjac.mul_right_cancel ?_)⟩
    rw [map_mul,hc,mul_assoc,←theta_into hU,into_out,hB]
  · rintro ⟨B,rfl⟩
    exact ⟨into U B,by rw [map_mul,hc,mul_assoc,theta_into hU]⟩

lemma weighted_criterion [IsDomain R] [CharZero R] (p : ℕ) (U : (PowerSeries R)ˣ) (J : (PowerSeries R)) :
    Integrable p J ↔ ∀ M : ℕ, ((p*M:ℕ):R)∣coeff M ((U:(PowerSeries R))^M*J) := by
  let b := ld U
  have hcc : constantCoeff b=0 := by
    dsimp only [b,ld]; rw [map_mul,←coeff_zero_eq_constantCoeff_apply,coeff_theta]; simp
  let D := (isUnit_iff_constantCoeff.mpr (show IsUnit (constantCoeff (1-b)) by simp [hcc])).unit
  let W := out U (J*↑D⁻¹)
  have hw : into U W*(1-b)=J := by
    change into U (out U _)*(D:(PowerSeries R))=J
    rw [into_out,mul_assoc,D.inv_mul,mul_one]
  have he (M : ℕ) : coeff M W=coeff M ((U:(PowerSeries R))^M*J) := by
    rw [←substitute_coeff U b (param U) W M (has_ld U) (param_zero U) hcc (param_mul U)]
    rw [←Framing.sub_apply _ (param_zero U)]
    change coeff M (into U W*((U:(PowerSeries R))^M*(1-b)))=_
    rw [←hw]; ring_nf
  rw [←hw,integrable_into p (has_ld U) D.isUnit,integrable_iff_coeff]
  simp only [he,hw]

variable {p : ℕ} [Fact p.Prime]

theorem criterion (hp : 5≤p) (c : (ℤ_[p])) (hc2 : 2*c=1) (U : (PowerSeries (ℤ_[p]))ˣ)
    (b A : PowerSeries (ℤ_[p])) (hu : HasLD U b) (ha : theta (theta A)=b-expand p (Fact.out : p.Prime).ne_zero b)
    (hc : constantCoeff (U:PowerSeries (ℤ_[p]))=1) (hA : constantCoeff A=0) :
    Integrable p (obstruction c b A) ↔ ∀ M : ℕ, 0<M →
      ((p*M:ℕ):(ℤ_[p]))^3 ∣ coeff (p*M) ((U:PowerSeries (ℤ_[p]))^(p*M))-coeff M ((U:PowerSeries (ℤ_[p]))^M) := by
  rw [weighted_criterion p U]
  have eq := cubic_defect hp c hc2 U b A hu ha hc
  constructor
  · intro h M _
    obtain ⟨w,hw⟩ := h M
    obtain ⟨t,ht⟩ := eq M
    exact ⟨w+t,by rw [ht,hw]; ring⟩
  · intro h M
    cases M with
    | zero =>
      simp only [Nat.mul_zero,Nat.cast_zero,pow_zero,one_mul,coeff_zero_eq_constantCoeff_apply,zero_dvd_iff]
      have hc0 (F : PowerSeries (ℤ_[p])) : constantCoeff (cut p F)=constantCoeff F := by
        simp only [←coeff_zero_eq_constantCoeff_apply,coeff_cut,Nat.mul_zero]
      simp [obstruction,hc0,hA,show constantCoeff (theta A)=0 by rw [←coeff_zero_eq_constantCoeff_apply,coeff_theta]; simp]
    | succ M =>
      obtain ⟨w,hw⟩ := h (M+1) (by omega)
      obtain ⟨t,ht⟩ := eq (M+1)
      refine ⟨w-t,?_⟩
      apply mul_left_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Fact.out : p.Prime).ne_zero (Nat.succ_ne_zero M))) :
        ((p*(M+1):ℕ):(ℤ_[p]))^2≠0)
      linear_combination hw-ht

end
end A372214.Cartier

-- B2Transport

namespace A372214.Cartier
open PowerSeries A372214.Framing A372214.Cyclotomic
noncomputable section
variable {p : ℕ} [Fact p.Prime]

lemma scaled_obstruction (a c : (ℤ_[p])) (b A : (PowerSeries (ℤ_[p]))) :
    obstruction c (C a*b) (C a*A)=
      C a*cut p A+C (a^2)*(C c*cut p ((theta A)^2)-b*cut p A) := by
  unfold obstruction
  rw [theta_mul,theta_C,zero_mul,zero_add,mul_pow,←map_pow,cut_C_mul,cut_C_mul]
  rw [map_pow]
  ring

lemma integrable_sub {F G : (PowerSeries (ℤ_[p]))} (hF : Integrable p F) (hG : Integrable p G) :
    Integrable p (F-G) := by
  obtain ⟨A,rfl⟩ := hF
  obtain ⟨B,rfl⟩ := hG
  exact ⟨A-B,by rw [theta_sub,mul_sub]⟩

lemma integrable_scale {F : (PowerSeries (ℤ_[p]))} (a : (ℤ_[p])) (hF : Integrable p F) : Integrable p (C a*F) := by
  obtain ⟨A,rfl⟩ := hF
  exact ⟨C a*A,by rw [theta_mul,theta_C,zero_mul,zero_add]; ring⟩

lemma transfer_coeff (W : (PowerSeries (ℤ_[p]))ˣ) (b : (PowerSeries (ℤ_[p]))) (hb : HasLD W b) (hb0 : constantCoeff b=0)
    (a : ℤ) (F : (PowerSeries (ℤ_[p]))) (M : ℕ) :
    coeff M ((((framed W)^a:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))^M*F) =
      coeff M ((((W^(a+1):(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))^M)*(into W F*(1-b))) := by
  rw [←substitute_coeff W b _ _ M hb (param_zero W) hb0 (param_mul W),←Framing.sub_apply _ (param_zero W)]
  change coeff M (into W _*_) = _
  have hw : into W (((framed W)^a:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))=((W^a:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p]))) := by
    unfold framed
    rw [←map_zpow]
    change into W ((out W) ((W^a:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p]))))=_
    exact into_out W _
  rw [map_mul (into W),map_pow (into W),hw,zpow_add,zpow_one,Units.val_mul,mul_pow]
  ring_nf

lemma transfer_numbers (W : (PowerSeries (ℤ_[p]))ˣ) (b : (PowerSeries (ℤ_[p]))) (hb : HasLD W b) (hb0 : constantCoeff b=0)
    (a : ℤ) (M : ℕ) (hm : 0<M) :
    ((a+1:ℤ):(ℤ_[p]))*coeff M ((((framed W)^a:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))^M) =
    (a:(ℤ_[p]))*coeff M (((W^(a+1):(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))^M) := by
  have h := transfer_coeff W b hb hb0 a 1 M
  simp only [map_one,mul_one,one_mul,mul_sub,map_sub] at h
  have d := congrArg (coeff M) (((hb.zpow (a+1)).pow M) : HasLD _ _)
  let V : (PowerSeries (ℤ_[p])) := (((W^(a+1):(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))^M)
  change coeff M (theta V)=coeff M ((M:(PowerSeries (ℤ_[p])))*(((a+1:ℤ):(PowerSeries (ℤ_[p])))*b)*V) at d
  rw [show (M:(PowerSeries (ℤ_[p])))*(((a+1:ℤ):(PowerSeries (ℤ_[p])))*b)*V=C (M:(ℤ_[p]))*(C ((a+1:ℤ):(ℤ_[p]))*(V*b)) by rw [map_natCast,map_intCast]; ring,
    coeff_C_mul,coeff_C_mul,coeff_theta] at d
  have dd := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hm.ne') d
  rw [h]
  change ((a+1:ℤ):(ℤ_[p]))*(coeff M V-coeff M (V*b))=_
  push_cast at dd ⊢
  linear_combination dd

def pureQ (c : (ℤ_[p])) (b A : (PowerSeries (ℤ_[p]))) := C c*cut p ((theta A)^2)-b*cut p A

lemma transport_pair (hp : 5≤p) (c : (ℤ_[p])) (hc : 2*c=1) (W : (PowerSeries (ℤ_[p]))ˣ) (hw : constantCoeff (W:(PowerSeries (ℤ_[p])))=1)
    (a : ℤ) (b B A D : (PowerSeries (ℤ_[p]))) (hb : HasLD W b) (hB : HasLD (framed W) B)
    (hA : theta (theta A)=b-expand p (Fact.out : p.Prime).ne_zero b)
    (hD : theta (theta D)=B-expand p (Fact.out : p.Prime).ne_zero B)
    (hAz : constantCoeff A=0) (hDz : constantCoeff D=0) :
    Integrable p (C ((a+1:ℤ):(ℤ_[p]))*into W (obstruction c (C (a:(ℤ_[p]))*B) (C (a:(ℤ_[p]))*D))*(1-b) -
      C (a:(ℤ_[p]))*obstruction c (C ((a+1:ℤ):(ℤ_[p]))*b) (C ((a+1:ℤ):(ℤ_[p]))*A)) := by
  let U := framed W
  let k := a+1
  have hz : constantCoeff b=0 := by rw [ld_unique_value _ hb,cc_ld]
  have hpow (V : (PowerSeries (ℤ_[p]))ˣ) (h : constantCoeff (V:(PowerSeries (ℤ_[p])))=1) (n : ℤ) : constantCoeff ((V^n:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))=1 := by
    have eq : Units.map constantCoeff.toMonoidHom V=1 := Units.ext h
    change ((Units.map constantCoeff.toMonoidHom (V^n)) : (ℤ_[p]))=1
    rw [map_zpow,eq,one_zpow]; rfl
  have scaled (n:ℤ) (v A : (PowerSeries (ℤ_[p]))) (h : theta (theta A)=v-expand p (Fact.out : p.Prime).ne_zero v) :
      theta (theta (C (n:(ℤ_[p]))*A))=C (n:(ℤ_[p]))*v-expand p (Fact.out : p.Prime).ne_zero (C (n:(ℤ_[p]))*v) := by
    simp only [theta_mul,theta_C,zero_mul,zero_add,h,map_mul,expand_C,mul_sub]
  let J := obstruction c (C (a:(ℤ_[p]))*B) (C (a:(ℤ_[p]))*D)
  let H := obstruction c (C (k:(ℤ_[p]))*b) (C (k:(ℤ_[p]))*A)
  have ex := cubic_defect hp c hc (U^a) _ _ (by simpa only [map_intCast] using hB.zpow a)
    (scaled a B D hD) (hpow _ (by rw [framed_cc,hw]) a)
  have es := cubic_defect hp c hc (W^k) _ _ (by simpa only [map_intCast] using hb.zpow k)
    (scaled k b A hA) (hpow _ hw k)
  rw [weighted_criterion p (W^k)]
  intro M
  cases M with
  | zero =>
    have cz (T : (PowerSeries (ℤ_[p]))) : constantCoeff (cut p T)=constantCoeff T := by simp only [←coeff_zero_eq_constantCoeff_apply,coeff_cut,Nat.mul_zero]
    have o (r:(ℤ_[p])) (v T:(PowerSeries (ℤ_[p]))) (h : constantCoeff T=0) : constantCoeff (obstruction c (C r*v) (C r*T))=0 := by
      simp [obstruction,cz,h,show constantCoeff (theta (C r*T))=0 by rw [←coeff_zero_eq_constantCoeff_apply,coeff_theta]; simp]
    simp only [Nat.cast_zero,zero_dvd_iff,pow_zero,one_mul,coeff_zero_eq_constantCoeff_apply,map_sub,map_mul,into,Framing.sub_apply,cc_subst_eq (param_zero W),o _ _ A hAz,o _ _ D hDz,mul_zero,zero_mul,sub_zero]
  | succ m =>
    let M := m+1
    let N : (ℤ_[p]) := ((p*M:ℕ):(ℤ_[p]))
    obtain ⟨tx,hx⟩ := ex M
    obtain ⟨ts,hs⟩ := es M
    have hhi := transfer_numbers W b hb hz a (p*M) (Nat.mul_pos (Fact.out : p.Prime).pos (by omega))
    have hlo := transfer_numbers W b hb hz a M (by omega)
    have hmain := transfer_coeff W b hb hz a J M
    let V : (PowerSeries (ℤ_[p])) := ((W^k:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))^M
    change _=N^2*coeff M ((((U^a:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))^M)*J)+N^3*tx at hx
    change _=N^2*coeff M (V*H)+N^3*ts at hs
    rw [hmain] at hx
    change N∣coeff M (V*(C (k:(ℤ_[p]))*into W J*(1-b)-C (a:(ℤ_[p]))*H))
    rw [show V*(C (k:(ℤ_[p]))*into W J*(1-b)-C (a:(ℤ_[p]))*H)=
      C (k:(ℤ_[p]))*(V*(into W J*(1-b)))-C (a:(ℤ_[p]))*(V*H) by ring,map_sub,coeff_C_mul,coeff_C_mul]
    refine ⟨(a:(ℤ_[p]))*ts-(k:(ℤ_[p]))*tx,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 (show N≠0 from Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Fact.out : p.Prime).ne_zero (by omega))))
    change _=N^2*coeff M (V*(into W J*(1-b)))+_ at hx
    change (k:(ℤ_[p]))*_=_ at hhi hlo
    dsimp only [U,k,V] at *
    linear_combination -(↑(a+1):(ℤ_[p]))*hx + (a:(ℤ_[p]))*hs + hhi-hlo


lemma integrable_add {F G : (PowerSeries (ℤ_[p]))} (hF : Integrable p F) (hG : Integrable p G) :
    Integrable p (F+G) := by
  obtain ⟨A,rfl⟩ := hF
  obtain ⟨B,rfl⟩ := hG
  exact ⟨A+B,by rw [theta_add,mul_add]⟩

theorem transport_pure (hp : 5≤p) (c : (ℤ_[p])) (hc : 2*c=1) (W : (PowerSeries (ℤ_[p]))ˣ)
    (hw : constantCoeff (W:(PowerSeries (ℤ_[p])))=1) (b B A D : (PowerSeries (ℤ_[p])))
    (hb : HasLD W b) (hB : HasLD (framed W) B)
    (hA : theta (theta A)=b-expand p (Fact.out : p.Prime).ne_zero b)
    (hD : theta (theta D)=B-expand p (Fact.out : p.Prime).ne_zero B)
    (hAz : constantCoeff A=0) (hDz : constantCoeff D=0) :
    Integrable p (pureQ c b A) → Integrable p (pureQ c B D) := by
  intro hs
  have h (a : ℤ) := transport_pair hp c hc W hw a b B A D hb hB hA hD hAz hDz
  have hd := integrable_sub (h 1) (h (-2))
  have scaleC (t : (ℤ_[p])) : into W (C t)=C t := by
    rw [into,Framing.sub_apply,subst_C]
    rfl
  simp only [scaled_obstruction,map_add (into W),map_mul (into W),scaleC] at hd
  norm_num only [Int.reduceAdd,Int.cast_ofNat,Int.cast_neg,Int.cast_one,one_pow,neg_sq,
    map_pow,map_neg,map_one,map_ofNat] at hd
  let Q := into W (pureQ c B D)*(1-b)-pureQ c b A
  have h6 : Integrable p (C (6:(ℤ_[p]))*Q) := by
    convert hd using 1
    dsimp only [Q,pureQ]
    rw [map_ofNat]
    ring
  have h2 : IsUnit (2:(ℤ_[p])) := by exact_mod_cast padic_unit_of_lt (p:=p) (k:=2) (by decide) (by omega)
  have h3 : IsUnit (3:(ℤ_[p])) := by exact_mod_cast padic_unit_of_lt (p:=p) (k:=3) (by decide) (by omega)
  let u := (h2.mul h3).unit
  have hu : (u:(ℤ_[p]))=6 := by change (2:(ℤ_[p]))*3=6; norm_num
  have hd' := integrable_scale (↑u⁻¹:(ℤ_[p])) h6
  rw [←mul_assoc,←map_mul,←hu,u.inv_mul,map_one,one_mul] at hd'
  have hj : IsUnit (1-b) := isUnit_iff_constantCoeff.mpr (by simp [ld_unique_value _ hb,cc_ld])
  apply (integrable_into p hb hj _).mp
  simpa only [Q,sub_add_cancel] using integrable_add hd' hs

end
end A372214.Cartier

-- B2Explicit

namespace A372214.Primitive
open A372214.Cyclotomic A372214.Completion A372214.Taylor A372214.Framing A372214.Cartier PowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def half (hp : 5≤p) : (ℤ_[p]) := ↑(padic_unit_of_lt (p:=p) (k:=2) (by decide) (by omega)).unit⁻¹
lemma half_spec (hp : 5≤p) : (2:(ℤ_[p]))*half hp=1 :=
  (padic_unit_of_lt (p:=p) (k:=2) (by decide) (by omega)).unit.mul_inv

def S₂ (hp : 5≤p) (L : (PowerSeries (ℤ_[p]))) := term hp 2 (by decide) (branchD hp (half hp)) (-regular L)
def S₃ (hp : 5≤p) (L : (PowerSeries (ℤ_[p]))) := term hp 3 (by decide) (branchD hp (half hp)) (-regular L)

theorem symmetric_primitives (hp : 5≤p) :
    ∃ b L A V : (PowerSeries (ℤ_[p])),
      theta (branchZ hp)=b*branchZ hp ∧
      theta L=b-expand p (Fact.out : p.Prime).ne_zero b ∧
      PowerSeries.map (algebraMap (ℤ_[p]) ℚ_[p]) L=defect hp ∧
      constantCoeff A=0 ∧ theta A=L ∧
      PowerSeries.map (algebraMap (ℤ_[p]) ℚ_[p]) A=canonical hp ∧
      regular A=formulaA hp (regular L) (S₂ hp L) ∧
      regular V=formulaV hp (half hp) (regular L) (S₃ hp L) ∧
      theta V=C (half hp)*L^2-expand p (Fact.out : p.Prime).ne_zero b*A ∧
      C (p:(ℤ_[p]))*theta (cut p V)=pureQ (half hp) b A := by
  obtain ⟨b,D,hb,hD⟩ := bounded_branch (p:=p) hp
  let L := theta D
  have hL : theta L=b-expand p (Fact.out : p.Prime).ne_zero b := hD
  have hl : constantCoeff L=0 := by rw [←coeff_zero_eq_constantCoeff_apply,coeff_theta]; simp
  have hlog : PowerSeries.map (algebraMap (ℤ_[p]) ℚ_[p]) L=defect hp := by
    rw [←defect_of_bounded hp D b hb hD]
    ext n; simp only [L,coeff_theta,coeff_map,map_mul,map_natCast]
  let c := half (p:=p) hp
  have hc : 2*c=1 := half_spec hp
  let ds := branchD hp c
  have rates := branch_rates hp b hb c hc
  have ht := close_path hp c hc (-regular L) (endpoint hp b L hb hL hl)
  have tails := tail_identities hp ds (regular L) (regular b) (polyG hp) c hc rates.1 ht
  let a := formulaA hp (regular L) (S₂ hp L)
  let v := formulaV hp c (regular L) (S₃ hp L)
  obtain ⟨ha,hv⟩ := primitive_derivatives hp c hc (regular L) (S₂ hp L) (S₃ hp L) (ds 0) b hb rates.2 tails.1 tails.2
  have hz : constantCoeff (regularPart a.property)=0 := formula_zero hp b L hb hL hl c hc
  obtain ⟨ar,aq⟩ := identify_regular hp a L hlog ha hz
  let A := regularPart a.property
  have hA : theta A=L := by
    apply regular_inj; rw [←euler_regular,show regular A=a from ar.symm]; exact ha
  let rhs := C c*L^2-expand p (Fact.out : p.Prime).ne_zero b*A
  have hR : diff v=regular rhs := by
    change diff v=regular (C c*L^2-_ * A)
    change diff v=scalar c*regular L^2-a*(regular b-diff (regular L)) at hv
    rw [show diff (regular L)=regular (theta L) from euler_regular L,hL,map_sub,sub_sub_cancel,ar] at hv
    simp only [map_sub,map_mul,map_pow]
    change _=scalar c*regular L^2-regular _*regular A
    rw [mul_comm (regular _) (regular A)]
    exact hv
  let V := regularPart v.property
  have vr : v=regular V := regular_of_derivative v rhs hR
  have hV : theta V=rhs := by
    apply regular_inj; rw [←euler_regular,←vr]; exact hR
  refine ⟨b,L,A,V,hb,hL,hlog,hz,hA,aq,ar.symm,vr.symm,hV,?_⟩
  unfold pureQ
  rw [hA]
  exact second_to_cartier (Fact.out : p.Prime).ne_zero hV

end
end A372214.Primitive

-- B2

namespace A372214.Primitive
open A372214.Cyclotomic A372214.Framing A372214.Cartier PowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

/-- The original coordinate is X=s/√z. -/
def branchX (hp : 5≤p) : (PowerSeries (ℤ_[p])) := out (rootUnit hp) (branchZ hp)

lemma branchX_square (hp : 5≤p) : branchX hp=(framed (rootUnit hp):(PowerSeries (ℤ_[p])))^2 := by
  rw [branchX,←root_sq,map_pow,val_framed]

theorem branchX_equation (hp : 5≤p) : X*((branchX hp)^2+branchX hp+1)=branchX hp-1 := by
  let W := rootUnit (p:=p) hp
  let z := branchZ (p:=p) hp
  apply into_inj (rootUnit hp)
  simp only [branchX,map_mul,map_add,map_pow,map_sub,map_one,into_X,into_out]
  apply W.isUnit.mul_right_cancel
  have hh : X*(z^2+z+1)=(z-1)*(W:(PowerSeries (ℤ_[p]))) := Symmetric.branch _ _
  change param W*(z^2+z+1)*(W:(PowerSeries (ℤ_[p])))=(z-1)*(W:(PowerSeries (ℤ_[p])))
  rw [←hh,←param_mul W]; ring

lemma scaled_pure (c a : (ℤ_[p])) (b A : (PowerSeries (ℤ_[p]))) :
    pureQ c (C a*b) (C a*A)=C (a^2)*pureQ c b A := by
  unfold pureQ
  rw [theta_mul,theta_C,zero_mul,zero_add,mul_pow,←map_pow,cut_C_mul,cut_C_mul,map_pow]
  ring

lemma scaled_theta (a : (ℤ_[p])) (b A : (PowerSeries (ℤ_[p]))) (ha : theta (theta A)=b-expand p (Fact.out : p.Prime).ne_zero b) :
    theta (theta (C a*A))=C a*b-expand p (Fact.out : p.Prime).ne_zero (C a*b) := by
  simp only [theta_mul,theta_C,zero_mul,zero_add,ha,map_mul,expand_C,mul_sub]

/-- Transport of the pure quadratic obstruction to the actual branch in X. -/
theorem X_cartier (hp : 5≤p) :
    ∃ b A V : (PowerSeries (ℤ_[p])), theta (branchX hp)=b*branchX hp ∧
      constantCoeff A=0 ∧ theta (theta A)=b-expand p (Fact.out : p.Prime).ne_zero b ∧
      C (p:(ℤ_[p]))*theta V=pureQ (half hp) b A := by
  obtain ⟨b,L,A,V,hb,hL,_,hAz,hA,_,_,_,_,hV⟩ := symmetric_primitives (p:=p) hp
  let W := rootUnit (p:=p) hp
  let c := half (p:=p) hp
  let bW := C c*b
  let AW := C c*A
  have hc : 2*c=1 := half_spec hp
  have hs : Integrable p (pureQ c b A) := ⟨cut p V,hV.symm⟩
  have hQ : Integrable p (pureQ c bW AW) := by
    rw [show pureQ c bW AW=_ from scaled_pure c c b A]
    exact integrable_scale _ hs
  have hθ : theta (theta AW)=bW-expand p (Fact.out : p.Prime).ne_zero bW :=
    scaled_theta c b A (by rw [hA,hL])
  have hw : HasLD W bW := by
    have hh := hb
    rw [←root_sq,show (rootUnit hp:(PowerSeries (ℤ_[p])))^2=(W:(PowerSeries (ℤ_[p])))*(W:(PowerSeries (ℤ_[p]))) by rw [pow_two],theta_mul] at hh
    have hC := congrArg C hc
    simp only [map_mul,map_one,map_ofNat] at hC
    change theta (W:(PowerSeries (ℤ_[p])))=bW*(W:(PowerSeries (ℤ_[p])))
    apply W.isUnit.mul_right_cancel
    dsimp only [bW]
    linear_combination C c*hh-theta (W:(PowerSeries (ℤ_[p])))*(W:(PowerSeries (ℤ_[p])))*hC
  have hAW : constantCoeff AW=0 := by simp [AW,hAz]
  have hbd : Bounded W := ⟨bW,AW,hw,hθ⟩
  obtain ⟨B,D,hB,hD⟩ := bounded_framed hp hbd (root_cc hp)
  let T := D-C (constantCoeff D)
  have hT : theta (theta T)=B-expand p (Fact.out : p.Prime).ne_zero B := by
    simpa only [T,theta_sub,theta_C,sub_zero] using hD
  have hTz : constantCoeff T=0 := by simp [T]
  have hx := transport_pure hp c hc W (root_cc hp) bW B AW T hw hB hθ hT hAW hTz hQ
  have hq : Integrable p (pureQ c (C (2:(ℤ_[p]))*B) (C (2:(ℤ_[p]))*T)) := by
    rw [scaled_pure]; exact integrable_scale _ hx
  obtain ⟨Y,hY⟩ := hq
  refine ⟨C (2:(ℤ_[p]))*B,C (2:(ℤ_[p]))*T,Y,?_,by simp [hTz],scaled_theta 2 B T hT,hY.symm⟩
  rw [branchX_square,map_ofNat]
  simpa only [HasLD,W,Units.val_pow_eq_pow_val,Nat.cast_ofNat] using hB.pow 2

end
end A372214.Primitive

-- B3Anchor

namespace A372214.B3
open A372214.Framing A372214.Primitive A372214.Cartier PowerSeries A372214.Cyclotomic
noncomputable section
variable {p : ℕ} [Fact p.Prime]

lemma cyclo_ld (a : ℕ) (ha : 0<a) : HasLD (cycloUnit a ha : (PowerSeries (ℤ_[p]))ˣ) (mk fun k => if 0<k ∧ a∣k then -(a:(ℤ_[p])) else 0) := by
  let b : (PowerSeries (ℤ_[p])) := mk fun k => if 0<k ∧ a∣k then -(a:(ℤ_[p])) else 0
  have hb : HasLD (cycloUnit a ha) b := by
    change theta (1-X^a)=b*(1-X^a)
    ext k
    rw [coeff_theta,map_sub,mul_sub b,mul_one,map_sub,coeff_mul_X_pow']
    simp only [b,coeff_mk,coeff_one,coeff_X_pow]
    by_cases h : a≤k
    · rw [if_pos h]
      have hk : 0<k := by omega
      have div : a∣k-a ↔ a∣k := Nat.dvd_sub_iff_left h dvd_rfl
      by_cases he : k=a
      · subst k; simp [ha,ha.ne']
      · have hk' : 0<k-a := by omega
        simp [hk, hk.ne', hk',he, div]
    · have hka : k≠a := by omega
      by_cases hk : k=0
      · simp [hk,ha.ne']
      · have hn : ¬a∣k := fun h' => h (Nat.le_of_dvd (by omega) h')
        simp [hk,hn,h,hka]
  exact hb

def Z (hp : 5≤p) : (PowerSeries (ℤ_[p]))ˣ := framed (W hp)^2
lemma Zval (hp : 5≤p) : (Z hp:(PowerSeries (ℤ_[p])))=branchX hp := (branchX_square hp).symm
lemma Zcc (hp : 5≤p) : constantCoeff (Z hp:(PowerSeries (ℤ_[p])))=1 := by
  change constantCoeff ((framed (W hp):(PowerSeries (ℤ_[p])))^2)=1
  rw [map_pow,framed_cc,ccW,one_pow]

lemma minus_anchor (hp : 5≤p) (M : ℕ) (hm : 0<M) :
    coeff (p*M) (((plus*(Z hp)⁻¹:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))^(p*M))=coeff M (((plus*(Z hp)⁻¹:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))^M) := by
  have he : plus*(Z hp)⁻¹=(framed (phi:(PowerSeries (ℤ_[p]))ˣ))⁻¹ := by rw [Z,identify]; simp [mul_comm,mul_left_comm]
  rw [he]
  let d (a : ℕ) : (PowerSeries (ℤ_[p])) := mk fun k => if 0<k ∧ a∣k then -(a:(ℤ_[p])) else 0
  let b := d 3+ (2:(PowerSeries (ℤ_[p])))*(-d 1)
  have hb : HasLD (phi:(PowerSeries (ℤ_[p]))ˣ) b := (cyclo_ld 3 (by decide)).mul ((cyclo_ld 1 (by decide)).inv.pow 2)
  have h (n : ℕ) : coeff n (((framed (phi:(PowerSeries (ℤ_[p]))ˣ))⁻¹:(PowerSeries (ℤ_[p]))ˣ).val^n)=coeff n (1-b) := by
    have ht := transfer_coeff (phi:(PowerSeries (ℤ_[p]))ˣ) b hb (by rw [ld_unique_value _ hb,cc_ld]) (-1) 1 n
    norm_num at ht
    simpa using ht
  rw [h,h]
  have cop := ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (show ¬p∣3 by intro hh; have := Nat.le_of_dvd (by decide : 0<3) hh; omega)).symm
  have hd : 3∣p*M ↔ 3∣M := cop.dvd_mul_left
  simp [b,d,two_mul,hm,hm.ne',Nat.mul_pos (Fact.out : p.Prime).pos hm,hd,(Nat.mul_pos (Fact.out : p.Prime).pos hm).ne']

end
end A372214.B3

-- B3Cubic

namespace A372214.B3
open PowerSeries A372214.Primitive A372214.Framing A372214.Cyclotomic A372214.Cartier
noncomputable section
variable {p : ℕ} [Fact p.Prime]

lemma plus_diag (n : ℕ) : coeff n (((plus:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))^n)=1 := by
  rw [plus_val]
  have h := Polynomial.coeff_one_add_X_pow (R:=(ℤ_[p])) n n
  simpa only [←Polynomial.coeff_coe,Polynomial.coe_pow,Polynomial.coe_add,Polynomial.coe_one,Polynomial.coe_X,Nat.choose_self,Nat.cast_one] using h

lemma cut_add' (F G : (PowerSeries (ℤ_[p]))) : cut p (F+G)=cut p F+cut p G := by ext; simp

lemma interp (c : (ℤ_[p])) (b d A D : (PowerSeries (ℤ_[p]))) :
    obstruction c (b+d) (A+D) =
      obstruction c b A+obstruction c b A+
      (pureQ c d D+pureQ c d D)-obstruction c (b-d) (A-D) := by
  unfold obstruction pureQ
  rw [theta_add,theta_sub,cut_add',cut_sub]
  rw [show (theta A+theta D)^2= (theta A)^2+(theta D)^2+(theta A*theta D+theta A*theta D) by ring,
    show (theta A-theta D)^2= (theta A)^2+(theta D)^2-(theta A*theta D+theta A*theta D) by ring]
  simp only [cut_add',cut_sub]
  ring

theorem cubic (hp : 5≤p) (M : ℕ) (hm : 0<M) :
    ((p*M:ℕ):(ℤ_[p]))^3 ∣ coeff (p*M) (((plus*Z hp:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))^(p*M))-coeff M (((plus*Z hp:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))^M) := by
  obtain ⟨b,T,hb,hT⟩ := bounded_plus (p:=p) hp
  let A := T-C (constantCoeff T)
  let c := half (p:=p) hp
  have hA : theta (theta A)=b-expand p (Fact.out : p.Prime).ne_zero b := by
    simpa only [A,theta_sub,theta_C,sub_zero] using hT
  have hAz : constantCoeff A=0 := by simp [A]
  have hP : constantCoeff ((plus:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))=1 := by simp [plus_val]
  obtain ⟨d,D,V,hd,hDz,hD,hV⟩ := X_cartier (p:=p) hp
  have hz : HasLD (Z hp) d := by simpa only [HasLD,Zval] using hd
  have h0 := (criterion hp c (half_spec hp) plus b A hb hA hP hAz).mpr
    (fun m _ => by rw [plus_diag,plus_diag,sub_self]; exact dvd_zero _)
  have hQ : Integrable p (pureQ c d D) := ⟨V,hV.symm⟩
  have hminus : HasLD (plus*(Z hp)⁻¹) (b-d) := by simpa [sub_eq_add_neg] using hb.mul hz.inv
  have hZm : constantCoeff (((Z hp)⁻¹:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p]))) = 1 := by
    have h := congrArg constantCoeff (Z hp).mul_inv
    rw [map_mul,Zcc,one_mul,map_one] at h
    exact h
  have hm' := (criterion hp c (half_spec hp) _ (b-d) (A-D) hminus
    (by rw [theta_sub,theta_sub,hA,hD,map_sub]; ring)
    (by simp [hP,hZm]) (by simp [hAz,hDz])).mpr
    (fun m hm => by rw [minus_anchor hp m hm,sub_self]; exact dvd_zero _)
  apply (criterion hp c (half_spec hp) _ (b+d) (A+D) (hb.mul hz)
    (by rw [theta_add,theta_add,hA,hD,map_add]; ring)
    (by simp [hP,Zcc]) (by simp [hAz,hDz])).mp _ M hm
  rw [interp]
  exact integrable_sub (integrable_add (integrable_add h0 h0) (integrable_add hQ hQ)) hm'
end
end A372214.B3

-- B3Bridge

namespace A372214.B3
open PowerSeries A372214.Primitive A372214.Framing A372214.Cyclotomic
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem bridge (hp : 5≤p) (G : (PowerSeries (ℤ_[p]))) (hG : G=1+2*X*G+X*G^2) (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), coeff j (G^n))=coeff n (((plus*Z hp:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))^n) := by
  let P : (PowerSeries (ℤ_[p]))ˣ := plus
  let g := into P
  let t := param P
  let b := ld P
  have hpv : (P:(PowerSeries (ℤ_[p])))=1+X := plus_val
  have ht : t*(P:(PowerSeries (ℤ_[p])))=X := param_mul P
  have hEq := congrArg g hG
  simp only [map_add,map_one,map_mul,map_pow,map_ofNat,show g X=t from into_X P] at hEq
  have ha : X*((g G)^2+g G+1)=g G-1 := by
    have hh := congrArg (fun u : (PowerSeries (ℤ_[p])) => u*(P:(PowerSeries (ℤ_[p])))) hEq
    rw [hpv] at ht hh
    linear_combination -hh-((g G)^2+2*g G)*ht
  have hz := branchX_equation (p:=p) hp
  have hu : IsUnit (1-X*(g G+branchX hp+1)) := isUnit_iff_constantCoeff.mpr (by simp)
  have he : g G=branchX hp := by
    apply hu.mul_right_cancel
    linear_combination hz-ha
  have hd : b*(P:(PowerSeries (ℤ_[p])))=X := by
    rw [←(has_ld P),hpv,theta_add,theta_one,theta_X,zero_add]
  have ht' : 1-t=1-b := by
    rw [show t=b from P.isUnit.mul_right_cancel (ht.trans hd.symm)]
  have hg := congrArg g (mk_one_mul_one_sub_eq_one (ℤ_[p]))
  simp only [map_mul,map_sub,map_one,show g X=t from into_X P,ht'] at hg
  have hr := substitute_coeff P b t (G^n*mk 1) n (has_ld P) (param_zero P) (cc_ld P) ht
  rw [←Framing.sub_apply _ (param_zero P)] at hr
  change coeff n (g (G^n*mk 1)*((P:(PowerSeries (ℤ_[p])))^n*(1-b)))=_ at hr
  rw [map_mul g,map_pow g,he,show (branchX hp)^n*g (mk 1)*((P:(PowerSeries (ℤ_[p])))^n*(1-b))=((P:(PowerSeries (ℤ_[p])))*branchX hp)^n*(g (mk 1)*(1-b)) by rw [mul_pow]; ring,hg,mul_one] at hr
  rw [Units.val_mul,Zval,hr,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp
end
end A372214.B3

-- B3Main

open PowerSeries A372214.B3 A372214.Framing in
theorem OMA.solution : type_of% @OMA.S_oeis_a372214.main := by
  intro G hG p hprime hp n k hn hk
  letI : Fact p.Prime := ⟨hprime⟩
  let g := PowerSeries.map (Int.castRingHom ℤ_[p]) G
  have hg : g=1+2*X*g+X*g^2 := by
    simpa only [g,map_add,map_mul,map_pow,map_ofNat,map_one,map_X] using
      congrArg (PowerSeries.map (Int.castRingHom ℤ_[p])) hG
  have val (N : ℕ) : ((OMA.S_oeis_a372214.A G N : ℤ) : ℤ_[p])=coeff N (((plus*Z hp:(PowerSeries ℤ_[p])ˣ):PowerSeries ℤ_[p])^N) := by
    rw [←bridge hp g hg,OMA.S_oeis_a372214.A,Int.cast_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp [g,←map_pow,coeff_map]
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  let M := n*p^r
  have hM : 0<M := Nat.mul_pos hn (pow_pos hprime.pos _)
  have hN : n*p^(r+1)=p*M := by dsimp [M]; ring
  let δ := OMA.S_oeis_a372214.A G (n*p^(r+1))-OMA.S_oeis_a372214.A G M
  have hd : ((p*M:ℕ):ℤ_[p])^3 ∣ (δ:ℤ_[p]) := by
    rw [show (δ:ℤ_[p])=_ from Int.cast_sub ..,val,val,hN]
    exact cubic hp M hM
  let e := 3*(r+1)
  have he : (p:ℤ_[p])^e ∣ (δ:ℤ_[p]) := by
    apply dvd_trans _ hd
    refine ⟨(n:ℤ_[p])^3,?_⟩
    simp only [M,Nat.cast_mul,Nat.cast_pow,e]
    rw [Nat.mul_comm 3, pow_mul,pow_succ]
    ring
  have hz : PadicInt.toZModPow (p:=p) e (δ:ℤ_[p])=0 := by
    rw [←RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton]
    exact he
  rw [map_intCast] at hz
  have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd δ (p^e)).mp hz
  simpa only [Nat.succ_sub_one,Nat.cast_pow,M,e] using hdvd
