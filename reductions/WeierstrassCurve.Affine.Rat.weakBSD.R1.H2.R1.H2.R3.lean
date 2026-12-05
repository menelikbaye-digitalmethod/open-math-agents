import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1
import Mathlib

/-!
# Two local-to-global tests in the no-tower step for rational Sha

For the rational curves y²=x³-px and y²=x³+4px with p prime and 3 modulo 8,
the two quartic covering families satisfy the Hasse principle for every
nonzero rational squareclass parameter. Local points force the classes
1, -p respectively 1, p, and each surviving class has a rational point.
After proving even valuations away from the coefficient, we use the
squareclass representative argument of 80RED, team note 489593.

H1 isolates the geometric input connecting the explicit coverings to
the two isogeny kernels in the registered cohomological Sha. With these
maps, both 2-primary subgroups vanish. H2 is the residual no-tower claim
outside the two families up to rational changes of Weierstrass variables.
-/

-- uses note #489593

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem quartic_hasse (p : ℕ) [Fact p.Prime] (mod8 : p%8=3) (x : ℚ) (non : x≠0) :
    let point := fun (K : Type) [Field K] [CharZero K] (b : ℤ) (x : ℚ) => ∃ u v w : K, (u≠0 ∨ v≠0) ∧ w^2=(x:K)*u^4+((b:K)/(x:K))*v^4
    let localPoints (b : ℤ) := point ℝ b x ∧ ∀(l : ℕ) [Fact l.Prime], point ℚ_[l] b x
    ((localPoints (-(p:ℤ)) ↔ ∃t : ℚ,x=t^2 ∨ x= -(p:ℚ)*t^2) ∧
     (localPoints (-(p:ℤ)) ↔ point ℚ (-(p:ℤ)) x)) ∧
    ((localPoints (4*(p:ℤ)) ↔ ∃t : ℚ,x=t^2 ∨ x=(p:ℚ)*t^2) ∧
     (localPoints (4*(p:ℤ)) ↔ point ℚ (4*(p:ℤ)) x)) := by
  intro point localPoints
  let HasPoint (K : Type) [Field K] (d e : ℤ) : Prop :=
    ∃ u v w : K, (u≠0 ∨ v≠0) ∧ w^2=(d:K)*u^4+(e:K)*v^4

  have swap {K : Type} [Field K] {d e : ℤ} (h : HasPoint K d e) : HasPoint K e d := by
    obtain ⟨u,v,w,nz,eq⟩ := h
    exact ⟨v,u,w,nz.symm,by rw [eq,add_comm]⟩

  have chart {p : ℕ} [Fact p.Prime] {u v w : ℚ_[p]} (d e : ℤ)
      (un : u≠0) (le : ‖v‖≤‖u‖) (eq : w^2=(d:ℚ_[p])*u^4+(e:ℚ_[p])*v^4) :
      ∃ z y : ℤ_[p], y^2=(d:ℤ_[p])+(e:ℤ_[p])*z^4 := by
    have small : ‖v/u‖≤1 := by rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr un)).mpr le
    let z : ℤ_[p] := ⟨v/u,small⟩
    let rhs : ℤ_[p] := (d:ℤ_[p])+(e:ℤ_[p])*z^4
    have he : (w/u^2)^2=(rhs:ℚ_[p]) := by
      change (w/u^2)^2=(d:ℚ_[p])+(e:ℚ_[p])*(v/u)^4
      rw [div_pow,eq,←pow_mul,div_pow]
      field_simp [un]; ring
    have bound := rhs.property
    change ‖(rhs:ℚ_[p])‖≤1 at bound
    rw [←he,norm_pow] at bound
    have smallw : ‖w/u^2‖≤1 := by nlinarith [sq_nonneg (‖w/u^2‖-1)]
    exact ⟨z,⟨w/u^2,smallw⟩,Subtype.ext he⟩

  have integral_charts {p : ℕ} [Fact p.Prime] {d e : ℤ} (h : HasPoint ℚ_[p] d e) :
      ∃ u v w : ℤ_[p], (u=1 ∨ v=1) ∧ w^2=(d:ℤ_[p])*u^4+(e:ℤ_[p])*v^4 := by
    obtain ⟨u,v,w,nz,eq⟩ := h
    rcases le_total ‖v‖ ‖u‖ with le|le
    · have un : u≠0 := by
        rintro rfl
        simp only [norm_zero,norm_le_zero_iff] at le
        exact nz.elim (fun h => h rfl) (fun h => h le)
      obtain ⟨z,y,h⟩ := chart d e un le eq
      exact ⟨1,z,y,Or.inl rfl,by simpa using h⟩
    · have vn : v≠0 := by
        rintro rfl
        simp only [norm_zero,norm_le_zero_iff] at le
        exact nz.elim (fun h => h le) (fun h => h rfl)
      obtain ⟨z,y,h⟩ := chart e d vn le (by rw [eq,add_comm])
      exact ⟨z,1,y,Or.inr rfl,by simpa [add_comm] using h⟩

  have red_dvd {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} (h : PadicInt.toZMod x=0) :
      (p:ℤ_[p])∣x := by
    apply Ideal.mem_span_singleton.mp
    rw [←PadicInt.maximalIdeal_eq_span_p,←PadicInt.ker_toZMod]
    exact h

  have minus_one_obstruction {p : ℕ} [hp : Fact p.Prime] (mod : p%4=3) :
      ¬HasPoint ℚ_[p] (-1) p := by
    intro pt
    obtain ⟨u,v,w,primitive,eq⟩ := integral_charts pt
    let red : ℤ_[p] →+* ZMod p := PadicInt.toZMod
    have r : (red w)^2=-(red u)^4 := by
      have h := congrArg red eq
      simpa using h
    have ru : red u=0 := by
      by_contra non
      have s : (red w/(red u)^2)^2=(-1:ZMod p) := by
        rw [div_pow,←pow_mul,r]
        field_simp [non]
      have square : IsSquare (-1:ZMod p) := ⟨red w/(red u)^2,by simpa only [←sq] using s.symm⟩
      exact (ZMod.exists_sq_eq_neg_one_iff.mp square) mod
    have rw0 : red w=0 := by simpa [ru] using r
    rcases primitive with hu|hv
    · simp [hu] at ru
    · obtain ⟨i,hi⟩ := red_dvd ru
      obtain ⟨j,hj⟩ := red_dvd rw0
      have hp0 : (p:ℤ_[p])≠0 := by exact_mod_cast hp.out.ne_zero
      have h : (p:ℤ_[p])*(p*(j^2+p^2*i^4))=p*1 := by
        calc _ = w^2+u^4 := by rw [hi,hj]; ring
             _ = _ := by rw [eq,hv]; push_cast; ring
      have no := congrArg red (mul_left_cancel₀ hp0 h)
      simp at no

  have two_obstruction {p : ℕ} (mod : p%8=3) :
      ¬HasPoint ℚ_[2] 2 (2*p) := by
    intro pt
    obtain ⟨u,v,w,primitive,eq⟩ := integral_charts pt
    let red : ℤ_[2] →+* ZMod 16 := PadicInt.toZModPow 4
    have twice : (2:ZMod 16)*p=6 := by
      have h := congrArg (fun k : ℕ => (k:ZMod 16)) (show (2*p)%16=6 by omega)
      simpa only [ZMod.natCast_mod,Nat.cast_mul,Nat.cast_ofNat] using h
    have h : (red w)^2=2*(red u)^4+6*(red v)^4 := by
      have hit := congrArg red eq
      have two : red 2=2 := map_natCast red 2
      simpa [two,twice] using hit
    rcases primitive with hu|hv
    · rw [hu,map_one] at h
      exact (by decide +kernel : ∀ x y : ZMod 16, y^2≠2*1^4+6*x^4) _ _ h
    · rw [hv,map_one] at h
      exact (by decide +kernel : ∀ x y : ZMod 16, y^2≠2*x^4+6*1^4) _ _ h

  have map_point {K F : Type} [Field K] [Field F] (f : K →+* F) {d e : ℤ}
      (h : HasPoint K d e) : HasPoint F d e := by
    obtain ⟨u,v,w,nz,eq⟩ := h
    exact ⟨f u,f v,f w,nz.imp (map_ne_zero f).mpr (map_ne_zero f).mpr,by simpa using congrArg f eq⟩

  have sign_abs (x : ℤ) : x=(x.natAbs:ℤ) ∨ x= -(x.natAbs:ℤ) := by
    cases x with
    | ofNat _ => exact Or.inl rfl
    | negSucc _ => exact Or.inr rfl

  have other_factor {a u v b : ℤ} (h : a*u=b) (h2 : a*v=b) (non : a≠0) :
      u=v := mul_left_cancel₀ non (h.trans h2.symm)

  have square_point (K : Type) [Field K] {d e t : ℤ} (square : d=t^2) :
      HasPoint K d e := by
    refine ⟨1,0,(t:K),Or.inl one_ne_zero,?_⟩
    simp [square]

  have primary_classes {p : ℕ} [hp : Fact p.Prime] (mod : p%4=3)
      {d e : ℤ} (prod : d*e= -(p:ℤ)) :
      (HasPoint ℚ_[p] d e ↔ d=1 ∨ d= -(p:ℤ)) ∧ (HasPoint ℚ d e ↔ d=1 ∨ d= -(p:ℤ)) := by
    have nz : (p:ℤ)≠0 := by exact_mod_cast hp.out.ne_zero
    have factors : d.natAbs*e.natAbs=p := by simpa [Int.natAbs_mul] using congrArg Int.natAbs prod
    have divis : d.natAbs∣p := ⟨e.natAbs,factors.symm⟩
    have options : d=1 ∨ d= -1 ∨ d=(p:ℤ) ∨ d= -(p:ℤ) := by
      have a := (Nat.dvd_prime hp.out).mp divis
      have b := sign_abs d
      rcases a with h|h <;> rw [h] at b <;> omega
    have necessary (localP : HasPoint ℚ_[p] d e) : d=1 ∨ d= -(p:ℤ) := by
      rcases options with h|h|h|h
      · exact Or.inl h
      · subst d
        have he : e=(p:ℤ) := other_factor prod (by ring) (by decide)
        exact False.elim (minus_one_obstruction mod (he ▸ localP))
      · subst d
        have he : e= -1 := other_factor prod (by ring) nz
        exact False.elim (minus_one_obstruction mod (swap (he ▸ localP)))
      · exact Or.inr h
    have rational (alt : d=1 ∨ d= -(p:ℤ)) : HasPoint ℚ d e := by
      rcases alt with h|h
      · exact square_point ℚ (t:=1) (by simpa using h)
      · subst d
        have he : e=1 := other_factor prod (by ring) (neg_ne_zero.mpr nz)
        exact swap (square_point ℚ (t:=1) (by simpa using he))
    exact ⟨⟨necessary,fun alt => map_point (algebraMap ℚ ℚ_[p]) (rational alt)⟩,
      ⟨fun pt => necessary (map_point (algebraMap ℚ ℚ_[p]) pt),rational⟩⟩

  have positive_coeffs {d e : ℤ} (dp : 0<d*e) (h : HasPoint ℝ d e) : 0<d ∧ 0<e := by
    rcases (mul_pos_iff.mp dp) with both|⟨hd,he⟩
    · exact both
    obtain ⟨u,v,w,nz,eq⟩ := h
    have dr : (d:ℝ)<0 := by exact_mod_cast hd
    have er : (e:ℝ)<0 := by exact_mod_cast he
    have bad : (d:ℝ)*u^4+(e:ℝ)*v^4<0 := by
      rcases nz with h|h
      · exact add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos dr (by positivity)) (mul_nonpos_of_nonpos_of_nonneg er.le (by positivity))
      · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonpos_of_nonneg dr.le (by positivity)) (mul_neg_of_neg_of_pos er (by positivity))
    linarith only [bad,eq,sq_nonneg w]

  have four_prime_divisors {p d : ℕ} (hp : p.Prime) (h : d∣4*p) :
      d=1 ∨ d=2 ∨ d=4 ∨ d=p ∨ d=2*p ∨ d=4*p := by
    obtain ⟨a,b,ha,hb,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul h
    obtain ⟨i,bound,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show a∣2^2 from ha)
    rcases (Nat.dvd_prime hp).mp hb with rfl|rfl <;> interval_cases i <;> simp

  have dual_classes {p : ℕ} (hp : p.Prime) (mod : p%8=3)
      {d e : ℤ} (prod : d*e=4*(p:ℤ)) :
      let good := d=1 ∨ d=4 ∨ d=(p:ℤ) ∨ d=4*(p:ℤ)
      ((HasPoint ℝ d e ∧ HasPoint ℚ_[2] d e) ↔ good) ∧ (HasPoint ℚ d e ↔ good) := by
    intro good
    have pp : (0:ℤ)<p := by exact_mod_cast hp.pos
    have localize (h : HasPoint ℚ d e) := And.intro (map_point (algebraMap ℚ ℝ) h) (map_point (algebraMap ℚ ℚ_[2]) h)
    have necessary (localP : HasPoint ℝ d e ∧ HasPoint ℚ_[2] d e) : good := by
      have pos := positive_coeffs (show 0<d*e by rw [prod]; positivity) localP.1
      have factor : d.natAbs*e.natAbs=4*p := by simpa [Int.natAbs_mul] using congrArg Int.natAbs prod
      have possible := four_prime_divisors hp (show d.natAbs∣4*p from ⟨_,factor.symm⟩)
      have dn : (d.natAbs:ℤ)=d := by rw [Int.natCast_natAbs,abs_of_pos pos.1]
      have discarded (shape : d=2 ∨ d=2*(p:ℤ)) : False := by
        rcases shape with eq|eq
        · subst d
          have he : e=2*(p:ℤ) := other_factor prod (by ring) (by decide)
          exact two_obstruction mod (he ▸ localP.2)
        · subst d
          have he : e=2 := other_factor prod (by ring) (by positivity)
          exact two_obstruction mod (swap (he ▸ localP.2))
      change d=1 ∨ d=4 ∨ d=(p:ℤ) ∨ d=4*(p:ℤ)
      rcases possible with a|a|a|a|a|a
      · left; omega
      · exact (discarded (Or.inl (by omega))).elim
      · right; left; omega
      · right; right; left; omega
      · exact (discarded (Or.inr (by omega))).elim
      · right; right; right; omega
    have rational (ok : good) : HasPoint ℚ d e := by
      rcases ok with h|h|h|h
      · exact square_point ℚ (t:=1) (by simpa using h)
      · exact square_point ℚ (t:=2) (by simpa using h)
      · subst d
        have he : e=4 := other_factor prod (by ring) (by positivity)
        exact swap (square_point ℚ (t:=2) (by simpa using he))
      · subst d
        have he : e=1 := other_factor prod (by ring) (by positivity)
        exact swap (square_point ℚ (t:=1) (by simpa using he))
    exact ⟨⟨necessary,fun h => localize (rational h)⟩,⟨fun h => necessary (localize h),rational⟩⟩

  let Over {K : Type} [Field K] (a c : K) : Prop :=
    ∃ u v w : K, (u≠0 ∨ v≠0) ∧ w^2=a*u^4+c*v^4

  let Cover (K : Type) [Field K] [CharZero K] (b : ℤ) (x : ℚ) : Prop :=
    Over (x:K) ((b:K)/(x:K))

  let Everywhere (b : ℤ) (x : ℚ) : Prop :=
    Cover ℝ b x ∧ ∀ (l : ℕ) [Fact l.Prime], Cover ℚ_[l] b x

  have val_neg {l : ℕ} [Fact l.Prime] {u : ℚ_[l]} (un : u≠0) :
      (-u).valuation=u.valuation := by
    have h := Padic.valuation_pow (-1:ℚ_[l]) 2
    norm_num at h
    rw [show -u=(-1)*u by ring,Padic.valuation_mul (by simp) un]
    omega

  have sum_val {l : ℕ} [Fact l.Prime] {u v : ℚ_[l]} (un : u≠0) (vn : v≠0)
      (diff : u.valuation≠v.valuation) :
      (u+v).valuation=u.valuation ∨ (u+v).valuation=v.valuation := by
    have nz : u+v≠0 := by
      intro e
      exact diff ((congrArg Padic.valuation (eq_neg_of_add_eq_zero_left e)).trans (val_neg vn))
    have h := Padic.le_valuation_add nz
    have right := Padic.le_valuation_add (x:=u+v) (y:= -v) (by simpa only [add_neg_cancel_right] using un)
    have left := Padic.le_valuation_add (x:=v+u) (y:= -u) (by simpa only [add_neg_cancel_right] using vn)
    rw [add_neg_cancel_right,val_neg vn] at right
    rw [add_neg_cancel_right,add_comm v u,val_neg un] at left
    omega

  have even_away {b : ℤ} {x : ℚ} (bn : b≠0) (xn : x≠0) (l : ℕ) [Fact l.Prime]
      (away : ¬(l:ℤ)∣b) (pt : Cover ℚ_[l] b x) : ∃ k : ℤ, padicValRat l x = 2*k := by
    let a : ℚ_[l] := x
    let c : ℚ_[l] := (b:ℚ_[l])/a
    have an : a≠0 := by dsimp [a]; exact_mod_cast xn
    have bn' : (b:ℚ_[l])≠0 := by exact_mod_cast bn
    have cn : c≠0 := div_ne_zero bn' an
    have ac : a*c=(b:ℚ_[l]) := by dsimp [c]; field_simp
    have ab := congrArg Padic.valuation ac
    rw [Padic.valuation_mul an cn,Padic.valuation_intCast,padicValInt.eq_zero_of_not_dvd away] at ab
    have ax : a.valuation=padicValRat l x := Padic.valuation_ratCast x
    obtain ⟨u,v,w,nz,eq⟩ := pt
    change w^2=a*u^4+c*v^4 at eq
    by_contra no
    have odd : a.valuation%2=1 := by
      by_contra! ne
      apply no
      refine ⟨a.valuation/2,?_⟩
      omega
    rcases eq_or_ne u 0 with h|hu
    · subst u
      have hv := nz.resolve_left (not_not.mpr rfl)
      simp only [zero_pow (by decide : 4≠0),mul_zero,zero_add] at eq
      have h := congrArg Padic.valuation eq
      rw [Padic.valuation_pow,Padic.valuation_mul cn (pow_ne_zero 4 hv),Padic.valuation_pow] at h
      norm_num at h
      omega
    rcases eq_or_ne v 0 with h|hv
    · subst v
      simp only [zero_pow (by decide : 4≠0),mul_zero,add_zero] at eq
      have h := congrArg Padic.valuation eq
      rw [Padic.valuation_pow,Padic.valuation_mul an (pow_ne_zero 4 hu),Padic.valuation_pow] at h
      norm_num at h
      omega
    have uval := Padic.valuation_mul an (pow_ne_zero 4 hu)
    have vval := Padic.valuation_mul cn (pow_ne_zero 4 hv)
    rw [Padic.valuation_pow] at uval vval
    norm_num at uval vval
    have diff : (a*u^4).valuation≠(c*v^4).valuation := by omega
    have h := sum_val (mul_ne_zero an (pow_ne_zero _ hu)) (mul_ne_zero cn (pow_ne_zero _ hv)) diff
    rw [←eq,Padic.valuation_pow] at h
    norm_num at h
    omega

  have rescale {K : Type} [Field K] (a c t : K) (tn : t≠0) :
      Over (a*t^2) (c/t^2) ↔ Over a c := by
    constructor
    · rintro ⟨u,v,w,h,eq⟩
      refine ⟨t*u,v,t*w,h.imp (mul_ne_zero tn) id,?_⟩
      rw [mul_pow,eq]; field_simp [tn]
    · rintro ⟨u,v,w,h,eq⟩
      refine ⟨u/t,v,w/t,h.imp (fun un => div_ne_zero un tn) id,?_⟩
      rw [div_pow,eq]; field_simp [tn]

  have integral_rep {K : Type} [Field K] [CharZero K] {b d e : ℤ} {x t : ℚ}
      (de : d*e=b) (xt : x=(d:ℚ)*t^2) (xn : x≠0) :
      Cover K b x ↔ HasPoint K d e := by
    have dn : (d:ℚ)≠0 := fun h => xn (by rw [xt,h,zero_mul])
    have tn : t≠0 := fun h => xn (by rw [xt,h]; simp)
    have td : (t:K)≠0 := by exact_mod_cast tn
    have dd : (d:K)≠0 := by exact_mod_cast dn
    have xk : (x:K)=(d:K)*(t:K)^2 := by exact_mod_cast xt
    have bk : (b:K)=(d:K)*(e:K) := by exact_mod_cast de.symm
    change Over (x:K) ((b:K)/(x:K)) ↔ Over (d:K) (e:K)
    rw [xk,bk,show (d:K)*e/(d*t^2)=(e:K)/t^2 by field_simp [dd,td]]
    exact rescale _ _ _ td


  -- The divisor representative argument is adapted from 80RED.
  have squarefree_dvd_of_primes {a m : ℕ} (ha : Squarefree a) (hm : m ≠ 0)
      (h : ∀ p : ℕ, p.Prime → p ∣ a → p ∣ m) : a ∣ m := by
    rw [← Nat.prod_primeFactors_of_squarefree ha]
    refine (Finset.prod_dvd_prod_of_subset _ _ _ fun p hp ↦ ?_).trans (Nat.prod_primeFactors_dvd m)
    rw [Nat.mem_primeFactors] at hp ⊢
    exact ⟨hp.1, h p hp.1 hp.2.1, hm⟩

  have divisor_rep {b : ℤ} (hb0 : b ≠ 0) {x : ℚ} (hx : x ≠ 0)
      (ev : ∀ l : ℕ, l.Prime → ¬(l:ℤ)∣b → ∃ k : ℤ, padicValRat l x=2*k) :
      ∃ d : ℤ, d ∣ b ∧ ∃ q : ℚ, x = d * q ^ 2 := by
    set N : ℤ := x.num * x.den with hN
    have hden : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
    have hxN : (N : ℚ) = x * (x.den : ℚ) ^ 2 := by
      rw [hN]; push_cast
      rw [← Rat.mul_den_eq_num x]; ring
    have hN0 : N ≠ 0 := by
      intro h0
      have : x * (x.den : ℚ) ^ 2 = 0 := by rw [← hxN, h0]; simp
      rcases mul_eq_zero.mp this with h1 | h1
      · exact hx h1
      · exact hden (pow_eq_zero_iff (by norm_num) |>.mp h1)
    obtain ⟨a, c, hac, ha⟩ := Nat.sq_mul_squarefree N.natAbs
    have hc0 : c ≠ 0 := by
      rintro rfl; simp at hac; omega
    have ha0 : a ≠ 0 := by
      rintro rfl; simp at hac; omega
    have hadvd : a ∣ b.natAbs := by
      refine squarefree_dvd_of_primes ha (Int.natAbs_ne_zero.mpr hb0) fun l hl hla ↦ ?_
      by_contra hlb
      have : Fact l.Prime := ⟨hl⟩
      have hlb' : ¬ (l : ℤ) ∣ b := by
        intro hd; exact hlb (Int.natCast_dvd.mp hd)
      obtain ⟨r, hr⟩ := ev l hl hlb'
      have hvN : padicValRat l (N : ℚ) = padicValRat l x + 2 * padicValRat l (x.den : ℚ) := by
        rw [hxN, padicValRat.mul hx (pow_ne_zero 2 hden), padicValRat.pow]; push_cast; ring
      have hvN' : padicValRat l (N : ℚ) = 2 * padicValNat l c + padicValNat l a := by
        have habs : padicValRat l (N : ℚ) = padicValRat l (N.natAbs : ℚ) := by
          rw [padicValRat.of_int, padicValRat.of_nat]; rfl
        rw [habs, ← hac]
        push_cast
        rw [padicValRat.mul (pow_ne_zero 2 (by exact_mod_cast hc0)) (by exact_mod_cast ha0),
          padicValRat.pow, padicValRat.of_nat, padicValRat.of_nat]
        push_cast; ring
      have hva : padicValNat l a = 1 := by
        have := (Nat.squarefree_iff_factorization_le_one ha0).mp ha l
        rw [← Nat.factorization_def a hl] at *
        have hpos : 0 < a.factorization l := (Nat.Prime.dvd_iff_one_le_factorization hl ha0).mp hla
        omega
      omega
    obtain ⟨k, hk⟩ := hadvd
    refine ⟨N.sign * a, ?_, (c : ℚ) / x.den, ?_⟩
    · rcases Int.natAbs_eq b with hb | hb
      · refine ⟨N.sign * k, ?_⟩
        rw [hb, hk]; push_cast
        rcases Int.sign_trichotomy N with hs | hs | hs <;> simp [hs] <;> ring_nf
        · exact absurd (Int.sign_eq_zero_iff_zero.mp hs) hN0
      · refine ⟨-(N.sign * k), ?_⟩
        rw [hb, hk]; push_cast
        rcases Int.sign_trichotomy N with hs | hs | hs <;> simp [hs] <;> ring_nf
        · exact absurd (Int.sign_eq_zero_iff_zero.mp hs) hN0
    · have hNabs : (N : ℚ) = N.sign * ((c : ℚ) ^ 2 * a) := by
        have h1 : (N.natAbs : ℤ) = ((c ^ 2 * a : ℕ) : ℤ) := by rw [hac]
        have h3 : N = N.sign * ((c ^ 2 * a : ℕ) : ℤ) := by rw [← h1]; exact (Int.sign_mul_natAbs N).symm
        conv_lhs => rw [h3]
        push_cast; ring
      rw [div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero 2 hden), ← hxN, hNabs]
      push_cast; ring

  let TwoClasses (x c : ℚ) : Prop := ∃ t : ℚ, x=t^2 ∨ x=c*t^2

  have rational_to_local {K : Type} [Field K] [CharZero K] {b : ℤ} {x : ℚ}
      (h : Cover ℚ b x) : Cover K b x := by
    obtain ⟨u,v,w,nz,eq⟩ := h
    let f := algebraMap ℚ K
    refine ⟨f u,f v,f w,nz.imp (map_ne_zero f).mpr (map_ne_zero f).mpr,?_⟩
    simpa [f] using congrArg f eq

  have everywhere_of_rational {b : ℤ} {x : ℚ} (h : Cover ℚ b x) : Everywhere b x :=
    ⟨rational_to_local h,fun _ _ => rational_to_local h⟩

  have integral_of_everywhere {b : ℤ} {x : ℚ} (bn : b≠0) (xn : x≠0) (h : Everywhere b x) :
      ∃ d e : ℤ, ∃ t : ℚ, d*e=b ∧ x=(d:ℚ)*t^2 := by
    obtain ⟨d,⟨e,hde⟩,t,ht⟩ := divisor_rep bn xn (fun l hl away => by
      letI : Fact l.Prime := ⟨hl⟩
      exact even_away bn xn l away (h.2 l))
    exact ⟨d,e,t,hde.symm,ht⟩

  have complete_test {b : ℤ} {x c : ℚ} (necessary : Everywhere b x → TwoClasses x c)
      (rational : TwoClasses x c → Cover ℚ b x) :
      (Everywhere b x ↔ TwoClasses x c) ∧ (Everywhere b x ↔ Cover ℚ b x) :=
    ⟨⟨necessary,fun h => everywhere_of_rational (rational h)⟩,
     ⟨fun h => rational (necessary h),everywhere_of_rational⟩⟩

  have primary_all {p : ℕ} [hp : Fact p.Prime] (mod : p%4=3) {x : ℚ} (xn : x≠0) :
      (Everywhere (-(p:ℤ)) x ↔ TwoClasses x (-(p:ℚ))) ∧
        (Everywhere (-(p:ℤ)) x ↔ Cover ℚ (-(p:ℤ)) x) := by
    apply complete_test
    · intro h
      have pn : (p:ℤ)≠0 := by exact_mod_cast hp.out.ne_zero
      obtain ⟨d,e,t,de,xt⟩ := integral_of_everywhere (neg_ne_zero.mpr pn) xn h
      have loc := (integral_rep de xt xn).mp (h.2 p)
      obtain a|a := (primary_classes mod de).1.mp loc
      · exact ⟨t,Or.inl (by simpa [a] using xt)⟩
      · exact ⟨t,Or.inr (by simpa [a] using xt)⟩
    · rintro ⟨t,ht|ht⟩
      · have eq : x=(↑(1:ℤ):ℚ)*t^2 := by simpa using ht
        apply (integral_rep (d:=1) (e:= -(p:ℤ)) (by ring) eq xn).mpr
        exact square_point ℚ (t:=1) (by norm_num)
      · have eq : x=(↑(-(p:ℤ)):ℚ)*t^2 := by simpa using ht
        apply (integral_rep (d:= -(p:ℤ)) (e:=1) (by ring) eq xn).mpr
        exact swap (square_point ℚ (t:=1) (by norm_num))

  have dual_all {p : ℕ} [hp : Fact p.Prime] (mod : p%8=3) {x : ℚ} (xn : x≠0) :
      (Everywhere (4*(p:ℤ)) x ↔ TwoClasses x (p:ℚ)) ∧
        (Everywhere (4*(p:ℤ)) x ↔ Cover ℚ (4*(p:ℤ)) x) := by
    apply complete_test
    · intro h
      have bn : 4*(p:ℤ)≠0 := mul_ne_zero (by decide) (by exact_mod_cast hp.out.ne_zero)
      obtain ⟨d,e,t,de,xt⟩ := integral_of_everywhere bn xn h
      have locR := (integral_rep de xt xn).mp h.1
      have loc2 := (integral_rep de xt xn).mp (h.2 2)
      rcases (dual_classes hp.out mod de).1.mp ⟨locR,loc2⟩ with a|a|a|a
      · exact ⟨t,Or.inl (by simpa [a] using xt)⟩
      · refine ⟨2*t,Or.inl ?_⟩; rw [xt,a]; push_cast; ring
      · exact ⟨t,Or.inr (by simpa [a] using xt)⟩
      · refine ⟨2*t,Or.inr ?_⟩; rw [xt,a]; push_cast; ring
    · rintro ⟨t,ht|ht⟩
      · have eq : x=(↑(1:ℤ):ℚ)*t^2 := by simpa using ht
        apply (integral_rep (d:=1) (e:=4*(p:ℤ)) (by ring) eq xn).mpr
        exact square_point ℚ (t:=1) (by norm_num)
      · have eq : x=(↑(p:ℤ):ℚ)*t^2 := by simpa using ht
        apply (integral_rep (d:=(p:ℤ)) (e:=4) (by ring) eq xn).mpr
        exact swap (square_point ℚ (t:=2) (by norm_num))
  exact ⟨primary_all (p:=p) (by omega) non,dual_all (p:=p) mod8 non⟩


/-- The geometric descent bridge for the two rational dual 2-isogenies.
The source on each side is the registered locally trivial cohomology group.
For a class in an isogeny kernel it suffices to produce the standard quartic
parameter and the implication from a global point to triviality of the class. -/
def H1 : Prop := ∀ (p : ℕ) [Fact p.Prime], p%8=3 →
    ∀ v : WeierstrassCurve.VariableChange ℚ,
    let E : WeierstrassCurve.Affine ℚ := v • (⟨0,0,0,-(p:ℚ),0⟩ : WeierstrassCurve.Affine ℚ)
    let F : WeierstrassCurve.Affine ℚ := v • (⟨0,0,0,4*(p:ℚ),0⟩ : WeierstrassCurve.Affine ℚ)
    let point := fun (K : Type) [Field K] [CharZero K] (b : ℤ) (x : ℚ) => ∃ u v w : K, (u≠0 ∨ v≠0) ∧ w^2=(x:K)*u^4+((b:K)/(x:K))*v^4
    let presented (A B : Type) [AddCommGroup A] [AddCommGroup B] (f : A →+ B) (b : ℤ) :=
      ∀ z : A, f z=0 → ∃ x : ℚ, x≠0 ∧ point ℝ b x ∧
        (∀ (l : ℕ) [Fact l.Prime],point ℚ_[l] b x) ∧ (point ℚ b x → z=0)
    ∃ (f : E.tateShafarevich →+ F.tateShafarevich) (g : F.tateShafarevich →+ E.tateShafarevich),
      (∀ z, g (f z)=(2:ℕ) • z) ∧ (∀ z, f (g z)=(2:ℕ) • z) ∧
      presented _ _ f (4*(p:ℤ)) ∧ presented _ _ g (-(p:ℤ))

/-- The no-tower conjecture on rational models outside the two families
under admissible rational changes of Weierstrass variables. -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (∀ (p : ℕ), p.Prime → p%8=3 → ∀ v : WeierstrassCurve.VariableChange ℚ,
      E≠v • (⟨0,0,0,-(p:ℚ),0⟩ : WeierstrassCurve.Affine ℚ) ∧
      E≠v • (⟨0,0,0,4*(p:ℚ),0⟩ : WeierstrassCurve.Affine ℚ)) →
    ¬ ∃ x : ℕ → E.tateShafarevich, x 0≠0 ∧ 2 • x 0=0 ∧ ∀ n,2 • x (n+1)=x n

theorem model_elliptic (b : ℚ) (non : b≠0) :
    (⟨0,0,0,b,0⟩ : WeierstrassCurve.Affine ℚ).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff,isUnit_iff_ne_zero]
  simpa [WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
    WeierstrassCurve.b₆,WeierstrassCurve.b₈,non]

theorem no_powers {A : Type*} [AddCommGroup A] (h : ∀ z:A,(2:ℕ) • z=0 → z=0)
    (n : ℕ) (z : A) : (2^n:ℕ) • z=0 → z=0 := by
  induction n with
  | zero => simpa
  | succ n ih =>
    intro eq
    rw [pow_succ',mul_smul] at eq
    exact ih (h _ eq)

/-- Under the descent bridge, even the full 2-primary subgroups in
these two families are trivial. -/
theorem family_primary (bridge : H1) (p : ℕ) [Fact p.Prime] (mod : p%8=3)
    (v : WeierstrassCurve.VariableChange ℚ) :
    let E : WeierstrassCurve.Affine ℚ := v • (⟨0,0,0,-(p:ℚ),0⟩ : WeierstrassCurve.Affine ℚ)
    let F : WeierstrassCurve.Affine ℚ := v • (⟨0,0,0,4*(p:ℚ),0⟩ : WeierstrassCurve.Affine ℚ)
    (∀ n : ℕ, ∀z : E.tateShafarevich, (2^n:ℕ) • z=0 → z=0) ∧
    (∀ n : ℕ, ∀z : F.tateShafarevich, (2^n:ℕ) • z=0 → z=0) := by
  intro E F
  obtain ⟨f,g,gf,fg,descF,descG⟩ := bridge p mod v
  have fi (z : E.tateShafarevich) (k : f z=0) : z=0 := by
    obtain ⟨x,xn,real,places,trivial⟩ := descF z k
    exact trivial ((quartic_hasse p mod x xn).2.2.mp ⟨real,places⟩)
  have gi (z : F.tateShafarevich) (k : g z=0) : z=0 := by
    obtain ⟨x,xn,real,places,trivial⟩ := descG z k
    exact trivial ((quartic_hasse p mod x xn).1.2.mp ⟨real,places⟩)
  exact ⟨no_powers (fun z k => fi z (gi _ ((gf z).trans k))),
    no_powers (fun z k => gi z (fi _ ((fg z).trans k)))⟩

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1.H2 := by
  intro bridge rest E hE
  classical
  by_cases inside : ∃ (p : ℕ), p.Prime ∧ p%8=3 ∧ ∃ v : WeierstrassCurve.VariableChange ℚ,
      E=v • (⟨0,0,0,-(p:ℚ),0⟩ : WeierstrassCurve.Affine ℚ) ∨
      E=v • (⟨0,0,0,4*(p:ℚ),0⟩ : WeierstrassCurve.Affine ℚ)
  · obtain ⟨p,prime,mod,v,shape⟩ := inside
    letI : Fact p.Prime := ⟨prime⟩
    obtain ⟨one,two⟩ := family_primary bridge p mod v
    rcases shape with eq|eq
    · subst E
      rintro ⟨x,non,tors,_⟩
      exact non (one 1 _ (by simpa using tors))
    · subst E
      rintro ⟨x,non,tors,_⟩
      exact non (two 1 _ (by simpa using tors))
  · apply rest E
    intro p prime mod v
    exact ⟨fun eq => inside ⟨p,prime,mod,v,Or.inl eq⟩,
      fun eq => inside ⟨p,prime,mod,v,Or.inr eq⟩⟩


end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3
