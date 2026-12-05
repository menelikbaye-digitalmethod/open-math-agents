import OMAStatements.S_oeis_a176827

/-!
Complete proof of both A176827 conjectures, with existence and uniqueness.
Credit: 7fff-zip with Codex (gpt-6-astra).

Work locally in the rationals whose denominators are prime to p. If p does
not divide q, pair the logarithm terms indexed by k and pk and apply a proved
formal Dwork integrality criterion. If p divides q, the weighted product
formula supplies powers of q that cancel the logarithm and exponential
denominators. Its sharper form gives the congruence modulo q; the quadratic
term uses symmetry and the low degrees are calculated separately. A finite
prefix induction intersects all these local rings and proves both claims.
The source transformation raises coefficient agreement by one degree, which
also supplies existence and uniqueness independently of arithmetic claims.
-/

open scoped BigOperators PowerSeries
open PowerSeries Finset
noncomputable section
namespace OMA.P_oeis_a176827

def localR (p : ℕ) [hp : Fact p.Prime] : Subring ℚ where
  carrier := {q | ¬ p ∣ q.den}
  zero_mem' := by simpa using hp.out.not_dvd_one
  one_mem' := by simpa using hp.out.not_dvd_one
  add_mem' := by
    intro a b ha hb hab
    exact hp.out.not_dvd_mul ha hb (hab.trans (Rat.add_den_dvd a b))
  mul_mem' := by
    intro a b ha hb hab
    exact hp.out.not_dvd_mul ha hb (hab.trans (Rat.mul_den_dvd a b))
  neg_mem' := by intro a ha; simpa using ha

lemma local_inv_nat (p : ℕ) [hp : Fact p.Prime] {n : ℕ} (hn : ¬p ∣ n) :
    (n:ℚ)⁻¹ ∈ localR p := by
  have hn0 : n ≠ 0 := by rintro rfl; exact hn (dvd_zero p)
  change ¬p ∣ ((n:ℚ)⁻¹).den
  simpa [hn0] using hn

lemma integer_of_local (q : ℚ) (h : ∀ p : ℕ, ∀ hp : p.Prime, q ∈ @localR p ⟨hp⟩) :
    ∃ z : ℤ, q=z := by
  have hd : q.den=1 := by
    by_contra hd
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hd
    exact h p hp hpd
  exact ⟨q.num,(Rat.coe_int_num_of_den_eq_one hd).symm⟩

lemma local_pow_div (p : ℕ) [hp : Fact p.Prime] {q n k : ℕ}
    (hq : p ∣ q) (hn : n ≠ 0) (hk : padicValNat p n ≤ k) :
    (q:ℚ)^k/(n:ℚ) ∈ localR p := by
  obtain ⟨e,u,hu,hnu⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.out.ne_one
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have he : padicValNat p n=e := by
    rw [hnu,padicValNat.mul (pow_ne_zero _ hp.out.ne_zero) hu0,
      padicValNat.prime_pow,padicValNat.eq_zero_of_not_dvd hu,add_zero]
  have hek : e ≤ k := by omega
  obtain ⟨r,hr⟩ := hq
  have eqn : (q:ℚ)^k/(n:ℚ) = (p:ℚ)^(k-e)*(r:ℚ)^k*(u:ℚ)⁻¹ := by
    rw [hr,hnu]
    push_cast
    rw [mul_pow,div_mul_eq_div_mul_one_div,div_eq_mul_inv]
    have hpow : (p:ℚ)^k = (p:ℚ)^(k-e)*(p:ℚ)^e := by
      rw [← pow_add,Nat.sub_add_cancel hek]
    rw [hpow]
    field_simp
  rw [eqn]
  exact (localR p).mul_mem
    ((localR p).mul_mem ((localR p).pow_mem (natCast_mem _ _) _)
      ((localR p).pow_mem (natCast_mem _ _) _)) (local_inv_nat p hu)

lemma local_exp_factor (p : ℕ) [hp : Fact p.Prime] {q r : ℕ} (hq : p ∣ q) :
    (q:ℚ)^(r*(r-1)/2)/(r.factorial:ℚ) ∈ localR p := by
  rcases r with _ | _ | r
  · norm_num
  · norm_num
  · apply local_pow_div p hq (Nat.factorial_ne_zero _)
    change padicValNat p (r+2).factorial ≤ (r+2)*(r+1)/2
    have h := padicValNat_factorial_lt_of_ne_zero p (by omega : r+2 ≠ 0)
    have he : 2*(r+1) ≤ (r+2)*(r+1) := Nat.mul_le_mul_right _ (by omega)
    omega

lemma local_exp_factor_strong (p : ℕ) [hp : Fact p.Prime] {q r : ℕ} (hq : p ∣ q)
    (hr : 3 ≤ r) : (q:ℚ)^(r*(r-1)/2-1)/(r.factorial:ℚ) ∈ localR p := by
  apply local_pow_div p hq (Nat.factorial_ne_zero _)
  have h := padicValNat_factorial_lt_of_ne_zero p (by omega : r ≠ 0)
  have he : r ≤ r*(r-1)/2 := by
    have hprod : 2*r ≤ r*(r-1) := by
      calc 2*r = r*2 := by omega
           _ ≤ r*(r-1) := Nat.mul_le_mul_left r (by omega)
    omega
  omega

section Series
variable {R : Type*} [CommRing R]

lemma constantCoeff_subst_zero {g : PowerSeries R} (hg : constantCoeff g=0) (f : PowerSeries R) :
    constantCoeff (f.subst g)=constantCoeff f := by
  have h := constantCoeff_subst (HasSubst.of_constantCoeff_zero' hg) f
  change constantCoeff (f.subst g) = ∑ᶠ k : ℕ, coeff k f * constantCoeff (g^k) at h
  rw [h,finsum_eq_single _ 0]
  · simp
  · intro k hk
    simp [hg,zero_pow hk]

lemma coeff_pow_vanish {f : PowerSeries R} (hf : constantCoeff f=0) {k n : ℕ} (hn : n<k) :
    coeff n (f^k)=0 := by
  have hd : (X : PowerSeries R)^k ∣ f^k := pow_dvd_pow_of_dvd (X_dvd_iff.mpr hf) k
  exact (X_pow_dvd_iff.mp hd) n hn

end Series

lemma ode_unique (H f g : PowerSeries ℚ) (h0 : constantCoeff f=constantCoeff g)
    (hf : d⁄dX ℚ f=H*f) (hg : d⁄dX ℚ g=H*g) : f=g := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · simpa only [coeff_zero_eq_constantCoeff_apply] using h0
    · have he : coeff n (d⁄dX ℚ f)=coeff n (d⁄dX ℚ g) := by
        rw [hf,hg,coeff_mul,coeff_mul]
        apply Finset.sum_congr rfl
        intro ab hab
        have hs := mem_antidiagonal.mp hab
        rw [ih ab.2 (by omega)]
      rw [coeff_derivative,coeff_derivative] at he
      exact mul_right_cancel₀ (by positivity : (n:ℚ)+1 ≠ 0) he

def exponential (f : PowerSeries ℚ) : PowerSeries ℚ := (exp ℚ).subst f

lemma exponential_constant {f : PowerSeries ℚ} (hf : constantCoeff f=0) :
    constantCoeff (exponential f)=1 := by
  rw [exponential,constantCoeff_subst_zero hf,constantCoeff_exp]

lemma exponential_derivative {f : PowerSeries ℚ} (hf : constantCoeff f=0) :
    d⁄dX ℚ (exponential f)=(d⁄dX ℚ f)*exponential f := by
  rw [exponential,derivative_subst (HasSubst.of_constantCoeff_zero' hf),derivative_exp,mul_comm]

lemma exponential_add {f g : PowerSeries ℚ} (hf : constantCoeff f=0) (hg : constantCoeff g=0) :
    exponential (f+g)=exponential f*exponential g := by
  apply ode_unique (d⁄dX ℚ (f+g))
  · rw [map_mul,exponential_constant hf,exponential_constant hg,
      exponential_constant (by simp [hf,hg]),one_mul]
  · exact exponential_derivative (by simp [hf,hg])
  · rw [Derivation.leibniz,exponential_derivative hf,exponential_derivative hg,map_add]
    simp only [smul_eq_mul]
    ring

lemma exponential_zero : exponential (0 : PowerSeries ℚ)=1 := by
  apply ode_unique 0
  · simpa using exponential_constant (by simp : constantCoeff (0 : PowerSeries ℚ)=0)
  · rw [exponential_derivative (by simp)]; simp
  · simp

lemma exponential_nat_mul {f : PowerSeries ℚ} (hf : constantCoeff f=0) (n : ℕ) :
    exponential (C (n:ℚ)*f)=(exponential f)^n := by
  induction n with
  | zero => simp [exponential_zero]
  | succ n ih =>
    have he : C ((n+1:ℕ):ℚ)*f=C (n:ℚ)*f+f := by simp only [Nat.cast_add,Nat.cast_one,map_add,map_one]; ring
    rw [he,exponential_add (by simp [hf]) hf,ih,pow_succ]

lemma exponential_coeff {f : PowerSeries ℚ} (hf : constantCoeff f=0) (n : ℕ) :
    coeff n (exponential f)=∑ k ∈ range (n+1), (k.factorial:ℚ)⁻¹*coeff n (f^k) := by
  rw [exponential,coeff_subst' (HasSubst.of_constantCoeff_zero' hf)]
  simp only [coeff_exp,smul_eq_mul,Algebra.algebraMap_self,one_div,RingHom.id_apply]
  apply finsum_eq_sum_of_support_subset
  intro k hk
  by_contra hn
  have hz : coeff n (f^k)=0 := coeff_pow_vanish hf (by simpa using hn)
  simp [hz] at hk

section Lifting
variable {R : Type*} [CommRing R]

lemma prime_power_lift {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) {x y : R}
    (hxy : (p:R)^a ∣ x-y) : (p:R)^(a+1) ∣ x^p-y^p := by
  obtain ⟨z,hz⟩ := hxy
  have hx : x=(p:R)^a*z+y := by linear_combination hz
  rw [hx]
  apply hp.dvd_add_pow_sub_pow_of_dvd
  · rw [mul_pow,← pow_mul]
    apply dvd_mul_of_dvd_left
    apply pow_dvd_pow
    have h := Nat.mul_le_mul_left a hp.two_le
    omega
  · rw [← mul_assoc,← pow_succ']
    exact dvd_mul_right _ _

lemma prime_power_iter_lift {p : ℕ} (hp : p.Prime) {x y : R} (hxy : (p:R) ∣ x-y) (r : ℕ) :
    (p:R)^(r+1) ∣ x^(p^r)-y^(p^r) := by
  induction r with
  | zero => simpa using hxy
  | succ r ih =>
    have hh := prime_power_lift hp (by omega : 1 ≤ r+1) ih
    simpa only [pow_succ,pow_mul] using hh

lemma prime_power_general_lift (p : ℕ) [hp : Fact p.Prime] {x y : R}
    (hxy : (p:R) ∣ x-y) {n : ℕ} (hn : n ≠ 0) :
    (p:R)^(padicValNat p n+1) ∣ x^n-y^n := by
  obtain ⟨e,u,hu,hnu⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.out.ne_one
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have he : padicValNat p n=e := by
    rw [hnu,padicValNat.mul (pow_ne_zero _ hp.out.ne_zero) hu0,
      padicValNat.prime_pow,padicValNat.eq_zero_of_not_dvd hu,add_zero]
  rw [he,hnu,pow_mul,pow_mul]
  exact (prime_power_iter_lift hp.out hxy e).trans (sub_dvd_pow_sub_pow _ _ u)

end Lifting

lemma local_nat_unit (p : ℕ) [hp : Fact p.Prime] {n : ℕ} (hn : ¬p ∣ n) :
    IsUnit (n : localR p) := by
  have hn0 : (n:ℚ) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 by rintro rfl; exact hn (dvd_zero p))
  apply isUnit_iff_dvd_one.mpr
  refine ⟨⟨(n:ℚ)⁻¹,local_inv_nat p hn⟩,?_⟩
  apply Subtype.ext
  change (1:ℚ)=(n:ℚ)*(n:ℚ)⁻¹
  field_simp

lemma local_prime_nonunit (p : ℕ) [hp : Fact p.Prime] : (p : localR p) ∈ nonunits (localR p) := by
  intro h
  obtain ⟨v,hv⟩ := h.exists_right_inv
  have he := congrArg (fun x : localR p => (x:ℚ)) hv
  change (p:ℚ)*(v:ℚ)=1 at he
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hv' : (v:ℚ)=(p:ℚ)⁻¹ := by
    apply mul_left_cancel₀ hp0
    rw [he,mul_inv_cancel₀ hp0]
  have hh := v.property
  change ¬p ∣ (v:ℚ).den at hh
  rw [hv',Rat.inv_natCast_den,if_neg hp.out.ne_zero] at hh
  exact hh (dvd_refl p)

abbrev Residue (p : ℕ) [Fact p.Prime] :=
  (localR p) ⧸ (Ideal.span {(p : localR p)} : Ideal (localR p))

instance residueCharP (p : ℕ) [Fact p.Prime] : CharP (Residue p) p :=
  CharP.quotient (localR p) p (local_prime_nonunit p)

lemma residue_frobenius (p : ℕ) [Fact p.Prime] (x : Residue p) : x^p=x := by
  let π : localR p →+* Residue p := Ideal.Quotient.mk _
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  have hy : ((y:ℚ).den : localR p)*y=((y:ℚ).num : localR p) := by
    apply Subtype.ext
    change (((y:ℚ).den:ℚ)*(y:ℚ))=((y:ℚ).num:ℚ)
    have ht := Rat.num_div_den (y:ℚ)
    have hd : (((y:ℚ).den:ℚ)) ≠ 0 := by exact_mod_cast (y:ℚ).den_ne_zero
    have hh := (div_eq_iff hd).mp ht
    linear_combination -hh
  have hmap := congrArg π hy
  simp only [map_mul,map_natCast,map_intCast] at hmap
  have hh := congrArg (fun a : Residue p => a^p) hmap
  have hd : (((y:ℚ).den : Residue p))^p=((y:ℚ).den : Residue p) := by
    simpa only [frobenius_def] using map_natCast (frobenius (Residue p) p) (y:ℚ).den
  have hn : (((y:ℚ).num : Residue p))^p=((y:ℚ).num : Residue p) := by
    simpa only [frobenius_def] using map_intCast (frobenius (Residue p) p) (y:ℚ).num
  rw [mul_pow,hd,hn,← hmap] at hh
  have hu : IsUnit (((y:ℚ).den : Residue p)) := by
    simpa only [map_natCast] using (local_nat_unit p y.property).map π
  obtain ⟨v,hv⟩ := hu.exists_left_inv
  have hcancel := congrArg (fun z => v*z) hh
  simpa only [← mul_assoc,hv,one_mul] using hcancel

def CoefficientsIn (S : Subring ℚ) (f : PowerSeries ℚ) : Prop :=
  ∀ n, coeff n f ∈ S

lemma coefficients_one (S : Subring ℚ) : CoefficientsIn S 1 := by
  intro n
  rw [coeff_one]
  split_ifs <;> simp

lemma coefficients_X (S : Subring ℚ) : CoefficientsIn S X := by
  intro n
  rw [coeff_X]
  split_ifs <;> simp

lemma coefficients_C (S : Subring ℚ) {c : ℚ} (hc : c ∈ S) : CoefficientsIn S (C c) := by
  intro n
  rw [coeff_C]
  split_ifs <;> simp [hc]

lemma coefficients_add {S : Subring ℚ} {f g : PowerSeries ℚ}
    (hf : CoefficientsIn S f) (hg : CoefficientsIn S g) : CoefficientsIn S (f+g) := by
  intro n
  rw [map_add]
  exact S.add_mem (hf n) (hg n)

lemma coefficients_mul {S : Subring ℚ} {f g : PowerSeries ℚ}
    (hf : CoefficientsIn S f) (hg : CoefficientsIn S g) : CoefficientsIn S (f*g) := by
  intro n
  rw [coeff_mul]
  exact S.sum_mem fun ij _ => S.mul_mem (hf ij.1) (hg ij.2)

lemma coefficients_pow {S : Subring ℚ} {f : PowerSeries ℚ}
    (hf : CoefficientsIn S f) (k : ℕ) : CoefficientsIn S (f^k) := by
  induction k with
  | zero => simpa using coefficients_one S
  | succ k ih => simpa [pow_succ] using coefficients_mul ih hf

lemma coefficients_subst {S : Subring ℚ} {f g : PowerSeries ℚ}
    (hf : CoefficientsIn S f) (hg : CoefficientsIn S g) (h0 : constantCoeff g = 0) :
    CoefficientsIn S (f.subst g) := by
  intro n
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' h0)]
  exact finsum_induction (· ∈ S) S.zero_mem (fun _ _ => S.add_mem)
    (fun k => S.mul_mem (hf k) (coefficients_pow hg k n))

def liftSeries (S : Subring ℚ) (f : PowerSeries ℚ) (hf : CoefficientsIn S f) : PowerSeries S :=
  mk fun n => ⟨coeff n f, hf n⟩

lemma map_liftSeries (S : Subring ℚ) (f : PowerSeries ℚ) (hf : CoefficientsIn S f) :
    PowerSeries.map S.subtype (liftSeries S f hf) = f := by
  ext n
  simp [coeff_map, liftSeries]

lemma coefficients_sub {S : Subring ℚ} {f g : PowerSeries ℚ}
    (hf : CoefficientsIn S f) (hg : CoefficientsIn S g) : CoefficientsIn S (f-g) := by
  intro n
  rw [map_sub]
  exact S.sub_mem (hf n) (hg n)

lemma residue_series_frobenius (p : ℕ) [hp : Fact p.Prime] (f : PowerSeries (Residue p)) :
    f^p=PowerSeries.expand p hp.out.ne_zero f := by
  have hh := MvPowerSeries.map_frobenius_expand (R := Residue p) p hp.out.ne_zero (f := f)
  change PowerSeries.map (frobenius (Residue p) p) (PowerSeries.expand p hp.out.ne_zero f)=f^p at hh
  rw [← hh]
  ext n
  simp only [coeff_map,frobenius_def,residue_frobenius]

lemma local_quotient_div_mem (p : ℕ) [hp : Fact p.Prime] (x : localR p)
    (hx : Ideal.Quotient.mk (Ideal.span {(p : localR p)}) x = 0) :
    (x:ℚ)/(p:ℚ) ∈ localR p := by
  have hh := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)
  obtain ⟨r,hr⟩ := hh
  have hrat := congrArg (fun z : localR p => (z:ℚ)) hr
  change (x:ℚ)=(p:ℚ)*(r:ℚ) at hrat
  rw [hrat,mul_div_cancel_left₀ _ (by exact_mod_cast hp.out.ne_zero : (p:ℚ) ≠ 0)]
  exact r.property

lemma local_frobenius_coefficients (p : ℕ) [hp : Fact p.Prime] {f : PowerSeries ℚ}
    (hf : CoefficientsIn (localR p) f) (n : ℕ) :
    (coeff n (f^p)-coeff n (PowerSeries.expand p hp.out.ne_zero f))/(p:ℚ) ∈ localR p := by
  let L := liftSeries (localR p) f hf
  let π : localR p →+* Residue p := Ideal.Quotient.mk _
  let d : localR p := coeff n (L^p)-coeff n (PowerSeries.expand p hp.out.ne_zero L)
  have hd : π d=0 := by
    change π (coeff n (L^p)-coeff n (PowerSeries.expand p hp.out.ne_zero L))=0
    rw [map_sub,← coeff_map,← coeff_map,map_pow,PowerSeries.map_expand,
      residue_series_frobenius,sub_self]
  have hh := local_quotient_div_mem p d hd
  have he : (d:ℚ)=coeff n (f^p)-coeff n (PowerSeries.expand p hp.out.ne_zero f) := by
    change (localR p).subtype d = _
    dsimp only [d]
    rw [map_sub,← coeff_map,← coeff_map,map_pow,PowerSeries.map_expand]
    simp only [L,map_liftSeries]
  rwa [he] at hh

lemma exponential_prime_coeff (p : ℕ) [hp : Fact p.Prime] {f : PowerSeries ℚ}
    (hf : CoefficientsIn (localR p) f) (h0 : constantCoeff f=0) {n : ℕ} (hn : 0<n) :
    coeff n (exponential (C (p:ℚ)*f))/(p:ℚ) ∈ localR p := by
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [exponential_coeff (by simp [h0]),Finset.sum_div]
  apply (localR p).sum_mem
  intro k hk
  rcases k with _ | k
  · simp [coeff_one,ne_of_gt hn]
  · have he : ((k+1).factorial:ℚ)⁻¹*coeff n ((C (p:ℚ)*f)^(k+1))/(p:ℚ) =
        (p:ℚ)^k/((k+1).factorial:ℚ)*coeff n (f^(k+1)) := by
      rw [mul_pow,← map_pow,coeff_C_mul,pow_succ]
      field_simp
    rw [he]
    apply (localR p).mul_mem _ (coefficients_pow hf _ n)
    apply local_pow_div p (dvd_refl p) (Nat.factorial_ne_zero _)
    have hh := padicValNat_factorial_lt_of_ne_zero p (by omega : k+1 ≠ 0)
    omega

lemma exponential_prime_normalized (p : ℕ) [hp : Fact p.Prime] {f : PowerSeries ℚ}
    (hf : CoefficientsIn (localR p) f) (h0 : constantCoeff f=0) :
    ∃ W : PowerSeries ℚ, CoefficientsIn (localR p) W ∧ constantCoeff W=0 ∧
      exponential (C (p:ℚ)*f)=1+C (p:ℚ)*W := by
  let W := C (p:ℚ)⁻¹*(exponential (C (p:ℚ)*f)-1)
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hW0 : constantCoeff W=0 := by
    dsimp only [W]
    rw [map_mul,map_sub,exponential_constant (by simp [h0]),map_one,sub_self,mul_zero]
  refine ⟨W,?_,hW0,?_⟩
  · intro n
    rcases n with _ | n
    · simpa only [coeff_zero_eq_constantCoeff_apply,hW0] using (localR p).zero_mem
    · change coeff (n+1) (C (p:ℚ)⁻¹*(_-1)) ∈ localR p
      rw [coeff_C_mul,map_sub,coeff_one,if_neg (by omega),sub_zero]
      simpa only [div_eq_mul_inv,mul_comm] using exponential_prime_coeff p hf h0 (by omega : 0<n+1)
  · dsimp [W]
    rw [← mul_assoc,← map_mul,mul_inv_cancel₀ hp0,map_one,one_mul]
    ring

lemma coeff_product_first {R : Type*} [CommRing R] {D H : PowerSeries R} {n : ℕ}
    (hD : ∀ i<n,coeff i D=0) : coeff n (D*H)=coeff n D*constantCoeff H := by
  rw [coeff_mul,← coeff_zero_eq_constantCoeff_apply]
  apply Finset.sum_eq_single (n,0)
  · intro ab hab hne
    have hs := mem_antidiagonal.mp hab
    have hi : ab.1<n := by
      by_contra hi
      have he : ab=(n,0) := by ext <;> omega
      exact hne he
    rw [hD _ hi,zero_mul]
  · simp

lemma coeff_pow_leading_change {R : Type*} [CommRing R] {F G : PowerSeries R} {n : ℕ}
    (hF : constantCoeff F=1) (hG : constantCoeff G=1)
    (ha : ∀ i<n, coeff i F=coeff i G) (k : ℕ) :
    coeff n (F^k)-coeff n (G^k)=(k:R)*(coeff n F-coeff n G) := by
  have h := congrArg (coeff n) ((Commute.all F G).mul_geom_sum₂ k)
  rw [coeff_product_first (by intro i hi; simp [ha i hi]),map_sub] at h
  have hc : constantCoeff (∑ i ∈ range k, F^i*G^(k-1-i))=(k:R) := by
    simp [hF,hG]
  rw [hc,map_sub] at h
  linear_combination -h

lemma dwork_integrality (p : ℕ) [hp : Fact p.Prime] {F W : PowerSeries ℚ}
    (h0 : constantCoeff F=1) (hW : CoefficientsIn (localR p) W) (hW0 : constantCoeff W=0)
    (he : F^p=PowerSeries.expand p hp.out.ne_zero F*(1+C (p:ℚ)*W)) :
    CoefficientsIn (localR p) F := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · simpa only [coeff_zero_eq_constantCoeff_apply,h0] using (localR p).one_mem
    · let m := n+1
      let K : PowerSeries ℚ := mk fun i => if i < m then coeff i F else 0
      have hK : CoefficientsIn (localR p) K := by
        intro i
        simp only [K,coeff_mk]
        split_ifs with hi
        · exact ih i hi
        · exact (localR p).zero_mem
      have ha : ∀ i < m,coeff i F=coeff i K := by intro i hi; simp [K,hi]
      have hK0 : constantCoeff K=1 := by
        rw [← coeff_zero_eq_constantCoeff_apply]
        simp [K,m,coeff_zero_eq_constantCoeff_apply,h0]
      have hKm : coeff m K=0 := by simp [K]
      have ht := coeff_pow_leading_change h0 hK0 ha p
      rw [hKm,sub_zero] at ht
      have hx : coeff m (PowerSeries.expand p hp.out.ne_zero F)=
          coeff m (PowerSeries.expand p hp.out.ne_zero K) := by
        rw [coeff_expand,coeff_expand]
        split_ifs
        · exact ha _ (Nat.div_lt_self (by dsimp [m]; omega) hp.out.one_lt)
        · rfl
      have hprod : coeff m (PowerSeries.expand p hp.out.ne_zero F*W) ∈ localR p := by
        rw [coeff_mul]
        apply (localR p).sum_mem
        intro ab hab
        have hs := mem_antidiagonal.mp hab
        by_cases hb : ab.2=0
        · simp [hb,coeff_zero_eq_constantCoeff_apply,hW0]
        · apply (localR p).mul_mem _ (hW _)
          rw [coeff_expand]
          split_ifs
          · exact ih _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by dsimp [m] at hs; omega))
          · exact (localR p).zero_mem
      have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
      have hcoef := congrArg (coeff m) he
      have hring : PowerSeries.expand p hp.out.ne_zero F*(1+C (p:ℚ)*W)=
          PowerSeries.expand p hp.out.ne_zero F+C (p:ℚ)*(PowerSeries.expand p hp.out.ne_zero F*W) := by ring
      rw [hring,map_add,coeff_C_mul,hx] at hcoef
      have hformula : coeff m F=coeff m (PowerSeries.expand p hp.out.ne_zero F*W)-
          (coeff m (K^p)-coeff m (PowerSeries.expand p hp.out.ne_zero K))/(p:ℚ) := by
        field_simp
        linear_combination hcoef-ht
      rw [show n+1=m from rfl,hformula]
      exact (localR p).sub_mem hprod (local_frobenius_coefficients p hK m)

lemma exponential_expand (p : ℕ) (hp : p ≠ 0) {f : PowerSeries ℚ} (hf : constantCoeff f=0) :
    exponential (PowerSeries.expand p hp f)=PowerSeries.expand p hp (exponential f) := by
  exact (PowerSeries.expand_subst p hp (HasSubst.of_constantCoeff_zero' hf) (exp ℚ)).symm

lemma exponential_local_of_dwork (p : ℕ) [hp : Fact p.Prime] {S : PowerSeries ℚ}
    (hS0 : constantCoeff S=0)
    (hD : CoefficientsIn (localR p)
      (C (p:ℚ)⁻¹*(C (p:ℚ)*S-PowerSeries.expand p hp.out.ne_zero S))) :
    CoefficientsIn (localR p) (exponential S) := by
  let D := C (p:ℚ)⁻¹*(C (p:ℚ)*S-PowerSeries.expand p hp.out.ne_zero S)
  have hD0 : constantCoeff D=0 := by simp [D,hS0]
  obtain ⟨W,hW,hW0,hEW⟩ := exponential_prime_normalized p hD hD0
  apply dwork_integrality p (exponential_constant hS0) hW hW0
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hsplit : C (p:ℚ)*S=PowerSeries.expand p hp.out.ne_zero S+C (p:ℚ)*D := by
    dsimp [D]
    rw [← mul_assoc,← map_mul,mul_inv_cancel₀ hp0,map_one,one_mul]
    ring
  rw [← exponential_nat_mul hS0 p,hsplit,
    exponential_add (by simp [hS0]) (by simp [hD0]),exponential_expand p hp.out.ne_zero hS0,hEW]

def sumSeries (L : ℕ → PowerSeries ℚ) : PowerSeries ℚ :=
  mk fun n => ∑ᶠ k : ℕ, coeff n (L k)

lemma sumSeries_coeff (L : ℕ → PowerSeries ℚ)
    (hL : ∀ k n, n<k → coeff n (L k)=0) {n M : ℕ} (hM : n<M) :
    coeff n (sumSeries L)=∑ k ∈ range M, coeff n (L k) := by
  rw [sumSeries,coeff_mk]
  apply finsum_eq_sum_of_support_subset
  intro k hk
  by_contra h
  have hn : n<k := by simp only [Finset.mem_coe,mem_range] at h; omega
  exact hk (hL k n hn)

lemma expand_sumSeries_coeff (p : ℕ) (hp : p ≠ 0) (L : ℕ → PowerSeries ℚ)
    (hL : ∀ k n, n<k → coeff n (L k)=0) (n : ℕ) :
    coeff n (PowerSeries.expand p hp (sumSeries L))=
      ∑ k ∈ range (n+1),coeff n (PowerSeries.expand p hp (L k)) := by
  rw [coeff_expand]
  split_ifs with hd
  · rw [sumSeries_coeff L hL (Nat.lt_succ_of_le (Nat.div_le_self n p))]
    apply Finset.sum_congr rfl
    intro k hk
    rw [coeff_expand,if_pos hd]
  · simp only [coeff_expand,if_neg hd,Finset.sum_const_zero]

lemma sum_blocks (f : ℕ → ℚ) (p N : ℕ) :
    ∑ k ∈ range (N*p),f k=∑ i ∈ range N,∑ r ∈ range p,f (i*p+r) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

lemma sumSeries_dwork (p : ℕ) [hp : Fact p.Prime] (L : ℕ → PowerSeries ℚ)
    (hL : ∀ k n, n<k → coeff n (L k)=0)
    (hunit : ∀ k, ¬p ∣ k → CoefficientsIn (localR p) (L k))
    (hpair : ∀ k, CoefficientsIn (localR p)
      (C (p:ℚ)⁻¹*(C (p:ℚ)*L (p*k)-PowerSeries.expand p hp.out.ne_zero (L k)))) :
    CoefficientsIn (localR p)
      (C (p:ℚ)⁻¹*(C (p:ℚ)*sumSeries L-PowerSeries.expand p hp.out.ne_zero (sumSeries L))) := by
  intro n
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hbound : n<(n+1)*p := by
    have hh := Nat.mul_le_mul_left (n+1) hp.out.one_lt.le
    omega
  rw [coeff_C_mul,map_sub,coeff_C_mul,sumSeries_coeff L hL hbound,
    expand_sumSeries_coeff p hp.out.ne_zero L hL n,sum_blocks,
    Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply (localR p).sum_mem
  intro i hi
  have he : (p:ℚ)⁻¹*((p:ℚ)*(∑ r ∈ range p,coeff n (L (i*p+r)))-
      coeff n (PowerSeries.expand p hp.out.ne_zero (L i))) =
      coeff n (C (p:ℚ)⁻¹*(C (p:ℚ)*L (p*i)-PowerSeries.expand p hp.out.ne_zero (L i)))+
      ∑ r ∈ range (p-1),coeff n (L (i*p+(r+1))) := by
    have hs : (∑ r ∈ range p,coeff n (L (i*p+r))) =
        (∑ r ∈ range (p-1),coeff n (L (i*p+(r+1))))+coeff n (L (i*p)) := by
      simpa only [Nat.sub_add_cancel hp.out.one_lt.le,Nat.add_zero] using
        sum_range_succ' (fun r => coeff n (L (i*p+r))) (p-1)
    rw [hs,coeff_C_mul,map_sub,coeff_C_mul]
    simp only [Nat.mul_comm p i]
    field_simp
    ring
  rw [he]
  apply (localR p).add_mem (hpair i n)
  apply (localR p).sum_mem
  intro r hr
  apply hunit
  have hr' := mem_range.mp hr
  intro hd
  have hrlt : r+1<p := by omega
  have hm := Nat.mod_eq_zero_of_dvd hd
  simp [Nat.add_mod,Nat.mod_eq_of_lt hrlt] at hm

lemma local_series_quotient_dvd (p : ℕ) [Fact p.Prime] (f : PowerSeries (localR p))
    (hf : PowerSeries.map (Ideal.Quotient.mk (Ideal.span {(p : localR p)})) f=0) :
    C (p : localR p) ∣ f := by
  have hh : ∀ n,∃ w : localR p,coeff n f=(p : localR p)*w := by
    intro n
    have he := congrArg (coeff n) hf
    rw [coeff_map,map_zero] at he
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp he)
  choose w hw using hh
  refine ⟨mk w,?_⟩
  ext n
  rw [coeff_C_mul,coeff_mk]
  exact congrArg Subtype.val (hw n)

lemma local_rescale_frobenius (p : ℕ) [hp : Fact p.Prime] (u : localR p)
    (A : PowerSeries (localR p)) (k : ℕ) :
    (p : PowerSeries (localR p)) ∣
      (rescale (u^(p*k)) A)^p-PowerSeries.expand p hp.out.ne_zero (rescale (u^k) A) := by
  let π : localR p →+* Residue p := Ideal.Quotient.mk _
  have hu : π (u^(p*k))=π (u^k) := by
    rw [map_pow,pow_mul,residue_frobenius,map_pow]
  apply local_series_quotient_dvd
  change PowerSeries.map π (_-_) = 0
  rw [map_sub,map_pow,← rescale_map,PowerSeries.map_expand,← rescale_map,
    hu,residue_series_frobenius,sub_self]

lemma local_power_div_normalized (p : ℕ) [hp : Fact p.Prime]
    {x y : PowerSeries (localR p)} (hxy : (p : PowerSeries (localR p)) ∣ x-y)
    {k : ℕ} (hk : k ≠ 0) :
    CoefficientsIn (localR p) (C (((p:ℚ)*(k:ℚ))⁻¹)*
      PowerSeries.map (localR p).subtype (x^k-y^k)) := by
  obtain ⟨V,hV⟩ := prime_power_general_lift p hxy hk
  rw [hV,map_mul,map_pow,map_natCast]
  have he : (p : PowerSeries ℚ)^(padicValNat p k+1) = C ((p:ℚ)^(padicValNat p k+1)) := by simp
  rw [he,← mul_assoc,← map_mul]
  apply coefficients_mul
  · apply coefficients_C
    have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    have hk0 : (k:ℚ) ≠ 0 := by exact_mod_cast hk
    have hrat : ((p:ℚ)*(k:ℚ))⁻¹*(p:ℚ)^(padicValNat p k+1)=
        (p:ℚ)^(padicValNat p k)/(k:ℚ) := by rw [pow_succ]; field_simp
    rw [hrat]
    exact local_pow_div p (dvd_refl p) hk le_rfl
  · intro n
    rw [coeff_map]
    exact Subtype.coe_prop _

def logTerm (V : ℕ → PowerSeries ℚ) (k : ℕ) : PowerSeries ℚ :=
  C (k:ℚ)⁻¹*X^k*(V k)^k

lemma logTerm_zero (V : ℕ → PowerSeries ℚ) : logTerm V 0=0 := by simp [logTerm]

lemma logTerm_vanish (V : ℕ → PowerSeries ℚ) (k n : ℕ) (hn : n<k) : coeff n (logTerm V k)=0 := by
  rw [logTerm,mul_assoc,coeff_C_mul,coeff_X_pow_mul',if_neg (by omega),mul_zero]

lemma rational_pair_identity (p k : ℕ) (hp : p ≠ 0) (f g : PowerSeries ℚ) :
    C (p:ℚ)⁻¹*(C (p:ℚ)*(C ((p*k:ℕ):ℚ)⁻¹*f)-C (k:ℚ)⁻¹*g)=
      C ((p*k:ℕ):ℚ)⁻¹*(f-g) := by
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp
  have hc : C (p:ℚ)⁻¹*C (k:ℚ)⁻¹ = (C ((p*k:ℕ):ℚ)⁻¹ : PowerSeries ℚ) := by
    rw [← map_mul,Nat.cast_mul,mul_inv]
  calc
    _ = (C (p:ℚ)⁻¹*C (p:ℚ))*C ((p*k:ℕ):ℚ)⁻¹*f-(C (p:ℚ)⁻¹*C (k:ℚ)⁻¹)*g := by ring
    _ = _ := by rw [← map_mul,inv_mul_cancel₀ hp0,map_one,one_mul,hc]; ring

lemma logTerm_local (p : ℕ) [Fact p.Prime] (V : ℕ → PowerSeries (localR p))
    {k : ℕ} (hk : ¬p ∣ k) :
    CoefficientsIn (localR p) (logTerm (fun j => PowerSeries.map (localR p).subtype (V j)) k) := by
  apply coefficients_mul
  · exact coefficients_mul (coefficients_C _ (local_inv_nat p hk))
      (coefficients_pow (coefficients_X _) _)
  · apply coefficients_pow
    intro n
    rw [coeff_map]
    exact Subtype.coe_prop _

lemma logTerm_pair (p : ℕ) [hp : Fact p.Prime] (V : ℕ → PowerSeries (localR p))
    (hV : ∀ k, (p : PowerSeries (localR p)) ∣ (V (p*k))^p-PowerSeries.expand p hp.out.ne_zero (V k))
    (k : ℕ) :
    CoefficientsIn (localR p)
      (C (p:ℚ)⁻¹*(C (p:ℚ)*logTerm (fun j => PowerSeries.map (localR p).subtype (V j)) (p*k)-
        PowerSeries.expand p hp.out.ne_zero (logTerm (fun j => PowerSeries.map (localR p).subtype (V j)) k))) := by
  by_cases hk : k=0
  · subst k
    intro n
    simp [logTerm_zero]
  · have hnorm := local_power_div_normalized p (hV k) hk
    have hxp := coefficients_pow (coefficients_X (localR p)) (p*k)
    have hout := coefficients_mul hxp hnorm
    have he :
        C (p:ℚ)⁻¹*(C (p:ℚ)*logTerm (fun j => PowerSeries.map (localR p).subtype (V j)) (p*k)-
          PowerSeries.expand p hp.out.ne_zero (logTerm (fun j => PowerSeries.map (localR p).subtype (V j)) k)) =
        X^(p*k)*(C (((p:ℚ)*(k:ℚ))⁻¹)*PowerSeries.map (localR p).subtype
          (((V (p*k))^p)^k-(PowerSeries.expand p hp.out.ne_zero (V k))^k)) := by
      simp only [logTerm,map_mul,map_pow,PowerSeries.expand_C,PowerSeries.expand_X,
        map_sub,PowerSeries.map_expand]
      rw [← pow_mul]
      simp only [mul_assoc]
      rw [rational_pair_identity p k hp.out.ne_zero]
      push_cast
      ring
    rw [he]
    exact hout

lemma local_exponential_family (p : ℕ) [hp : Fact p.Prime] (u : localR p)
    (A : PowerSeries (localR p)) :
    CoefficientsIn (localR p) (exponential (sumSeries
      (logTerm (fun k => PowerSeries.map (localR p).subtype (rescale (u^k) A))))) := by
  let V := fun k => rescale (u^k) A
  let L := logTerm (fun k => PowerSeries.map (localR p).subtype (V k))
  apply exponential_local_of_dwork p
  · rw [← coeff_zero_eq_constantCoeff_apply,sumSeries_coeff L (logTerm_vanish _) (by omega : 0<1)]
    simp [L,logTerm_zero]
  · exact sumSeries_dwork p L (logTerm_vanish _)
      (fun k hk => logTerm_local p V hk)
      (logTerm_pair p V (fun k => local_rescale_frobenius p u A k))

def transform (q : ℕ) (A : PowerSeries ℚ) : PowerSeries ℚ :=
  exponential (sumSeries (logTerm (fun k => rescale (((q:ℚ)⁻¹)^k) A)))

lemma transform_local_unit (p : ℕ) [hp : Fact p.Prime] {q : ℕ} (hq : ¬p ∣ q)
    {A : PowerSeries ℚ} (hA : CoefficientsIn (localR p) A) :
    CoefficientsIn (localR p) (transform q A) := by
  let u : localR p := ⟨(q:ℚ)⁻¹,local_inv_nat p hq⟩
  have h := local_exponential_family p u (liftSeries (localR p) A hA)
  have he : (fun k => PowerSeries.map (localR p).subtype
      (rescale (u^k) (liftSeries (localR p) A hA))) =
      (fun k => rescale (((q:ℚ)⁻¹)^k) A) := by
    funext k
    rw [← rescale_map,map_liftSeries,map_pow]
    rfl
  rw [he] at h
  exact h

def Weighted (q : ℕ) (S : Subring ℚ) (f : PowerSeries ℚ) : Prop :=
  ∀ n,OMA.S_oeis_a176827.scaledCoeff q n f ∈ S

lemma triangular_succ (n : ℕ) : (n+1).choose 2=n+n.choose 2 := by
  simpa using Nat.choose_succ_succ n 1

lemma triangular_add (i j : ℕ) : (i+j).choose 2=i.choose 2+j.choose 2+i*j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ,triangular_succ,triangular_succ,ih,Nat.mul_succ]
    omega

lemma scaledCoeff_add (q n : ℕ) (f g : PowerSeries ℚ) :
    OMA.S_oeis_a176827.scaledCoeff q n (f+g)=OMA.S_oeis_a176827.scaledCoeff q n f+OMA.S_oeis_a176827.scaledCoeff q n g := by
  simp only [OMA.S_oeis_a176827.scaledCoeff,map_add,mul_add]

lemma scaledCoeff_mul (q n : ℕ) (f g : PowerSeries ℚ) :
    OMA.S_oeis_a176827.scaledCoeff q n (f*g)=∑ ab ∈ antidiagonal n,
      (q:ℚ)^(ab.1*ab.2)*OMA.S_oeis_a176827.scaledCoeff q ab.1 f*OMA.S_oeis_a176827.scaledCoeff q ab.2 g := by
  rw [OMA.S_oeis_a176827.scaledCoeff,coeff_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ab hab
  have hs := mem_antidiagonal.mp hab
  rw [← hs,triangular_add,pow_add,pow_add]
  dsimp only [OMA.S_oeis_a176827.scaledCoeff]
  ring

lemma weighted_one (q : ℕ) (S : Subring ℚ) : Weighted q S 1 := by
  intro n
  rcases n with _ | n <;> simp [OMA.S_oeis_a176827.scaledCoeff,coeff_one]

lemma weighted_mul {q : ℕ} {S : Subring ℚ} {f g : PowerSeries ℚ}
    (hf : Weighted q S f) (hg : Weighted q S g) : Weighted q S (f*g) := by
  intro n
  rw [scaledCoeff_mul]
  exact S.sum_mem fun ab _ => S.mul_mem (S.mul_mem (S.pow_mem (natCast_mem _ _) _) (hf _)) (hg _)

lemma weighted_pow {q : ℕ} {S : Subring ℚ} {f : PowerSeries ℚ} (hf : Weighted q S f) (k : ℕ) :
    Weighted q S (f^k) := by
  induction k with
  | zero => simpa using weighted_one q S
  | succ k ih => simpa [pow_succ] using weighted_mul ih hf

lemma weighted_local_unit (p : ℕ) [hp : Fact p.Prime] {q : ℕ} (hq : ¬p ∣ q)
    {f : PowerSeries ℚ} (hf : Weighted q (localR p) f) : CoefficientsIn (localR p) f := by
  have hq0 : (q:ℚ) ≠ 0 := by
    exact_mod_cast (show q ≠ 0 by rintro rfl; exact hq (dvd_zero p))
  intro n
  have h := (localR p).mul_mem ((localR p).pow_mem (local_inv_nat p hq) (n.choose 2)) (hf n)
  simpa [OMA.S_oeis_a176827.scaledCoeff,← mul_assoc,← mul_pow,hq0] using h

lemma weighted_power_factor {q : ℕ} {S : Subring ℚ} {f : PowerSeries ℚ}
    (hf : Weighted q S f) (h0 : constantCoeff f=0) (r : ℕ) :
    ∀ n, ∃ b : ℚ, b ∈ S ∧ OMA.S_oeis_a176827.scaledCoeff q n (f^r)=(q:ℚ)^(r.choose 2)*b := by
  induction r with
  | zero =>
    intro n
    refine ⟨OMA.S_oeis_a176827.scaledCoeff q n 1,weighted_one q S n,?_⟩
    simp
  | succ r ih =>
    choose b hb he using ih
    intro n
    let c := ∑ ab ∈ antidiagonal n, if r ≤ ab.1 ∧ 1 ≤ ab.2 then
      (q:ℚ)^(ab.1*ab.2-r)*b ab.1*OMA.S_oeis_a176827.scaledCoeff q ab.2 f else 0
    refine ⟨c,?_,?_⟩
    · apply S.sum_mem
      intro ab hab
      split_ifs
      · exact S.mul_mem (S.mul_mem (S.pow_mem (natCast_mem _ _) _) (hb _)) (hf _)
      · exact S.zero_mem
    · rw [pow_succ,scaledCoeff_mul]
      dsimp only [c]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ab hab
      by_cases hc : r ≤ ab.1 ∧ 1 ≤ ab.2
      · rw [if_pos hc,he]
        have hr : r ≤ ab.1*ab.2 := by nlinarith [hc.1,hc.2]
        have hpow : (q:ℚ)^(ab.1*ab.2)*(q:ℚ)^(r.choose 2)=
            (q:ℚ)^((r+1).choose 2)*(q:ℚ)^(ab.1*ab.2-r) := by
          rw [← pow_add,← pow_add]
          congr 1
          rw [triangular_succ]
          omega
        calc
          _ = ((q:ℚ)^(ab.1*ab.2)*(q:ℚ)^(r.choose 2))*b ab.1*OMA.S_oeis_a176827.scaledCoeff q ab.2 f := by ring
          _ = _ := by rw [hpow]; ring
      · rw [if_neg hc,mul_zero]
        by_cases ha : ab.1<r
        · simp [OMA.S_oeis_a176827.scaledCoeff,coeff_pow_vanish h0 ha]
        · have hz : ab.2=0 := by omega
          simp [hz,OMA.S_oeis_a176827.scaledCoeff,coeff_zero_eq_constantCoeff_apply,h0]

lemma weighted_exponential (p : ℕ) [Fact p.Prime] {q : ℕ} (hq : p ∣ q)
    {f : PowerSeries ℚ} (hf : Weighted q (localR p) f) (h0 : constantCoeff f=0) :
    Weighted q (localR p) (exponential f) := by
  intro n
  rw [OMA.S_oeis_a176827.scaledCoeff,exponential_coeff h0,Finset.mul_sum]
  apply (localR p).sum_mem
  intro r hr
  obtain ⟨b,hb,he⟩ := weighted_power_factor hf h0 r n
  have he' : (q:ℚ)^(n.choose 2)*((r.factorial:ℚ)⁻¹*coeff n (f^r))=
      ((q:ℚ)^(r.choose 2)/(r.factorial:ℚ))*b := by
    dsimp only [OMA.S_oeis_a176827.scaledCoeff] at he
    linear_combination (r.factorial:ℚ)⁻¹*he
  rw [he']
  apply (localR p).mul_mem _ hb
  simpa only [Nat.choose_two_right] using local_exp_factor p hq (r := r)

lemma weighted_square_factor {q : ℕ} {S : Subring ℚ} {f : PowerSeries ℚ}
    (hf : Weighted q S f) (h0 : constantCoeff f=0) {n : ℕ} (hn : 3 ≤ n) :
    ∃ b : ℚ, b ∈ S ∧ OMA.S_oeis_a176827.scaledCoeff q n (f^2)=(q:ℚ)^2*b := by
  let b := ∑ ab ∈ antidiagonal n, if 1 ≤ ab.1 ∧ 1 ≤ ab.2 then
    (q:ℚ)^(ab.1*ab.2-2)*OMA.S_oeis_a176827.scaledCoeff q ab.1 f*OMA.S_oeis_a176827.scaledCoeff q ab.2 f else 0
  refine ⟨b,?_,?_⟩
  · apply S.sum_mem
    intro ab hab
    split_ifs
    · exact S.mul_mem (S.mul_mem (S.pow_mem (natCast_mem _ _) _) (hf _)) (hf _)
    · exact S.zero_mem
  · rw [pow_two,scaledCoeff_mul]
    dsimp only [b]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ab hab
    have hs := mem_antidiagonal.mp hab
    by_cases hc : 1 ≤ ab.1 ∧ 1 ≤ ab.2
    · rw [if_pos hc]
      have ht : 2 ≤ ab.1*ab.2 := by
        have hh : 2 ≤ ab.1 ∨ 2 ≤ ab.2 := by omega
        rcases hh with h | h <;> nlinarith [hc.1,hc.2]
      have hpow : (q:ℚ)^(ab.1*ab.2)=(q:ℚ)^2*(q:ℚ)^(ab.1*ab.2-2) := by
        rw [← pow_add,Nat.add_sub_of_le ht]
      rw [hpow]
      ring
    · rw [if_neg hc,mul_zero]
      have hz : ab.1=0 ∨ ab.2=0 := by omega
      rcases hz with hz | hz <;> simp [hz,OMA.S_oeis_a176827.scaledCoeff,coeff_zero_eq_constantCoeff_apply,h0]

lemma scaledCoeff_exponential {q : ℕ} {f : PowerSeries ℚ} (h0 : constantCoeff f=0) (n : ℕ) :
    OMA.S_oeis_a176827.scaledCoeff q n (exponential f)=
      ∑ r ∈ range (n+1),(r.factorial:ℚ)⁻¹*OMA.S_oeis_a176827.scaledCoeff q n (f^r) := by
  rw [OMA.S_oeis_a176827.scaledCoeff,exponential_coeff h0,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  dsimp only [OMA.S_oeis_a176827.scaledCoeff]
  ring

lemma weighted_exponential_congruence (p : ℕ) [Fact p.Prime] {q : ℕ} (hq : p ∣ q) (hqpos : 0<q)
    {f : PowerSeries ℚ} (hf : Weighted q (localR p) f) (h0 : constantCoeff f=0)
    {n : ℕ} (hn : 3 ≤ n) :
    (OMA.S_oeis_a176827.scaledCoeff q n (exponential f)-OMA.S_oeis_a176827.scaledCoeff q n f)/(q:ℚ) ∈ localR p := by
  classical
  have hq0 : (q:ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hqpos
  have h1 : 1 ∈ range (n+1) := by simp; omega
  rw [scaledCoeff_exponential h0,
    ← sum_erase_add (range (n+1)) (fun r => (r.factorial:ℚ)⁻¹*OMA.S_oeis_a176827.scaledCoeff q n (f^r)) h1]
  simp only [Nat.factorial_one,Nat.cast_one,inv_one,pow_one,one_mul,add_sub_cancel_right]
  rw [Finset.sum_div]
  apply (localR p).sum_mem
  intro r hr
  have hr1 := (mem_erase.mp hr).1
  by_cases hr0 : r=0
  · subst r
    simp [OMA.S_oeis_a176827.scaledCoeff,coeff_one,show n ≠ 0 by omega]
  by_cases hr2 : r=2
  · subst r
    obtain ⟨b,hb,he⟩ := weighted_square_factor hf h0 hn
    rw [he]
    have he' : ((2).factorial:ℚ)⁻¹*((q:ℚ)^2*b)/(q:ℚ)=((q:ℚ)/2)*b := by
      norm_num
      field_simp
    rw [he']
    apply (localR p).mul_mem _ hb
    simpa using local_exp_factor p hq (r := 2)
  · have hr3 : 3 ≤ r := by omega
    obtain ⟨b,hb,he⟩ := weighted_power_factor hf h0 r n
    rw [he]
    have hchoose : 1 ≤ r.choose 2 := Nat.succ_le_of_lt (Nat.choose_pos (by omega))
    have hpow : (q:ℚ)^(r.choose 2)=(q:ℚ)^(r.choose 2-1)*(q:ℚ) := by
      rw [← pow_succ,Nat.sub_add_cancel hchoose]
    have he' : (r.factorial:ℚ)⁻¹*((q:ℚ)^(r.choose 2)*b)/(q:ℚ)=
        ((q:ℚ)^(r.choose 2-1)/(r.factorial:ℚ))*b := by
      rw [hpow]
      field_simp
    rw [he']
    apply (localR p).mul_mem _ hb
    simpa only [Nat.choose_two_right] using local_exp_factor_strong p hq hr3

lemma coeff_pow_at_order {R : Type*} [CommRing R] {f : PowerSeries R}
    (h0 : constantCoeff f=0) (k : ℕ) : coeff k (f^k)=(coeff 1 f)^k := by
  obtain ⟨g,hg⟩ := X_dvd_iff.mpr h0
  have hc : coeff 1 f=constantCoeff g := by
    rw [hg,show 1=0+1 from rfl,coeff_succ_X_mul,coeff_zero_eq_constantCoeff_apply]
  rw [hc,hg,mul_pow]
  have he := coeff_X_pow_mul (g^k) k 0
  simpa only [zero_add,coeff_zero_eq_constantCoeff_apply,map_pow] using he

lemma exponential_coeff_two {f : PowerSeries ℚ} (h0 : constantCoeff f=0) :
    coeff 2 (exponential f)=coeff 2 f+(coeff 1 f)^2/2 := by
  rw [exponential_coeff h0]
  norm_num [Finset.sum_range_succ,coeff_one,coeff_pow_at_order h0]
  ring

lemma scaled_exponential_coeff_two (q : ℕ) {f : PowerSeries ℚ} (h0 : constantCoeff f=0) :
    OMA.S_oeis_a176827.scaledCoeff q 2 (exponential f)=OMA.S_oeis_a176827.scaledCoeff q 2 f+(q:ℚ)/2*(coeff 1 f)^2 := by
  simp only [OMA.S_oeis_a176827.scaledCoeff,exponential_coeff_two h0]
  norm_num
  ring

lemma local_log_factor (p : ℕ) [Fact p.Prime] {q : ℕ} (hq : p ∣ q) (k : ℕ) :
    (q:ℚ)^(k.choose 2)/(k:ℚ) ∈ localR p := by
  rcases k with _ | k
  · simp
  · have h := (localR p).mul_mem (local_exp_factor p hq (r := k+1)) (natCast_mem (localR p) k.factorial)
    have he : (q:ℚ)^((k+1)*(k+1-1)/2)/((k+1).factorial:ℚ)*(k.factorial:ℚ)=
        (q:ℚ)^((k+1).choose 2)/((k+1:ℕ):ℚ) := by
      rw [Nat.choose_two_right,Nat.factorial_succ,Nat.cast_mul]
      field_simp
    rwa [he] at h

lemma local_log_factor_strong (p : ℕ) [Fact p.Prime] {q k : ℕ} (hq : p ∣ q) (hk : 3 ≤ k) :
    (q:ℚ)^(k.choose 2-1)/(k:ℚ) ∈ localR p := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have h := (localR p).mul_mem (local_exp_factor_strong p hq hk) (natCast_mem (localR p) r.factorial)
  have he : (q:ℚ)^((r+1)*(r+1-1)/2-1)/((r+1).factorial:ℚ)*(r.factorial:ℚ)=
      (q:ℚ)^((r+1).choose 2-1)/((r+1:ℕ):ℚ) := by
    rw [Nat.choose_two_right,Nat.factorial_succ,Nat.cast_mul]
    field_simp
  rwa [he] at h

lemma scaled_logTerm {q : ℕ} (hq : 0<q) (A : PowerSeries ℚ) (k m : ℕ) :
    OMA.S_oeis_a176827.scaledCoeff q (m+k) (logTerm (fun j => rescale (((q:ℚ)⁻¹)^j) A) k)=
      (q:ℚ)^(k.choose 2)/(k:ℚ)*OMA.S_oeis_a176827.scaledCoeff q m (A^k) := by
  have hq0 : (q:ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hq
  rw [OMA.S_oeis_a176827.scaledCoeff,logTerm,mul_assoc,coeff_C_mul,coeff_X_pow_mul,← map_pow,coeff_rescale,
    triangular_add,pow_add,pow_add]
  dsimp only [OMA.S_oeis_a176827.scaledCoeff]
  simp only [← pow_mul,inv_pow,Nat.mul_comm k m]
  field_simp

lemma scaled_sumSeries (q n : ℕ) (L : ℕ → PowerSeries ℚ)
    (hL : ∀ k n,n<k → coeff n (L k)=0) :
    OMA.S_oeis_a176827.scaledCoeff q n (sumSeries L)=∑ k ∈ range (n+1),OMA.S_oeis_a176827.scaledCoeff q n (L k) := by
  rw [OMA.S_oeis_a176827.scaledCoeff,sumSeries_coeff L hL (by omega : n<n+1),Finset.mul_sum]
  rfl

lemma weighted_logarithm (p : ℕ) [Fact p.Prime] {q : ℕ} (hq : p ∣ q) (hqpos : 0<q)
    {A : PowerSeries ℚ} (hA : Weighted q (localR p) A) :
    Weighted q (localR p) (sumSeries (logTerm (fun k => rescale (((q:ℚ)⁻¹)^k) A))) := by
  intro n
  rw [scaled_sumSeries q n _ (logTerm_vanish _)]
  apply (localR p).sum_mem
  intro k hk
  have hkn : k ≤ n := by simpa using hk
  have he : n=(n-k)+k := (Nat.sub_add_cancel hkn).symm
  rw [he,scaled_logTerm hqpos]
  exact (localR p).mul_mem (local_log_factor p hq k) (weighted_pow hA k (n-k))

lemma weighted_C {q : ℕ} {S : Subring ℚ} {a : ℚ} (ha : a ∈ S) : Weighted q S (C a) := by
  intro n
  rcases n with _ | n <;> simp [OMA.S_oeis_a176827.scaledCoeff,coeff_C,ha]

lemma weighted_sub {q : ℕ} {S : Subring ℚ} {f g : PowerSeries ℚ}
    (hf : Weighted q S f) (hg : Weighted q S g) : Weighted q S (f-g) := by
  intro n
  have he : OMA.S_oeis_a176827.scaledCoeff q n (f-g)=OMA.S_oeis_a176827.scaledCoeff q n f-OMA.S_oeis_a176827.scaledCoeff q n g := by
    simp only [OMA.S_oeis_a176827.scaledCoeff,map_sub,mul_sub]
  rw [he]
  exact S.sub_mem (hf n) (hg n)

lemma weighted_square_half (p : ℕ) [Fact p.Prime] {q : ℕ} (hq : p ∣ q)
    {A : PowerSeries ℚ} (hA : Weighted q (localR p) A) {n : ℕ} (hn : 0<n) :
    OMA.S_oeis_a176827.scaledCoeff q n (A^2)/2 ∈ localR p := by
  let c := constantCoeff A
  let f := A-C c
  have hc : c ∈ localR p := by simpa [c,OMA.S_oeis_a176827.scaledCoeff,coeff_zero_eq_constantCoeff_apply] using hA 0
  have hf : Weighted q (localR p) f := weighted_sub hA (weighted_C hc)
  have hf0 : constantCoeff f=0 := by simp [f,c]
  obtain ⟨b,hb,he⟩ := weighted_power_factor hf hf0 2 n
  norm_num at he
  have hId : A^2=C (c^2)+C (2*c)*f+f^2 := by
    dsimp [f]
    simp only [map_mul,map_pow,map_ofNat]
    ring
  have hcoef := congrArg (coeff n) hId
  have hcf : coeff n f=coeff n A := by simp [f,coeff_C,ne_of_gt hn]
  rw [map_add,map_add,coeff_C,if_neg (ne_of_gt hn),zero_add,coeff_C_mul,hcf] at hcoef
  have hformula : OMA.S_oeis_a176827.scaledCoeff q n (A^2)/2=c*OMA.S_oeis_a176827.scaledCoeff q n A+((q:ℚ)/2)*b := by
    dsimp only [OMA.S_oeis_a176827.scaledCoeff] at he ⊢
    linear_combination ((q:ℚ)^(n.choose 2)/2)*hcoef+he/2
  rw [hformula]
  apply (localR p).add_mem ((localR p).mul_mem hc (hA n))
  apply (localR p).mul_mem _ hb
  simpa using local_exp_factor p hq (r := 2)

lemma weighted_logarithm_congruence (p : ℕ) [Fact p.Prime] {q : ℕ} (hq : p ∣ q)
    (hqpos : 0<q) {A : PowerSeries ℚ} (hA : Weighted q (localR p) A)
    {n : ℕ} (hn : 3 ≤ n) :
    (OMA.S_oeis_a176827.scaledCoeff q n (sumSeries (logTerm (fun k => rescale (((q:ℚ)⁻¹)^k) A)))-
      OMA.S_oeis_a176827.scaledCoeff q (n-1) A)/(q:ℚ) ∈ localR p := by
  classical
  have hq0 : (q:ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hqpos
  let L := logTerm (fun k => rescale (((q:ℚ)⁻¹)^k) A)
  have h1 : 1 ∈ range (n+1) := by simp; omega
  have hc1 : OMA.S_oeis_a176827.scaledCoeff q n (L 1)=OMA.S_oeis_a176827.scaledCoeff q (n-1) A := by
    have he : n=(n-1)+1 := by omega
    rw [he,scaled_logTerm hqpos]
    simp
  change (OMA.S_oeis_a176827.scaledCoeff q n (sumSeries L)-OMA.S_oeis_a176827.scaledCoeff q (n-1) A)/(q:ℚ) ∈ localR p
  rw [scaled_sumSeries q n L (logTerm_vanish _),
    ← sum_erase_add (range (n+1)) (fun k => OMA.S_oeis_a176827.scaledCoeff q n (L k)) h1,
    hc1,add_sub_cancel_right,Finset.sum_div]
  apply (localR p).sum_mem
  intro k hk
  have hk1 := (mem_erase.mp hk).1
  have hkn : k ≤ n := by simpa using (mem_erase.mp hk).2
  by_cases hk0 : k=0
  · subst k
    simp [L,logTerm_zero,OMA.S_oeis_a176827.scaledCoeff]
  have he : n=(n-k)+k := (Nat.sub_add_cancel hkn).symm
  rw [he,scaled_logTerm hqpos]
  by_cases hk2 : k=2
  · subst k
    norm_num
    have he' : (q:ℚ)/2*OMA.S_oeis_a176827.scaledCoeff q (n-2) (A^2)/(q:ℚ)=
        OMA.S_oeis_a176827.scaledCoeff q (n-2) (A^2)/2 := by field_simp
    rw [he']
    exact weighted_square_half p hq hA (by omega)
  · have hk3 : 3 ≤ k := by omega
    have hc : 1 ≤ k.choose 2 := Nat.succ_le_of_lt (Nat.choose_pos (by omega))
    have hp : (q:ℚ)^(k.choose 2)=(q:ℚ)^(k.choose 2-1)*(q:ℚ) := by
      rw [← pow_succ,Nat.sub_add_cancel hc]
    have he' : ((q:ℚ)^(k.choose 2)/(k:ℚ)*OMA.S_oeis_a176827.scaledCoeff q (n-k) (A^k))/(q:ℚ)=
        ((q:ℚ)^(k.choose 2-1)/(k:ℚ))*OMA.S_oeis_a176827.scaledCoeff q (n-k) (A^k) := by
      rw [hp]
      field_simp
    rw [he']
    exact (localR p).mul_mem (local_log_factor_strong p hq hk3) (weighted_pow hA k (n-k))

lemma logarithm_constant (q : ℕ) (A : PowerSeries ℚ) :
    constantCoeff (sumSeries (logTerm (fun k => rescale (((q:ℚ)⁻¹)^k) A)))=0 := by
  rw [← coeff_zero_eq_constantCoeff_apply,
    sumSeries_coeff _ (logTerm_vanish _) (by omega : 0<1)]
  simp [logTerm_zero]

lemma logarithm_coeff_one (q : ℕ) (A : PowerSeries ℚ) :
    coeff 1 (sumSeries (logTerm (fun k => rescale (((q:ℚ)⁻¹)^k) A)))=constantCoeff A := by
  rw [sumSeries_coeff _ (logTerm_vanish _) (by omega : 1<2)]
  norm_num [Finset.sum_range_succ,logTerm,mul_assoc,coeff_C_mul,coeff_succ_X_mul,
    coeff_zero_eq_constantCoeff_apply]

lemma scaled_logarithm_two {q : ℕ} (hq : 0<q) (A : PowerSeries ℚ) :
    OMA.S_oeis_a176827.scaledCoeff q 2 (sumSeries (logTerm (fun k => rescale (((q:ℚ)⁻¹)^k) A)))=
      coeff 1 A+(q:ℚ)/2*(constantCoeff A)^2 := by
  rw [scaled_sumSeries _ _ _ (logTerm_vanish _)]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  rw [show 2=1+1 from rfl,scaled_logTerm hq,show 1+1=0+2 from rfl,scaled_logTerm hq]
  simp [OMA.S_oeis_a176827.scaledCoeff,logTerm_zero,coeff_zero_eq_constantCoeff_apply]

lemma transform_constant (q : ℕ) (A : PowerSeries ℚ) : constantCoeff (transform q A)=1 :=
  exponential_constant (logarithm_constant q A)

lemma transform_coeff_one (q : ℕ) (A : PowerSeries ℚ) : coeff 1 (transform q A)=constantCoeff A := by
  rw [transform,exponential_coeff (logarithm_constant q A)]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one,
    Nat.factorial_zero,Nat.factorial_one,Nat.cast_one,inv_one,one_mul,coeff_one,
    show (1:ℕ) ≠ 0 by omega,if_false,zero_add]
  exact logarithm_coeff_one q A

lemma scaled_transform_two {q : ℕ} (hq : 0<q) (A : PowerSeries ℚ) :
    OMA.S_oeis_a176827.scaledCoeff q 2 (transform q A)=coeff 1 A+(q:ℚ)*(constantCoeff A)^2 := by
  rw [transform,scaled_exponential_coeff_two q (logarithm_constant q A),
    scaled_logarithm_two hq,logarithm_coeff_one]
  ring

lemma weighted_transform_congruence (p : ℕ) [Fact p.Prime] {q : ℕ} (hq : p ∣ q)
    (hqpos : 0<q) {A : PowerSeries ℚ} (hA : Weighted q (localR p) A)
    {n : ℕ} (hn : 0<n) :
    (OMA.S_oeis_a176827.scaledCoeff q n (transform q A)-OMA.S_oeis_a176827.scaledCoeff q (n-1) A)/(q:ℚ) ∈ localR p := by
  have hq0 : (q:ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hqpos
  by_cases hn1 : n=1
  · subst n
    simp [OMA.S_oeis_a176827.scaledCoeff,transform_coeff_one,coeff_zero_eq_constantCoeff_apply]
  by_cases hn2 : n=2
  · subst n
    rw [scaled_transform_two hqpos]
    have he : (coeff 1 A+(q:ℚ)*(constantCoeff A)^2-OMA.S_oeis_a176827.scaledCoeff q (2-1) A)/(q:ℚ)=
        (constantCoeff A)^2 := by simp [OMA.S_oeis_a176827.scaledCoeff]; field_simp
    rw [he]
    apply (localR p).pow_mem
    simpa [OMA.S_oeis_a176827.scaledCoeff,coeff_zero_eq_constantCoeff_apply] using hA 0
  · have hn3 : 3 ≤ n := by omega
    have h1 := weighted_exponential_congruence p hq hqpos
      (weighted_logarithm p hq hqpos hA) (logarithm_constant q A) hn3
    have h2 := weighted_logarithm_congruence p hq hqpos hA hn3
    have he := (localR p).add_mem h1 h2
    convert he using 1; dsimp only [transform]; ring

def Agree (n : ℕ) (f g : PowerSeries ℚ) : Prop := ∀ k < n, coeff k f = coeff k g

lemma agree_iff_dvd (n : ℕ) (f g : PowerSeries ℚ) :
    Agree n f g ↔ (X : PowerSeries ℚ)^n ∣ f-g := by
  simp only [Agree, X_pow_dvd_iff, map_sub, sub_eq_zero]

lemma Agree.refl (n : ℕ) (f : PowerSeries ℚ) : Agree n f f := by intro k _; rfl

lemma Agree.symm {n : ℕ} {f g : PowerSeries ℚ} (h : Agree n f g) : Agree n g f := by
  intro k hk
  exact (h k hk).symm

lemma Agree.trans {n : ℕ} {f g h : PowerSeries ℚ} (hfg : Agree n f g) (hgh : Agree n g h) :
    Agree n f h := by intro k hk; exact (hfg k hk).trans (hgh k hk)

lemma Agree.mono {n m : ℕ} {f g : PowerSeries ℚ} (h : Agree n f g) (hm : m ≤ n) :
    Agree m f g := by intro k hk; exact h k (lt_of_lt_of_le hk hm)

lemma Agree.add {n : ℕ} {f g u v : PowerSeries ℚ} (hfg : Agree n f g) (huv : Agree n u v) :
    Agree n (f+u) (g+v) := by intro k hk; simp [hfg k hk, huv k hk]

lemma Agree.sub {n : ℕ} {f g u v : PowerSeries ℚ} (hfg : Agree n f g) (huv : Agree n u v) :
    Agree n (f-u) (g-v) := by intro k hk; simp [hfg k hk, huv k hk]

lemma Agree.mul {n : ℕ} {f g u v : PowerSeries ℚ} (hfg : Agree n f g) (huv : Agree n u v) :
    Agree n (f*u) (g*v) := by
  intro k hk
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  have hij' := mem_antidiagonal.mp hij
  rw [hfg ij.1 (by omega), huv ij.2 (by omega)]

lemma Agree.pow {n : ℕ} {f g : PowerSeries ℚ} (h : Agree n f g) (r : ℕ) :
    Agree n (f^r) (g^r) := by
  apply (agree_iff_dvd _ _ _).mpr
  exact ((agree_iff_dvd _ _ _).mp h).trans (sub_dvd_pow_sub_pow f g r)

lemma Agree.subst_right {n : ℕ} {g h : PowerSeries ℚ} (he : Agree n g h)
    (hg : constantCoeff g = 0) (hh : constantCoeff h = 0) (f : PowerSeries ℚ) :
    Agree n (f.subst g) (f.subst h) := by
  intro k hk
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hg),
    coeff_subst' (HasSubst.of_constantCoeff_zero' hh)]
  apply finsum_congr
  intro r
  rw [he.pow r k hk]

lemma Agree.rescale {n : ℕ} {f g : PowerSeries ℚ} (h : Agree n f g) (a : ℚ) :
    Agree n (rescale a f) (rescale a g) := by
  intro k hk
  simp only [coeff_rescale,h k hk]

lemma logarithm_contract (q : ℕ) {n : ℕ} {A B : PowerSeries ℚ} (h : Agree n A B) :
    Agree (n+1) (sumSeries (logTerm (fun k => rescale (((q:ℚ)⁻¹)^k) A)))
      (sumSeries (logTerm (fun k => rescale (((q:ℚ)⁻¹)^k) B))) := by
  intro j hj
  rw [sumSeries_coeff _ (logTerm_vanish _) (by omega : j<j+1),
    sumSeries_coeff _ (logTerm_vanish _) (by omega : j<j+1)]
  apply Finset.sum_congr rfl
  intro k hk
  have hkj : k ≤ j := by simpa using hk
  by_cases hk0 : k=0
  · subst k
    simp [logTerm_zero]
  · have he := ((h.rescale (((q:ℚ)⁻¹)^k)).pow k) (j-k) (by omega)
    simpa only [logTerm,mul_assoc,coeff_C_mul,coeff_X_pow_mul',if_pos hkj] using
      congrArg (fun z : ℚ => (k:ℚ)⁻¹*z) he

lemma transform_contract (q : ℕ) {n : ℕ} {A B : PowerSeries ℚ} (h : Agree n A B) :
    Agree (n+1) (transform q A) (transform q B) :=
  (logarithm_contract q h).subst_right (logarithm_constant q A) (logarithm_constant q B) (exp ℚ)

def iterate (q : ℕ) : ℕ → PowerSeries ℚ
  | 0 => 0
  | n+1 => transform q (iterate q n)

def sequence (q : ℕ) : PowerSeries ℚ := mk fun n => coeff n (iterate q (n+1))

lemma iterate_step (q n : ℕ) : Agree n (iterate q (n+1)) (iterate q n) := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih => exact transform_contract q ih

lemma iterate_agree (q : ℕ) {n m : ℕ} (h : n ≤ m) : Agree n (iterate q m) (iterate q n) := by
  induction m,h using Nat.le_induction with
  | base => exact Agree.refl _ _
  | succ m hm ih => exact ((iterate_step q m).mono hm).trans ih

lemma sequence_agree (q n : ℕ) : Agree n (sequence q) (iterate q n) := by
  intro k hk
  rw [sequence,coeff_mk]
  exact (iterate_agree q (by omega : k+1 ≤ n) k (by omega)).symm

lemma sequence_fixed (q : ℕ) : sequence q=transform q (sequence q) := by
  ext n
  have h := transform_contract q (sequence_agree q n) n (by omega)
  simpa only [sequence,coeff_mk,iterate] using h.symm

lemma fixed_unique (q : ℕ) {F : PowerSeries ℚ} (hF : F=transform q F) : F=sequence q := by
  have h : ∀ n,Agree n F (iterate q n) := by
    intro n
    induction n with
    | zero => intro k hk; omega
    | succ n ih => simpa only [← hF,iterate] using transform_contract q ih
  ext n
  rw [sequence,coeff_mk]
  exact h (n+1) n (by omega)

lemma fixed_integral_congruent {q : ℕ} (hq : 0<q) {F : PowerSeries ℚ}
    (hF : F=transform q F) : ∀ n, ∃ z : ℤ, OMA.S_oeis_a176827.scaledCoeff q n F=1+(q:ℚ)*z := by
  have hq0 : (q:ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hq
  have hF0 : constantCoeff F=1 := by
    simpa only [transform_constant] using congrArg constantCoeff hF
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn0 : n=0
    · subst n
      exact ⟨0,by simp [OMA.S_oeis_a176827.scaledCoeff,coeff_zero_eq_constantCoeff_apply,hF0]⟩
    have hn : 0<n := Nat.pos_of_ne_zero hn0
    let A : PowerSeries ℚ := mk fun k => if k < n then coeff k F else 0
    have hAg : Agree n A F := by intro k hk; simp [A,hk]
    have hscaled (k : ℕ) (hk : k<n) : OMA.S_oeis_a176827.scaledCoeff q k A=OMA.S_oeis_a176827.scaledCoeff q k F := by
      simp only [OMA.S_oeis_a176827.scaledCoeff,hAg k hk]
    have htrans : OMA.S_oeis_a176827.scaledCoeff q n (transform q A)=OMA.S_oeis_a176827.scaledCoeff q n F := by
      have hc := (transform_contract q hAg n (by omega)).trans (congrArg (coeff n) hF).symm
      simp only [OMA.S_oeis_a176827.scaledCoeff,hc]
    have hlocal : ∀ p : ℕ, ∀ hp : p.Prime,
        (OMA.S_oeis_a176827.scaledCoeff q n F-1)/(q:ℚ) ∈ @localR p ⟨hp⟩ := by
      intro p hp
      haveI : Fact p.Prime := ⟨hp⟩
      have hA : Weighted q (localR p) A := by
        intro k
        by_cases hk : k<n
        · rw [hscaled k hk]
          obtain ⟨z,hz⟩ := ih k hk
          rw [hz]
          exact (localR p).add_mem (localR p).one_mem
            ((localR p).mul_mem (natCast_mem _ _) (intCast_mem _ _))
        · simp [OMA.S_oeis_a176827.scaledCoeff,A,hk]
      by_cases hpq : p ∣ q
      · have hs := weighted_transform_congruence p hpq hq hA hn
        rw [htrans,hscaled (n-1) (by omega)] at hs
        obtain ⟨z,hz⟩ := ih (n-1) (by omega)
        have hz' : (OMA.S_oeis_a176827.scaledCoeff q (n-1) F-1)/(q:ℚ)=(z:ℚ) := by rw [hz]; field_simp; ring
        have hh := (localR p).add_mem hs (show (z:ℚ) ∈ localR p from intCast_mem _ _)
        rw [← hz'] at hh
        convert hh using 1 <;> ring
      · have hc := transform_local_unit p hpq (weighted_local_unit p hpq hA) n
        have hs : OMA.S_oeis_a176827.scaledCoeff q n (transform q A) ∈ localR p :=
          (localR p).mul_mem ((localR p).pow_mem (natCast_mem _ _) _) hc
        rw [htrans] at hs
        simpa only [div_eq_mul_inv] using
          (localR p).mul_mem ((localR p).sub_mem hs (localR p).one_mem) (local_inv_nat p hpq)
    obtain ⟨z,hz⟩ := integer_of_local ((OMA.S_oeis_a176827.scaledCoeff q n F-1)/(q:ℚ)) hlocal
    refine ⟨z,?_⟩
    have he := (div_eq_iff hq0).mp hz
    linear_combination he

theorem complete_solution {q : ℕ} (hq : 0<q) :
    (∃! F : PowerSeries ℚ, F=transform q F) ∧
    ∀ F : PowerSeries ℚ, F=transform q F →
      ∀ n, ∃ a : ℤ, OMA.S_oeis_a176827.scaledCoeff q n F=(a:ℚ) ∧ (q:ℤ) ∣ a-1 := by
  constructor
  · exact ⟨sequence q,sequence_fixed q,fun F hF => fixed_unique q hF⟩
  · intro F hF n
    obtain ⟨z,hz⟩ := fixed_integral_congruent hq hF n
    refine ⟨1+(q:ℤ)*z,?_,?_⟩
    · simpa using hz
    · exact ⟨z,by ring⟩

lemma sourceExponent_eq (q : ℕ) (F : PowerSeries ℚ) :
    OMA.S_oeis_a176827.sourceExponent q F=
      sumSeries (logTerm (fun k => rescale (((q:ℚ)⁻¹)^k) F)) := by
  ext n
  rw [OMA.S_oeis_a176827.sourceExponent,coeff_mk,
    sumSeries_coeff _ (logTerm_vanish _) (by omega : n<n+1)]
  rfl

lemma sourceEquation_iff (q : ℕ) (F : PowerSeries ℚ) :
    OMA.S_oeis_a176827.SourceEquation q F ↔ F=transform q F := by
  rw [OMA.S_oeis_a176827.SourceEquation,sourceExponent_eq]
  rfl

end OMA.P_oeis_a176827

theorem OMA.solution : type_of% @OMA.S_oeis_a176827.main := by
  intro q hq
  simpa only [OMA.P_oeis_a176827.sourceEquation_iff] using
    OMA.P_oeis_a176827.complete_solution hq
