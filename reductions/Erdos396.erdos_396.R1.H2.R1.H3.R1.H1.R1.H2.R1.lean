import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1

/-!
The aligned propagation step for Erdős 396.

Antal Balog and Trevor Wooley's cyclotomic construction supplies an infinite
polynomial family of simultaneously aligned windows for every digit threshold.
At a prime dividing a shift, but not its root index, the whole primary factor
lies in a single cyclotomic value. This bounds the multiplicity by a fraction
of the number of available digits. Upper-half digits above the units place of
the common endpoint then give distinct Kummer carries at the relevant shift.

The prime-power estimate and the construction are proved below. The remaining
selection problem asks for enough upper-half digits simultaneously in the
prime bases that divide this window.

Mathematical sources include Antal Balog and Trevor D. Wooley, On strings of
consecutive integers with no large prime factors, and Ernst Eduard Kummer's
carry criterion. The cyclotomic order argument uses Riccardo Brasca's
Apache-2.0 Mathlib development on primes congruent to one.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R1

namespace Cyclotomic
open Finset Polynomial

/-- A prime outside the exponent occurs in exactly one evaluated cyclotomic factor,
so that factor contains the entire primary part of the product. -/
theorem primary_cyclotomic {p r y : ℕ} (hp : p.Prime) (hr : 0 < r) (hpr : ¬ p ∣ r)
    (hy : 2 ≤ y) (hit : p ∣ y ^ r - 1) :
    ∃ d ∈ r.divisors,
      p ^ ((y ^ r - 1).factorization p) ∣ ((cyclotomic d ℤ).eval (y : ℤ)).natAbs := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let F (d : ℕ) := ((cyclotomic d ℤ).eval (y : ℤ)).natAbs
  have prod : ∏ d ∈ r.divisors, F d = y ^ r - 1 := by
    have h := congrArg (Polynomial.eval (y : ℤ)) (prod_cyclotomic_eq_X_pow_sub_one hr ℤ)
    simp only [eval_prod, eval_sub, eval_pow, eval_X, eval_one] at h
    have a := congrArg Int.natAbs h
    have py : 1 ≤ y ^ r := Nat.one_le_pow _ _ (by omega)
    rw [← Int.natCast_pow, ← Int.natCast_one, ← Int.natCast_sub py] at a
    change Int.natAbsHom _ = y ^ r - 1 at a
    simpa only [F, map_prod, Int.natAbsHom_apply] using a
  have index (c : ℕ) (hc : c ∈ r.divisors) (hd : p ∣ F c) :
      c = orderOf (y : ZMod p) := by
    have : NeZero (c : ZMod p) := NeZero.of_not_dvd (ZMod p)
      (fun h => hpr (h.trans (Nat.dvd_of_mem_divisors hc)))
    have iv : (p : ℤ) ∣ (cyclotomic c ℤ).eval (y : ℤ) :=
      Int.dvd_natAbs.1 (Int.natCast_dvd_natCast.2 hd)
    have rt : (cyclotomic c (ZMod p)).IsRoot (y : ZMod p) := by
      rw [IsRoot.def, ← map_cyclotomic_int c (ZMod p), ← Int.cast_natCast,
        eval_intCast_map, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact iv
    exact (isRoot_cyclotomic_iff.mp rt).eq_orderOf
  obtain ⟨d, hd, hdvd⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp
    (prod ▸ hit : p ∣ ∏ b ∈ r.divisors, F b)
  have pos (b : ℕ) : F b ≠ 0 := by
    have hyZ : 1 < (y : ℤ) := by exact_mod_cast (show 1 < y by omega)
    exact (Int.natAbs_pos.mpr (cyclotomic_pos' b hyZ).ne').ne'
  have val : (y ^ r - 1).factorization p = (F d).factorization p := by
    rw [← prod, Nat.factorization_prod_apply (fun b _ => pos b)]
    apply Finset.sum_eq_single_of_mem d hd
    intro b hb hbd
    exact Nat.factorization_eq_zero_of_not_dvd
      (fun h => hbd ((index b hb h).trans (index d hd hdvd).symm))
  exact ⟨d, hd, val ▸ Nat.ordProj_dvd (F d) p⟩

end Cyclotomic

namespace PowerPattern
open Finset

private theorem prime_ratio (S : Finset Nat.Primes) :
    1 + ∑ p ∈ S, 1/(p.val:ℝ) ≤ ∏ p ∈ S, (p.val:ℝ)/(p.val-1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S out ih =>
    rw [sum_insert out,prod_insert out]
    have hp : 1 < (p.val:ℝ) := by exact_mod_cast p.prop.one_lt
    have hn : 0 ≤ ∑ q ∈ S,(1:ℝ)/(q.val:ℝ) := sum_nonneg (fun q h => by positivity)
    have one : 1/(p.val:ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hp.le
    have x : (1 + (1/(p.val:ℝ) + ∑ q ∈ S,1/(q.val:ℝ))) ≤
        (p.val:ℝ)/(p.val-1) * (1 + ∑ q ∈ S,1/(q.val:ℝ)) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith)]
      have eq : 1/(p.val:ℝ)*(p.val:ℝ)=1 := by field_simp
      nlinarith [div_nonneg (by norm_num : (0:ℝ)≤1) (by positivity : (0:ℝ)≤p.val)]
    exact x.trans (mul_le_mul_of_nonneg_left ih (by positivity))

private theorem phi_prod (S : Finset Nat.Primes) :
    (∏ p ∈ S,p.val).totient = ∏ p ∈ S,(p.val-1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S out ih =>
    have co : p.val.Coprime (∏q ∈ S,q.val) := Nat.coprime_prod_right_iff.mpr (by
      intro q h
      apply (Nat.coprime_primes p.prop q.prop).2
      exact fun eq => out (Subtype.ext eq ▸ h))
    rw [prod_insert out,prod_insert out,Nat.totient_mul co,Nat.totient_prime p.prop,ih]

theorem new_block (C M : ℕ) (hM : 0 < M) : ∃ r : ℕ,
    0 < r ∧ r.Coprime M ∧ C*r.totient ≤ r := by
  classical
  have unbounded : ∃ T : Finset Nat.Primes, (C:ℝ)+(M+1) < ∑ p ∈ T,(1:ℝ)/(p.val:ℝ) := by
    by_contra! h
    exact Nat.Primes.not_summable_one_div (summable_of_sum_le (fun p => by positivity) h)
  obtain ⟨T,hT⟩ := unbounded
  let S := T.filter (fun p => M < p.val)
  let A := T.filter (fun p => ¬ M < p.val)
  have boundA : (∑ p ∈ A,(1:ℝ)/(p.val:ℝ)) ≤ M+1 := by
    have small := Finset.card_le_card_of_injOn (s:=A) (t:=range (M+1)) Subtype.val
      (fun p h => mem_range.mpr (by have := (mem_filter.mp h).2; omega)) (fun _ _ _ _ h => Subtype.ext h)
    calc
      _ ≤ ∑ _p ∈ A,(1:ℝ) := sum_le_sum (fun p h => (div_le_one (by exact_mod_cast p.prop.pos : (0:ℝ)<p.val)).mpr (by exact_mod_cast p.prop.one_lt.le))
      _ = A.card := by simp
      _ ≤ (M:ℝ)+1 := by exact_mod_cast (by simpa using small : A.card ≤ M+1)
  have split : (∑ p ∈ S,(1:ℝ)/p.val) + ∑ p ∈ A,(1:ℝ)/p.val = ∑p ∈ T,(1:ℝ)/p.val :=
    sum_filter_add_sum_filter_not ..
  have hs : (C:ℝ) ≤ 1+∑ p ∈ S,(1:ℝ)/p.val := by linarith
  let r := ∏ p ∈ S,p.val
  have pos : 0 < r := prod_pos (fun p h => p.prop.pos)
  refine ⟨r,pos,Nat.coprime_prod_left_iff.mpr ?_,?_⟩
  · intro p h
    exact (p.prop.coprime_iff_not_dvd).mpr (fun hd =>
      (Nat.not_le_of_lt (mem_filter.mp h).2) (Nat.le_of_dvd hM hd))
  · have calcRatio := hs.trans (prime_ratio S)
    have fact : (r.totient:ℝ) = ∏p ∈ S,((p.val:ℝ)-1) := by
      dsimp only [r]
      rw [phi_prod,Nat.cast_prod]
      apply prod_congr rfl
      intro p _
      rw [Nat.cast_sub p.prop.one_lt.le,Nat.cast_one]
    rw [Finset.prod_div_distrib,fact.symm,←Nat.cast_prod] at calcRatio
    exact_mod_cast (le_div_iff₀ (by exact_mod_cast (Nat.totient_pos.mpr pos) : (0:ℝ)<r.totient)).mp calcRatio

private theorem exponents {A B : ℕ} (hA : 0 < A) (hB : 0 < B) (co : A.Coprime B) :
    ∃ x y : ℕ, A*x+1=B*y := by
  have t := Nat.ModEq.pow_totient co.symm
  have ha := Nat.totient_pos.mpr hA
  have hb : 1 ≤ B^A.totient := Nat.one_le_pow _ _ hB
  obtain ⟨x,hx⟩ := (Nat.modEq_iff_dvd' hb).mp t.symm
  obtain ⟨y,hy⟩ := dvd_pow_self B ha.ne'
  exact ⟨x,y,by omega⟩

theorem power_pattern (C : ℕ)
    (blocks : ∀ M : ℕ, 0 < M → ∃ r : ℕ, 0 < r ∧ r.Coprime M ∧ C*r.totient ≤ r)
    (L : ℕ) : ∃ D R : ℕ, 0 < D ∧ 0 < R ∧
      ∀ d : ℕ, 0 < d → d ≤ L → ∃ r s : ℕ,
        0 < r ∧ r ∣ R ∧ C*r.totient ≤ r ∧ D=d*s^r := by
  induction L with
  | zero => exact ⟨1,1,by decide,by decide,by omega⟩
  | succ L ih =>
    obtain ⟨D,R,hD,hR,old⟩ := ih
    obtain ⟨r,hr,co,small⟩ := blocks R hR
    obtain ⟨x,y,xy⟩ := exponents hR hr co.symm
    obtain ⟨v,w,vw⟩ := exponents hr hR co
    let N := D^(R*x+1)*(L+1)^(r*v+1)
    have left : N = D*(D^x*(L+1)^w)^R := by
      dsimp only [N]
      rw [vw,pow_succ,Nat.mul_comm R x,pow_mul,Nat.mul_comm R w,pow_mul,mul_pow]
      ring
    have right : N = (L+1)*(D^y*(L+1)^v)^r := by
      dsimp only [N]
      rw [xy,pow_succ,Nat.mul_comm r y,pow_mul,Nat.mul_comm r v,pow_mul,mul_pow]
      ring
    refine ⟨N,R*r,by dsimp [N]; positivity,Nat.mul_pos hR hr,?_⟩
    intro d hd htop
    by_cases last : d=L+1
    · subst d
      exact ⟨r,D^y*(L+1)^v,hr,dvd_mul_left r R,small,right⟩
    · obtain ⟨b,s,hb,⟨z,hz⟩,ratio,eq⟩ := old d hd (by omega)
      refine ⟨b,s*(D^x*(L+1)^w)^z,hb,dvd_trans ⟨z,hz⟩ (dvd_mul_right R r),ratio,?_⟩
      calc
        N = D*(D^x*(L+1)^w)^R := left
        _ = (d*s^b)*(D^x*(L+1)^w)^(z*b) := by rw [eq,hz,Nat.mul_comm b z]
        _ = d*(s*(D^x*(L+1)^w)^z)^b := by rw [pow_mul,mul_pow]; ring

end PowerPattern

namespace EndpointDigits
open Finset

theorem endpoint_quotient {m X d p : ℕ} (hp : p.Prime) (hd : d<p)
    (sum : X=m+d) (div : p∣m) : X%p=d ∧ X/p=m/p := by
  obtain ⟨q,rfl⟩ := div
  rw [sum,Nat.add_comm (p*q) d]
  simp [Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hp.pos,
    Nat.mod_eq_of_lt hd,Nat.div_eq_of_lt hd,hp.pos]

theorem upper_digits {m X d p : ℕ} (hp : p.Prime) (hd : d<p)
    (sum : X=m+d) (div : p∣m) :
    ((Icc 1 (Nat.log p X)).filter (fun i => p ≤ 2*((X/p^i)%p))).card ≤
      ((Ico 1 (Nat.log p (2*m)+1)).filter (fun r => p^r ≤ 2*(m%p^r))).card := by
  classical
  have same := (endpoint_quotient hp hd sum div).2
  apply card_le_card_of_injOn (fun i : ℕ => i+1)
  · intro i hi
    obtain ⟨bounds,digit⟩ := mem_filter.mp hi
    have pos := (mem_Icc.mp bounds).1
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have eq : X/p^(b+1)=m/p^(b+1) := by
      rw [pow_succ',←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,same]
    rw [eq] at digit
    have carry : p^(b+1+1) ≤ 2*(m%p^(b+1+1)) := by
      rw [Nat.mod_pow_succ,pow_succ]
      have step := Nat.mul_le_mul_left (p^(b+1)) digit
      calc
        _ ≤ p^(b+1)*(2*((m/p^(b+1))%p)) := step
        _ = 2*(p^(b+1)*((m/p^(b+1))%p)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)
    have large := Nat.le_log_of_pow_le hp.one_lt
      (carry.trans (Nat.mul_le_mul_left 2 (Nat.mod_le _ _)))
    change b+1+1 ∈ _
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,carry⟩
  · intro a _ b _ eq
    exact Nat.add_right_cancel eq

end EndpointDigits

open Finset Polynomial

/-- The whole primary factor is controlled by a single small cyclotomic value. -/
def H1 : Prop := ∀ d y r u p : ℕ, 0<d → d<p → 2≤y → 0<r → p.Prime → ¬ p∣r →
    2*(u+1)*r.totient ≤ r → p∣d*(y^r-1) →
    u*(d*(y^r-1)).factorization p ≤ Nat.log p (d*(y^r-1))

/-- Find an endpoint with sufficiently many upper-half digits in the prime bases
that see this window. The power representations for the shifts are available
on an infinite polynomial family for every prescribed choice of u. -/
def H2 : Prop := ∀ k : ℕ, 17≤k →
    (∃ n : ℕ, n.descFactorial (k+1) ∣ n.centralBinom) →
    let L := k+2
    ∃ u X : ℕ, 2≤u ∧ L+1≤X ∧ L.factorial^2∣X ∧
      (∀ d : ℕ, 0<d → d≤L → ∃ r y : ℕ, 0<r ∧ 2≤y ∧ r∣X ∧
        2*(u+1)*r.totient ≤ r ∧ X=d*y^r) ∧
      ∀ p : ℕ, p.Prime → L<p → 0<X%p → X%p≤L → p^u≤X →
        Nat.log p X / u ≤ ((Icc 1 (Nat.log p X)).filter
          (fun i => p ≤ 2*((X/p^i)%p))).card

/-- Balog and Wooley's construction, with primary parts in place of single primes.
The extra exponent of slack handles subtraction at the unit offset. -/
theorem primary_bound : H1 := by
  intro d y r u p hd hdp hy hr hp outside ratio divides
  have less : ¬ p∣d := fun h => (Nat.not_le_of_lt hdp) (Nat.le_of_dvd hd h)
  have hit := (hp.dvd_mul.mp divides).resolve_left less
  obtain ⟨e,he,whole⟩ := Cyclotomic.primary_cyclotomic hp hr outside hy hit
  let Q := p^((y^r-1).factorization p)
  have yr : 1 < (y:ℝ) := by exact_mod_cast (show 1<y by omega)
  have yz : 1 < (y:ℤ) := by exact_mod_cast (show 1<y by omega)
  have positive := cyclotomic_pos' e yz
  have upper : ((cyclotomic e ℤ).eval (y:ℤ)).natAbs ≤ (y+1)^e.totient := by
    rw [←@Nat.cast_le ℝ,Nat.cast_natAbs,abs_of_pos positive]
    have lift := cyclotomic.eval_apply (y:ℤ) e (algebraMap ℤ ℝ)
    have bound := cyclotomic_eval_le_add_one_pow_totient yr e
    simp only [algebraMap_int_eq,eq_intCast] at lift
    push_cast at lift ⊢
    simpa [←lift] using bound
  have boundQ : Q ≤ (y+1)^e.totient :=
    (Nat.le_of_dvd (Int.natAbs_pos.mpr positive.ne') whole).trans upper
  have ef := Nat.le_of_dvd (Nat.totient_pos.mpr hr)
    (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors he))
  have large : Q^(u+1) ≤ y^r := calc
    Q^(u+1) ≤ ((y+1)^e.totient)^(u+1) := Nat.pow_le_pow_left boundQ _
    _ ≤ ((y^2)^e.totient)^(u+1) := Nat.pow_le_pow_left
      (Nat.pow_le_pow_left (by nlinarith : y+1 ≤ y^2) _) _
    _ = y^(2*(u+1)*e.totient) := by rw [←pow_mul,←pow_mul]; congr 1; ring
    _ ≤ y^r := Nat.pow_le_pow_right (by omega) (le_trans (Nat.mul_le_mul_left _ ef) ratio)
  have yp : 1 < y^r := Nat.one_lt_pow hr.ne' (by omega)
  have nz : y^r-1≠0 := by omega
  have epos := (hp.dvd_iff_one_le_factorization nz).mp hit
  have qp : 1<Q := Nat.one_lt_pow (by omega) hp.one_lt
  have streng : Q^u < Q^(u+1) := Nat.pow_lt_pow_right qp (Nat.lt_succ_self u)
  have ltY := streng.trans_le large
  have thin : Q^u ≤ y^r-1 := by omega
  have fac : (d*(y^r-1)).factorization p=(y^r-1).factorization p := by
    rw [Nat.factorization_mul hd.ne' nz,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd less,Nat.zero_add]
  rw [fac]
  apply Nat.le_log_of_pow_le hp.one_lt
  rw [Nat.mul_comm u,pow_mul]
  exact thin.trans (Nat.le_mul_of_pos_left _ hd)

/-- The non-digital portion of the selection problem holds for every parameter t
on a single polynomial progression. Each root index divides the endpoint, so
all primes belonging to the window avoid the index automatically. -/
theorem structured_progression (L u : ℕ) : ∃ A R : ℕ, 0<A ∧ 0<R ∧
    ∀ t : ℕ, 0<t → let X := A*t^R
      L+1≤X ∧ L.factorial^2∣X ∧
      ∀ d : ℕ, 0<d → d≤L → ∃ r y : ℕ, 0<r ∧ 2≤y ∧ r∣X ∧
        2*(u+1)*r.totient≤r ∧ X=d*y^r := by
  obtain ⟨D,R,hD,hR,pattern⟩ := PowerPattern.power_pattern (2*(u+1))
    (PowerPattern.new_block (2*(u+1))) L
  let Y := (L+2)*(L.factorial^2*R)
  let A := D*Y^R
  have hy : L+2≤Y := Nat.le_mul_of_pos_right _ (Nat.mul_pos (pow_pos (Nat.factorial_pos L) _) hR)
  have hY : 0<Y := by omega
  have ha : 0<A := Nat.mul_pos hD (pow_pos hY _)
  have ya : Y∣A := (dvd_pow_self Y hR.ne').trans (dvd_mul_left _ _)
  have fact : L.factorial^2∣A := (show L.factorial^2∣Y from
    (dvd_mul_right _ _).trans (dvd_mul_left _ _)).trans ya
  have ra : R∣A := (show R∣Y from (dvd_mul_left _ _).trans (dvd_mul_left _ _)).trans ya
  refine ⟨A,R,ha,hR,?_⟩
  intro t ht
  have aX : A∣A*t^R := dvd_mul_right _ _
  have a_le := Nat.le_mul_of_pos_right A (pow_pos ht R)
  refine ⟨by have := Nat.le_of_dvd ha ya; omega, fact.trans aX,?_⟩
  intro d hd high
  obtain ⟨r,s,hr,dr,ratio,hs⟩ := pattern d hd high
  obtain ⟨b,ex⟩ := dr
  have bpos : 0<b := by rcases b with _|b; simp_all; omega
  have spos : 0<s := by rcases s with _|s; simp_all [zero_pow hr.ne']; omega
  let q := s*(Y*t)^b
  have qt : 2≤q := calc
    2 ≤ Y := by omega
    _ ≤ Y*t := Nat.le_mul_of_pos_right _ ht
    _ ≤ (Y*t)^b := Nat.le_self_pow bpos.ne' _
    _ ≤ q := Nat.le_mul_of_pos_left _ spos
  refine ⟨r,q,hr,qt,(show r∣R from ⟨b,ex⟩).trans (ra.trans aX),ratio,?_⟩
  change D*Y^R*t^R=d*(s*(Y*t)^b)^r
  calc
    _ = D*(Y*t)^R := (Nat.mul_assoc _ _ _).trans (congrArg (fun z : ℕ => D*z) (mul_pow Y t R).symm)
    _ = d*(s^r*((Y*t)^b)^r) := by rw [hs,ex,←pow_mul,Nat.mul_comm b r]; ring
    _ = _ := congrArg (fun z : ℕ => d*z) (mul_pow s ((Y*t)^b) r).symm

private theorem shift_bound (bound : H1) {d m X u p : ℕ} (hd : 0<d) (dp : d<p)
    (hp : p.Prime) (mx : X=m+d) (hit : p∣m)
    (pattern : ∃ r y : ℕ, 0<r ∧ 2≤y ∧ r∣X ∧ 2*(u+1)*r.totient≤r ∧ X=d*y^r) :
    u*m.factorization p ≤ Nat.log p m := by
  obtain ⟨r,y,hr,hy,rd,ratio,shape⟩ := pattern
  have ndiv : ¬p∣d := fun h => (Nat.not_le_of_lt dp) (Nat.le_of_dvd hd h)
  have outside : ¬p∣r := fun h => ndiv <| (Nat.dvd_add_right hit).mp (mx ▸ h.trans rd)
  have form : m=d*(y^r-1) := by rw [Nat.mul_sub,Nat.mul_one,←shape,mx]; omega
  simpa only [←form] using bound d y r u p hd dp hy hr hp outside ratio (form ▸ hit)

/-- Every shift along this single progression satisfies the prime-power
estimate, for all large prime divisors and every positive parameter. -/
theorem aligned_primary_windows (L u : ℕ) : ∃ A R : ℕ, 0<A ∧ 0<R ∧
    ∀ t : ℕ, 0<t → let X := A*t^R
      L+1≤X ∧ L.factorial^2∣X ∧ ∀ d : ℕ, 0<d → d≤L → ∀ p : ℕ,
        p.Prime → L<p → p∣X-d → u*(X-d).factorization p ≤ Nat.log p (X-d) := by
  obtain ⟨A,R,ha,hr,family⟩ := structured_progression L u
  refine ⟨A,R,ha,hr,?_⟩
  intro t ht
  obtain ⟨hX,align,forms⟩ := family t ht
  refine ⟨hX,align,?_⟩
  intro d hd dl p hp lp hit
  exact shift_bound primary_bound hd (dl.trans_lt lp) hp
    (Nat.sub_add_cancel (by omega : d≤A*t^R)).symm hit (forms d hd dl)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro bound select k hk hw
  let L := k+2
  obtain ⟨u,X,hu,hX,align,structureX,digits⟩ := select k hk hw
  change L+1≤X at hX
  let a := X-(L+1)
  have center : a+L+1=X := by dsimp [a]; omega
  refine ⟨a,by change L.factorial^2∣a+L+1; rwa [center],?_⟩
  intro j hj top p hp large
  change j≤L at top
  change L<p at large
  let d := L+1-j
  let m := a+j
  have hd : 0<d := by dsimp [d]; omega
  have dl : d≤L := by dsimp [d]; omega
  have mx : X=m+d := by dsimp [m,d]; omega
  have dp : d<p := lt_of_le_of_lt dl large
  by_cases hit : p∣m
  · have cap := shift_bound bound hd dp hp mx hit (structureX d hd dl)
    have nz : m≠0 := by dsimp [m]; omega
    have val := (hp.dvd_iff_one_le_factorization nz).mp hit
    have lu : u≤Nat.log p m := (Nat.le_mul_of_pos_right u val).trans cap
    have logle : Nat.log p m ≤ Nat.log p X := Nat.log_mono_right (by omega)
    have high := (Nat.le_log_iff_pow_le hp.one_lt (show X≠0 by omega)).mp (lu.trans logle)
    have residue := (EndpointDigits.endpoint_quotient hp dp mx hit).1
    have count := digits p hp large (residue ▸ hd) (residue ▸ dl) high
    have needed : m.factorization p ≤ Nat.log p X / u :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa only [Nat.mul_comm u] using cap.trans logle)
    exact needed.trans (count.trans (EndpointDigits.upper_digits hp dp mx hit))
  · change m.factorization p ≤ _
    rw [Nat.factorization_eq_zero_of_not_dvd hit]
    exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R1
