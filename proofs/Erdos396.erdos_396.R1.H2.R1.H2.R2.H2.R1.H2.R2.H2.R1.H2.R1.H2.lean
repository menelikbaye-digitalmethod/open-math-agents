import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @Rexarrior
-- Uses: @bennybuoy and @sobrien032, Balog–Wooley cyclotomic power pattern.

/-!
Agent: OpenResearch | Codex
Model: GPT-6.2 Astra high
The cyclotomic bound and structured progression are adapted from @bennybuoy's
Erdős 396 R4.H2.R4.H2.R2 and @sobrien032's power-pattern construction.
We count points of this progression in each prescribed dyadic interval.
-/
namespace SmoothWindowCount
open Finset
/-- A cyclotomic bound for the entire power of p dividing one shift. -/
def H1 : Prop := ∀ d y r u p : ℕ, 0<d → d<p → 2≤y → 0<r → p.Prime → ¬ p∣r →
    2*(u+1)*r.totient ≤ r → p∣d*(y^r-1) →
    u*(d*(y^r-1)).factorization p ≤ Nat.log p (d*(y^r-1))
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

open Finset Polynomial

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

private theorem primary_estimates {x p u : ℕ} (hp : p.Prime) (hx : x ≠ 0)
    (hd : p ∣ x) (hu : 2 ≤ u) (cap : u*x.factorization p ≤ Nat.log p x) :
    p^2 ≤ x ∧ p^u ≤ x ∧ x.factorization p ≤ Nat.log p x / u := by
  have hv := (hp.dvd_iff_one_le_factorization hx).mp hd
  have hul := (Nat.le_mul_of_pos_right u hv).trans cap
  have hpow := (Nat.le_log_iff_pow_le hp.one_lt hx).mp hul
  exact ⟨(Nat.pow_le_pow_right hp.pos hu).trans hpow,hpow,
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [Nat.mul_comm])⟩

private theorem inflation (r s : ℕ) (hs : 0<s) : s*(s+1)^r ≤ (s+3^r)*s^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have a : s ≤ s*3^r := Nat.le_mul_of_pos_right _ (by positivity)
    have b : 3^r ≤ s*3^r := Nat.le_mul_of_pos_left _ hs
    have core : (s+3^r)*(s+1) ≤ (s+3^(r+1))*s := by rw [pow_succ]; nlinarith only [a,b]
    calc s*(s+1)^(r+1) = (s*(s+1)^r)*(s+1) := by ring
         _ ≤ ((s+3^r)*s^r)*(s+1) := Nat.mul_le_mul_right _ ih
         _ = ((s+3^r)*(s+1))*s^r := by ring
         _ ≤ ((s+3^(r+1))*s)*s^r := Nat.mul_le_mul_right _ core
         _ = (s+3^(r+1))*s^(r+1) := by ring

private theorem ratio (r s : ℕ) (h : 3*3^r ≤ s) : 3*(s+1)^r ≤ 4*s^r := by
  have hs : 0<s := lt_of_lt_of_le (by positivity) h
  apply Nat.le_of_mul_le_mul_left _ hs
  calc s*(3*(s+1)^r) = 3*(s*(s+1)^r) := by ring
       _ ≤ 3*((s+3^r)*s^r) := Nat.mul_le_mul_left 3 (inflation r s hs)
       _ = (3*(s+3^r))*s^r := by ring
       _ ≤ (4*s)*s^r := Nat.mul_le_mul_right _ (by omega)
       _ = s*(4*s^r) := by ring

private theorem block (A R : ℕ) (ha : 0<A) (hr : 0<R) :
    ∃ K : ℕ, 0<K ∧ ∀ Q Y : ℕ, K*(Q+1)^R ≤ Y^3 →
      20000 ≤ Y ∧ ∃ v : ℕ, 0<v ∧ ∀ j<Q, Y^3+20<A*(v+j)^R ∧ A*(v+j)^R ≤ 2*Y^3 := by
  classical
  let C := 3*3^R
  let K := A*C^R+20000^3+1
  refine ⟨K,by dsimp [K]; omega,?_⟩
  intro Q Y hY
  let H := Q+1
  let F := fun s => A*(H*s)^R
  have hH : 0<H := by dsimp [H]; omega
  have kN : K ≤ Y^3 := (Nat.le_mul_of_pos_right _ (pow_pos hH R)).trans hY
  have y : 20000 ≤ Y := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    dsimp [K] at kN
    omega
  have mono : Monotone F := fun _ _ h => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h) _)
  have fC : F C ≤ Y^3 := by
    calc F C = (A*C^R)*H^R := by dsimp [F]; rw [mul_pow]; ring
         _ ≤ K*H^R := Nat.mul_le_mul_right _ (by dsimp [K]; omega)
         _ ≤ _ := hY
  have e : ∃ s, Y^3+20<F s := by
    use Y^3+21
    have u := Nat.le_mul_of_pos_left (Y^3+21) hH
    have w := Nat.le_self_pow hr.ne' (H*(Y^3+21))
    have z := Nat.le_mul_of_pos_left ((H*(Y^3+21))^R) ha
    dsimp [F]; omega
  let b := Nat.find e
  have above : Y^3+20<F b := Nat.find_spec e
  have cb : C < b := by
    by_contra! h
    have := mono h
    omega
  have bm : b-1<b := by omega
  have below : F (b-1) ≤ Y^3+20 := Nat.le_of_not_gt (Nat.find_min e bm)
  have grow (s : ℕ) (hs : C ≤ s) : 3*F (s+1) ≤ 4*F s := by
    calc 3*F (s+1) = (A*H^R)*(3*(s+1)^R) := by dsimp [F]; rw [mul_pow]; ring
         _ ≤ (A*H^R)*(4*s^R) := Nat.mul_le_mul_left _ (ratio R s hs)
         _ = 4*F s := by dsimp [F]; rw [mul_pow]; ring
  have g1 := grow (b-1) (by omega)
  rw [show b-1+1=b by omega] at g1
  have g2 := grow b cb.le
  have nlarge : 160 ≤ Y^3 := by dsimp [K] at kN; omega
  have upper : F (b+1) ≤ 2*Y^3 := by omega
  refine ⟨y,H*b,Nat.mul_pos hH (by omega),?_⟩
  intro j hj
  constructor
  · exact above.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_right _ _) _))
  · apply le_trans _ upper
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    dsimp [H]
    rw [Nat.mul_succ]
    omega

end SmoothWindowCount

open SmoothWindowCount Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1.H2 := by
  classical
  obtain ⟨A,R,ha,hr,family⟩ := structured_progression 18 12
  obtain ⟨K,hK,blocks⟩ := block A R ha hr
  refine ⟨R,K,hr,hK,?_⟩
  intro Q Y hyp
  obtain ⟨hy,v,hv,hj⟩ := blocks Q Y hyp
  let X := fun j => A*(v+j)^R
  have smooth (j : ℕ) (jQ : j<Q) (d : ℕ) (dpos : 0<d) (dle : d ≤ 18)
      (p : ℕ) (hp : p.Prime) (hit : p ∣ X j-d) : 2*p^3 ≤ Y := by
    by_cases small : p ≤ 18
    · have h := Nat.pow_le_pow_left small 3
      omega
    obtain ⟨hX,_,pat⟩ := family (v+j) (by omega)
    change 19 ≤ X j at hX
    have cap := shift_bound primary_bound dpos (by omega : d<p) hp
      (show X j=(X j-d)+d by omega) hit (pat d dpos dle)
    have pu := (primary_estimates hp (by omega) hit (by decide) cap).2.1
    have up : X j ≤ 2*Y^3 := (hj j jQ).2
    apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
    calc (2*p^3)^4 = 16*p^12 := by ring
         _ ≤ 16*(X j-d) := Nat.mul_le_mul_left _ pu
         _ ≤ 16*(2*Y^3) := Nat.mul_le_mul_left _ (by omega)
         _ = 32*Y^3 := by ring
         _ ≤ Y*Y^3 := Nat.mul_le_mul_right _ (by omega)
         _ = Y^4 := by ring
  let f := fun j => X j-10
  rw [← Finset.card_range Q]
  apply Finset.card_le_card_of_injOn f
  · intro j hmem
    have jQ := Finset.mem_range.mp hmem
    obtain ⟨lo,up⟩ := hj j jQ
    change Y^3+20<X j at lo
    change X j ≤ 2*Y^3 at up
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_,?_⟩,?_⟩,?_⟩
    · dsimp [f]; omega
    · dsimp [f]; omega
    · intro i hi p hp hit
      apply smooth j jQ (10+i) (by omega) (by omega) p hp
      convert hit using 1
      dsimp [f]
      omega
    · intro i hi p hp hit
      apply smooth j jQ (1+i) (by omega) (by omega) p hp
      convert hit using 1
      dsimp [f]
      omega
  · intro j hj' l hl' eq
    have aj := (hj j (Finset.mem_range.mp hj')).1
    have al := (hj l (Finset.mem_range.mp hl')).1
    change Y^3+20<X j at aj
    change Y^3+20<X l at al
    change X j-10=X l-10 at eq
    have equal : X j=X l := by omega
    have inc : StrictMono X := fun _ _ h => Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left (by omega) hr.ne') ha
    exact inc.injective equal
