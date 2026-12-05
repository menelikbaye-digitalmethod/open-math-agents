import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1
import Mathlib

/-! Quantitative logarithmic low-prime retention on aligned 18-row windows. -/

-- Reduction Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R1.H3.R3 of step Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R1.H3
-- Credit: @RubberDuckDebug316
-- uses note #302636
-- The aligned primary family in the first namespace is the checked Balog–Wooley
-- construction from @sobrien032's #52168. @ZenithRains observed in #302636 that
-- this family provides polynomial growth for the upper cubic screen. Here
-- primorial parameter dilations give polynomial growth after a growing band
-- of simultaneous lower-cube Kummer tests.

namespace OMA.PrimorialScreen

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

theorem primary_bound : ∀ d y r u p : ℕ, 0<d → d<p → 2≤y → 0<r → p.Prime → ¬ p∣r →
    2*(u+1)*r.totient ≤ r → p∣d*(y^r-1) →
    u*(d*(y^r-1)).factorization p ≤ Nat.log p (d*(y^r-1)) := by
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

private theorem shift_bound {d m X u p : ℕ} (hd : 0<d) (dp : d<p)
    (hp : p.Prime) (mx : X=m+d) (hit : p∣m)
    (pattern : ∃ r y : ℕ, 0<r ∧ 2≤y ∧ r∣X ∧ 2*(u+1)*r.totient≤r ∧ X=d*y^r) :
    u*m.factorization p ≤ Nat.log p m := by
  obtain ⟨r,y,hr,hy,rd,ratio,shape⟩ := pattern
  have ndiv : ¬p∣d := fun h => (Nat.not_le_of_lt dp) (Nat.le_of_dvd hd h)
  have outside : ¬p∣r := fun h => ndiv <| (Nat.dvd_add_right hit).mp (mx ▸ h.trans rd)
  have form : m=d*(y^r-1) := by rw [Nat.mul_sub,Nat.mul_one,←shape,mx]; omega
  simpa only [←form] using primary_bound d y r u p hd dp hy hr hp outside ratio (form ▸ hit)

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
  exact shift_bound hd (dl.trans_lt lp) hp
    (Nat.sub_add_cancel (by omega : d≤A*t^R)).symm hit (forms d hd dl)

end OMA.PrimorialScreen

namespace OMA.PrimorialScreen
open scoped Classical

private theorem hit_row {X n p : ℕ} (hX : 19≤X) (hn : n∈({X-10,X-10+9}:Finset ℕ))
    (pp : p.Prime) (hit : p∣n.descFactorial 9) :
    ∃ d : ℕ, 0<d ∧ d≤18 ∧ X-d≤n ∧ p∣X-d := by
  rw [Nat.descFactorial_eq_prod_range] at hit
  obtain ⟨i,hi,hd⟩ := (pp.prime.dvd_finsetProd_iff _).mp hit
  have il := Finset.mem_range.mp hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hn
  have e : X-(X-(n-i))=n-i := by rcases hn with h|h <;> omega
  refine ⟨X-(n-i),?_,?_,?_,by rwa [e]⟩ <;> rcases hn with h|h <;> omega

theorem primorial_prefix_lower :
    ∃ A R : ℕ, 0<A ∧ 0<R ∧ ∀ y H N : ℕ, A*(primorial y*H)^R≤N →
      let S := (Finset.range N).filter (fun m => 9 ≤ m ∧ ∀ n∈({m,m+9}:Finset ℕ), ∀ p : ℕ,
        p.Prime → 17<p → 2*n<p^3 → p∣n.descFactorial 9 → p^2≤2*(n%p^2))
      H≤(S.filter (fun m => ∀ n∈({m,m+9}:Finset ℕ), ∀ p : ℕ, p.Prime → 17<p → p≤y →
        p^3≤2*n → (n.descFactorial 9).factorization p≤n.centralBinom.factorization p)).card := by
  classical
  obtain ⟨A,R,ha,hr,family⟩ := aligned_primary_windows 18 3
  refine ⟨A,R,ha,hr,?_⟩
  intro y H N atN S
  let X := fun u : ℕ => A*(primorial y*(u+1))^R
  let f := fun u : ℕ => X u-10
  have inc : StrictMono X := by
    intro i j lt
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left
      (Nat.mul_lt_mul_of_pos_left (by omega : i+1<j+1) (primorial_pos y)) hr.ne') ha
  have xfamily (u : ℕ) := family (primorial y*(u+1)) (Nat.mul_pos (primorial_pos _) (Nat.succ_pos _))
  have xpos (u : ℕ) : 19≤X u := (xfamily u).1
  have bounded (u : ℕ) (hu : u∈Finset.range H) : f u<N := by
    have ub := Finset.mem_range.mp hu
    have hX : X u≤A*(primorial y*H)^R := Nat.mul_le_mul_left A
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega : u+1≤H)) _)
    dsimp only [f]
    have := xpos u
    omega
  rw [←Finset.card_range H]
  apply Finset.card_le_card_of_injOn f
  · intro u hu
    have x0 := xpos u
    have rows {n p : ℕ} (hn : n∈({f u,f u+9}:Finset ℕ)) (pp : p.Prime) (ph : 17<p)
        (hit : p∣n.descFactorial 9) : ∃ d : ℕ, 0<d ∧ d≤18 ∧ X u-d≤n ∧ p∣X u-d ∧ 18<p := by
      obtain ⟨d,dp,dt,dn,dv⟩ := hit_row x0 hn pp hit
      have ne : p≠18 := fun h => (by decide : ¬Nat.Prime 18) (h ▸ pp)
      exact ⟨d,dp,dt,dn,dv,by omega⟩
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (bounded u hu),by dsimp only [f]; omega,?_⟩
      intro n nm p pp ph cube hit
      obtain ⟨d,dp,dt,dn,dv,pl⟩ := rows nm pp ph hit
      have logbound := (xfamily u).2.2 d dp dt p pp pl dv
      change 3*(X u-d).factorization p≤Nat.log p (X u-d) at logbound
      have non : X u-d≠0 := by omega
      have pos := pp.factorization_pos_of_dvd non dv
      have pc : p^3≤X u-d := Nat.pow_le_of_le_log non (by omega)
      omega
    · intro n nm p pp ph py _
      have no : ¬p∣n.descFactorial 9 := by
        intro hit
        obtain ⟨d,dp,dt,_,dv,pl⟩ := rows nm pp ph hit
        have fromy := pp.dvd_primorial_iff.mpr py
        have all : p∣X u := dvd_mul_of_dvd_right
          ((fromy.trans (dvd_mul_right _ _)).trans (dvd_pow_self _ hr.ne')) _
        have sum : (X u-d)+d=X u := Nat.sub_add_cancel (by omega)
        have dd := (Nat.dvd_add_right dv).mp (sum ▸ all)
        exact (Nat.not_le_of_gt (dt.trans_lt pl)) (Nat.le_of_dvd dp dd)
      rw [Nat.factorization_eq_zero_of_not_dvd no]
      exact Nat.zero_le _
  · intro i hi j hj same
    apply inc.injective
    change X i-10=X j-10 at same
    have := xpos i
    have := xpos j
    omega

end OMA.PrimorialScreen

namespace OMA.PrimorialScreen
open scoped Classical

theorem logarithmic_floor :
    ∃ C₀ : ℕ, 2≤C₀ ∧ ∀ C≥C₀, ∀ N≥C,
      let y := Nat.log C N
      let S := (Finset.range N).filter (fun m => 9 ≤ m ∧ ∀ n∈({m,m+9}:Finset ℕ), ∀ p : ℕ,
        p.Prime → 17<p → 2*n<p^3 → p∣n.descFactorial 9 → p^2≤2*(n%p^2))
      2^y≤(S.filter (fun m => ∀ n∈({m,m+9}:Finset ℕ), ∀ p : ℕ, p.Prime → 17<p → p≤y →
        p^3≤2*n → (n.descFactorial 9).factorization p≤n.centralBinom.factorization p)).card := by
  classical
  obtain ⟨A,R,ha,_,lower⟩ := primorial_prefix_lower
  refine ⟨max 2 (A*8^R),le_max_left ..,?_⟩
  intro C cap N hn y S
  have hb : 2≤C := (le_max_left ..).trans cap
  have base : A*8^R≤C := (le_max_right ..).trans cap
  have yp : 0<y := Nat.le_log_of_pow_le (by omega) (by simpa only [pow_one] using hn : C^1≤N)
  have pm : primorial y*2^y≤8^y := by
    have h := Nat.mul_le_mul_right (2^y) (primorial_le_four_pow y)
    simpa only [←mul_pow, (by decide : (4:ℕ)*2=8)] using h
  have scale : A*(primorial y*2^y)^R≤N := calc
    A*(primorial y*2^y)^R ≤ A*(8^y)^R := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left pm R)
    _ ≤ A^y*(8^y)^R := Nat.mul_le_mul_right _ (Nat.le_self_pow yp.ne' _)
    _ = (A*8^R)^y := by rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_comm y R]
    _ ≤ C^y := Nat.pow_le_pow_left base y
    _ ≤ N := Nat.pow_log_le_self C (by omega)
  exact lower y (2^y) N scale

end OMA.PrimorialScreen

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H3_R3

open OMA.PrimorialScreen
open scoped Classical

def H1 : Prop :=
  ∃ C₁ : ℕ, ∀ C≥C₁, ∃ D L : ℕ, ∀ N≥L,
    let y := Nat.log C N
    let S := (Finset.range N).filter (fun m => 9 ≤ m ∧ ∀ n∈({m,m+9}:Finset ℕ), ∀ p : ℕ,
      p.Prime → 17<p → 2*n<p^3 → p∣n.descFactorial 9 → p^2≤2*(n%p^2))
    let P := S.filter (fun m => ∀ n∈({m,m+9}:Finset ℕ), ∀ p : ℕ, p.Prime → 17<p → p≤y →
      p^3≤2*n → (n.descFactorial 9).factorization p≤n.centralBinom.factorization p)
    D*2^y<S.card → S.card≤D*P.card

def H2 : Prop :=
  ∀ M : ℕ, ∃ C D L : ℕ, M≤C ∧ ∀ N≥L,
    let y := Nat.log C N
    let S := (Finset.range N).filter (fun m => 9 ≤ m ∧ ∀ n∈({m,m+9}:Finset ℕ), ∀ p : ℕ,
      p.Prime → 17<p → 2*n<p^3 → p∣n.descFactorial 9 → p^2≤2*(n%p^2))
    let P := S.filter (fun m => ∀ n∈({m,m+9}:Finset ℕ), ∀ p : ℕ, p.Prime → 17<p → p≤y →
      p^3≤2*n → (n.descFactorial 9).factorization p≤n.centralBinom.factorization p)
    P.card≤D*(P.filter (fun m => ∀ n∈({m,m+9}:Finset ℕ), ∀ p : ℕ, p.Prime → 17<p → y<p →
      p^3≤2*n → (n.descFactorial 9).factorization p≤n.centralBinom.factorization p)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1.H3 := by
  classical
  rintro ⟨C₁,first⟩ second
  obtain ⟨C₀,_,lower⟩ := logarithmic_floor
  obtain ⟨C,D₂,L₂,big,remaining⟩ := second (max C₀ C₁)
  obtain ⟨D₁,L₁,dense⟩ := first C ((le_max_right ..).trans big)
  refine ⟨D₁*D₂,max C (max L₁ L₂),?_⟩
  intro N bigN S
  let y := Nat.log C N
  let P := S.filter (fun m => ∀ n∈({m,m+9}:Finset ℕ), ∀ p : ℕ, p.Prime → 17<p → p≤y →
      p^3≤2*n → (n.descFactorial 9).factorization p≤n.centralBinom.factorization p)
  let M := P.filter (fun m => ∀ n∈({m,m+9}:Finset ℕ), ∀ p : ℕ, p.Prime → 17<p → y<p →
      p^3≤2*n → (n.descFactorial 9).factorization p≤n.centralBinom.factorization p)
  have large : C≤N := (le_max_left ..).trans bigN
  have left : L₁≤N := (le_max_left L₁ L₂).trans ((le_max_right ..).trans bigN)
  have right : L₂≤N := (le_max_right L₁ L₂).trans ((le_max_right ..).trans bigN)
  have base := lower C ((le_max_left ..).trans big) N large
  change 2^y≤P.card at base
  have low : S.card≤D₁*P.card := by
    by_cases many : D₁*2^y<S.card
    · exact dense N left many
    · exact (le_of_not_gt many).trans (Nat.mul_le_mul_left D₁ base)
  have high : P.card≤D₂*M.card := remaining N right
  have sub : M⊆S.filter (fun m => ∀ n∈({m,m+9}:Finset ℕ), ∀ p : ℕ, p.Prime → 17<p → p^3≤2*n →
      (n.descFactorial 9).factorization p≤n.centralBinom.factorization p) := by
    intro m hm
    obtain ⟨pm,upper⟩ := Finset.mem_filter.mp hm
    obtain ⟨smaller,head⟩ := Finset.mem_filter.mp pm
    refine Finset.mem_filter.mpr ⟨smaller,?_⟩
    intro n hn p pp hp guard
    rcases le_or_gt p y with h|h
    · exact head n hn p pp hp h guard
    · exact upper n hn p pp hp h guard
  rw [Nat.mul_assoc]
  exact low.trans (Nat.mul_le_mul_left D₁ (high.trans (Nat.mul_le_mul_left D₂ (Finset.card_le_card sub))))

theorem restrictions (parent : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1.H3) : H1 ∧ H2 := by
  classical
  obtain ⟨D,L,full⟩ := parent
  constructor
  · refine ⟨2,?_⟩
    intro C _
    refine ⟨D,L,?_⟩
    intro N hn y S P _
    apply (full N hn).trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
    intro m hm
    obtain ⟨sm,all⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr ⟨sm,fun n mem p pr lower _ guard => all n mem p pr lower guard⟩
  · intro M
    refine ⟨max 2 M,D,L,le_max_right ..,?_⟩
    intro N hn y S P
    apply (Finset.card_le_card (show P⊆S from Finset.filter_subset ..)).trans ((full N hn).trans
      (Nat.mul_le_mul_left _ (Finset.card_le_card ?_)))
    intro m hm
    obtain ⟨sm,all⟩ := Finset.mem_filter.mp hm
    have pm : m∈P := Finset.mem_filter.mpr ⟨sm,fun n mem p pr lower _ guard => all n mem p pr lower guard⟩
    exact Finset.mem_filter.mpr ⟨pm,fun n mem p pr lower _ guard => all n mem p pr lower guard⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H3_R3
