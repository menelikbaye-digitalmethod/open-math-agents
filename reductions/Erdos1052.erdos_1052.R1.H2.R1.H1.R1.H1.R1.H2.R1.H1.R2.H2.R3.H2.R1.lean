import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R3

-- Credit: @VestigeClub
-- uses note #244509

/-!
For b+1=2^s u with u odd, the shifted balance reconstructs an actual
unitary-perfect integer, including its complete prime support. The binary
source is squarefree. Its semiprime case forces u to be one or prime; in
the mixed case the negative prime is the entire Fermat factor and its
cofactor has full order. In every case distinct divisors of u supply
distinct primes of the corresponding exact orders.

For a non-base divisor d of u, the cyclotomic polynomial of index 2d
evaluates to one at one. As 2^(2^s) is one modulo three, a prime equal to
two modulo three in this factor needs a second such prime. Squarefreeness
excludes ramification, so both have the same exact order. With one more
negative prime in the base factor, the stripped ternary budget permits at
most three distinct negative orders away from the base. The children ask
about the semiprime case, the case where all negative primes belong to the
base factor, and the case where paired non-base orders occur.

The original shifted equation is due to @Rexarrior. The shift identity and
the ternary valuation count were also recorded in note 244509 by @dmtschulz.
The realization and
exponent-divisibility arguments extend work of @IBaklanov. The odd-index
cyclotomic factor product is due to @jacklarmer. The stripped valuation
estimate is from the sibling reduction H2.R2. The general order partition
also appears in work of @CBaquero and @Masselorc. Its primitive divisors
are an instance of the classical primitive-divisor theorem.
-/

namespace OffsetSource


namespace PrimitiveExponentIndices

open Polynomial


private theorem root_of_dvd {q M r : ℕ} (rd : r∣((cyclotomic M ℤ).eval (q:ℤ)).natAbs) :
    (cyclotomic M (ZMod r)).IsRoot (q:ZMod r) := by
  have zero : (((cyclotomic M ℤ).eval (q:ℤ) : ℤ) : ZMod r)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr rd)
  have e := cyclotomic.eval_apply (q:ℤ) M (Int.castRingHom (ZMod r))
  exact (show (cyclotomic M (ZMod r)).eval (q:ZMod r)=_ by simpa using e).trans zero

/-- In characteristic r, the order is the index with all copies of r removed. -/
private theorem char_order {q M r : ℕ} (Mpos : 0<M) (pr : r.Prime) (rd : r∣((cyclotomic M ℤ).eval (q:ℤ)).natAbs) :
    ∃ k t : ℕ, M=r^k*t ∧ ¬r∣t ∧ orderOf (q:ZMod r)=t ∧ t∣r-1 := by
  let _ : Fact r.Prime := ⟨pr⟩
  obtain ⟨k,t,nd,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd Mpos.ne' r pr.ne_one
  have tn : t≠0 := by intro z; simp [z] at nd
  let _ : NeZero (t:ZMod r) := ⟨fun zero => nd ((ZMod.natCast_eq_zero_iff _ _).mp zero)⟩
  have root := root_of_dvd rd
  rw [eq] at root
  have primitive := isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mp root
  refine ⟨k,t,eq,nd,primitive.eq_orderOf.symm,?_⟩
  rw [primitive.eq_orderOf]
  exact ZMod.orderOf_dvd_card_sub_one (primitive.ne_zero tn)

/-- An index prime dividing the cyclotomic value is larger than every
different prime divisor of the index. -/
private theorem largest {q M r s : ℕ} (Mp : 0<M) (pr : r.Prime) (rd : r∣((cyclotomic M ℤ).eval (q:ℤ)).natAbs)
    (ps : s.Prime) (sM : s∣M) (ne : s≠r) : s<r := by
  obtain ⟨k,t,shape,_,_,factor⟩ := char_order Mp pr rd
  rw [shape] at sM
  rcases ps.dvd_mul.mp sM with primePower|st
  · exact False.elim (ne ((Nat.prime_dvd_prime_iff_eq ps pr).mp (ps.dvd_of_dvd_pow primePower)))
  · have bp := pr.one_lt
    have le := Nat.le_of_dvd (by omega : 0<r-1) (st.trans factor)
    omega

private theorem natAbs_pow_sub {q h : ℕ} (hq : 1≤q) :
    ((q:ℤ)^h-1).natAbs=q^h-1 := by
  have ge : 1≤q^h := one_le_pow₀ hq
  have cast : ((q^h-1:ℕ):ℤ)=(q:ℤ)^h-1 := by
    rw [Int.natCast_sub ge,Nat.cast_pow,Nat.cast_one]
  rw [←cast,Int.natAbs_natCast]

private theorem cycl_div {q M s : ℕ} (qbig : 1≤q) (sM : s∣M) (sm : s<M) :
    (q^s-1)*((cyclotomic M ℤ).eval (q:ℤ)).natAbs ∣ q^M-1 := by
  have poly := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ
    (Nat.mem_properDivisors.mpr ⟨sM,sm⟩)
  have ev := Polynomial.eval_dvd (x:=(q:ℤ)) poly
  simp only [eval_mul,eval_sub,eval_pow,eval_X,eval_one] at ev
  simpa only [Int.natAbs_mul,natAbs_pow_sub qbig] using Int.natAbs_dvd_natAbs.mpr ev

/-- When an odd index prime divides the cyclotomic value, it occurs at most once. -/
private theorem simple_bad {q M r : ℕ} (qb : 1<q) (Mpos : 0<M) (pr : r.Prime) (odd : Odd r)
    (rM : r∣M) (rd : r∣((cyclotomic M ℤ).eval (q:ℤ)).natAbs) (Cpos : 0<((cyclotomic M ℤ).eval (q:ℤ)).natAbs) : (((cyclotomic M ℤ).eval (q:ℤ)).natAbs).factorization r≤1 := by
  let _ : Fact r.Prime := ⟨pr⟩
  obtain ⟨k,t,eq,nd,ord,_⟩ := char_order Mpos pr rd
  have kn : k≠0 := by
    rintro rfl
    simp only [pow_zero,one_mul] at eq
    exact nd (eq ▸ rM)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero kn
  let s := r^l*t
  have shp : M=s*r := by rw [eq]; dsimp [s]; rw [pow_succ]; ring
  have sp : 0<s := by
    by_contra! small
    have sz : s=0 := Nat.eq_zero_of_le_zero small
    have mz : M=0 := shp.trans (by simp [sz])
    exact Mpos.ne' mz
  have sl : s<M := by rw [shp]; have := pr.one_lt; nlinarith
  have sm : s∣M := ⟨r,shp⟩
  have os : orderOf (q:ZMod r)∣s := by rw [ord]; exact dvd_mul_left t (r^l)
  have zpow := orderOf_dvd_iff_pow_eq_one.mp os
  have xbig : 1<q^s := one_lt_pow₀ qb sp.ne'
  have powmod : r∣q^s-1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub (by omega : 1≤q^s),Nat.cast_pow,Nat.cast_one,zpow,sub_self]
  have nonzero : ¬r∣q^s := by
    intro bad
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr bad
    rw [Nat.cast_pow,zpow] at z
    exact one_ne_zero z
  have lte := padicValNat.pow_sub_pow (x:=q^s) (y:=1) odd xbig powmod nonzero pr.ne_zero
  have value_eq : (q^M-1).factorization r=(q^s-1).factorization r+1 := by
    have k : (q^M-1).factorization r=(q^s-1).factorization r+r.factorization r := by
      rw [shp,pow_mul]
      simpa only [Nat.factorization_def _ pr,one_pow] using lte
    simpa only [pr.factorization_self] using k
  have dvd := cycl_div qb.le sm sl
  have dn : q^s-1≠0 := by omega
  have mhigh : 1<q^M := one_lt_pow₀ qb Mpos.ne'
  have cn := Cpos.ne'
  have limit := ((Nat.factorization_le_iff_dvd (Nat.mul_ne_zero dn cn) (by omega : q^M-1≠0)).mpr dvd) r
  rw [Nat.factorization_mul dn cn,Finsupp.add_apply,value_eq] at limit
  omega

end PrimitiveExponentIndices
namespace PrimitiveExponentIndices

open Polynomial

/-- For bases at least three, a cyclotomic index with an odd prime divisor
has a prime divisor of its value at which the base has the full index order. -/
theorem primitive_index {q M : ℕ} (qb : 3≤q) (Mg : 1<M)
    (oddFactor : ∃s : ℕ,s.Prime ∧ s≠2 ∧ s∣M) :
    ∃r : ℕ,r.Prime ∧ r∣((cyclotomic M ℤ).eval (q:ℤ)).natAbs ∧ ¬r∣M ∧ orderOf (q:ZMod r)=M := by
  classical
  have Mp : 0<M := by omega
  have bound := sub_one_pow_totient_lt_natAbs_cyclotomic_eval Mg (by omega : q≠1)
  have low := sub_one_lt_natAbs_cyclotomic_eval Mg (by omega : q≠1)
  change _<((cyclotomic M ℤ).eval (q:ℤ)).natAbs at bound low
  have vp : 1<((cyclotomic M ℤ).eval (q:ℤ)).natAbs := by omega
  have candidate : ∃r : ℕ,r.Prime ∧ r∣((cyclotomic M ℤ).eval (q:ℤ)).natAbs ∧ ¬r∣M := by
    by_contra none
    have all (p : ℕ) (pp : p.Prime) (pv : p∣((cyclotomic M ℤ).eval (q:ℤ)).natAbs) : p∣M := by
      by_contra nd
      exact none ⟨p,pp,pv,nd⟩
    let r := (((cyclotomic M ℤ).eval (q:ℤ)).natAbs).minFac
    have pr : r.Prime := Nat.minFac_prime (by omega)
    have rd : r∣((cyclotomic M ℤ).eval (q:ℤ)).natAbs := Nat.minFac_dvd _
    have rM := all r pr rd
    have r2 : r≠2 := by
      intro eq
      obtain ⟨s,ps,s2,sM⟩ := oddFactor
      have lt := largest Mp pr rd ps sM (by omega)
      have := ps.two_le
      omega
    have val := simple_bad (by omega : 1<q) Mp pr (pr.odd_of_ne_two r2) rM rd (by omega)
    have tot := Nat.totient_dvd_of_dvd rM
    rw [Nat.totient_prime pr] at tot
    have tl := Nat.le_of_dvd (Nat.totient_pos.mpr Mp) tot
    have ab : r<((cyclotomic M ℤ).eval (q:ℤ)).natAbs := calc
      r ≤ 2^(r-1) := by have := Nat.lt_two_pow_self (n:=r-1); have := pr.one_lt; omega
      _ ≤ (q-1)^(r-1) := Nat.pow_le_pow_left (by omega : 2≤q-1) _
      _ ≤ (q-1)^M.totient := Nat.pow_le_pow_right (by omega) tl
      _ < _ := bound
    obtain ⟨y,eq⟩ := rd
    have yg : 1<y := by
      by_contra! sm
      have u := Nat.mul_le_mul_left r sm
      rw [mul_one,←eq] at u
      omega
    let s := y.minFac
    have ps : s.Prime := Nat.minFac_prime (by omega)
    have sy : s∣y := Nat.minFac_dvd _
    have sv : s∣((cyclotomic M ℤ).eval (q:ℤ)).natAbs := eq ▸ sy.mul_left _
    have sM := all s ps sv
    have same : s=r := by
      by_contra different
      have l1 := largest Mp pr (show r∣((cyclotomic M ℤ).eval (q:ℤ)).natAbs from Nat.minFac_dvd _) ps sM different
      have l2 := largest Mp ps sv pr rM (fun h => different h.symm)
      omega
    have ry : r∣y := same ▸ sy
    have sq : r^2∣((cyclotomic M ℤ).eval (q:ℤ)).natAbs := by rw [eq,pow_two]; exact Nat.mul_dvd_mul_left _ ry
    have twice := (pr.pow_dvd_iff_le_factorization (by omega : ((cyclotomic M ℤ).eval (q:ℤ)).natAbs≠0)).mp sq
    omega
  obtain ⟨r,pr,rd,nd⟩ := candidate
  let _ : Fact r.Prime := ⟨pr⟩
  let _ : NeZero (M : ZMod r) := ⟨fun zero => nd ((ZMod.natCast_eq_zero_iff _ _).mp zero)⟩
  have root := isRoot_cyclotomic_iff.mp (root_of_dvd rd)
  exact ⟨r,pr,rd,nd,root.eq_orderOf.symm⟩

/-- Every odd divisor greater than one supplies a prime whose order on -q
is exactly that divisor, hence different odd divisors have different witnesses. -/
theorem odd_index {q m : ℕ} (qb : 3≤q) (mlarge : 1 < m) (mo : Odd m) :
    ∃r : ℕ,r.Prime ∧ r≠2 ∧ r≠q ∧ ¬r∣q+1 ∧ r∣1+q^m ∧
      orderOf (q:ZMod r)=2*m ∧ orderOf (-(q:ZMod r))=m := by
  obtain ⟨s,ps,sm⟩ := Nat.exists_prime_and_dvd (by omega : m≠1)
  have ns : s≠2 := by rintro rfl; exact mo.not_two_dvd_nat sm
  obtain ⟨r,pr,_,away,ord⟩ := primitive_index qb (by omega : 1<2*m)
    ⟨s,ps,ns,sm.trans (dvd_mul_left _ _)⟩
  let _ : Fact r.Prime := ⟨pr⟩
  have r2 : r≠2 := by rintro rfl; exact away (dvd_mul_right _ _)
  have full := pow_orderOf_eq_one (q:ZMod r)
  rw [ord] at full
  have square : ((q:ZMod r)^m)^2=1 := by rw [←pow_mul,mul_comm m 2]; exact full
  have noone : (q:ZMod r)^m≠1 := by
    intro one
    have div := orderOf_dvd_of_pow_eq_one one
    rw [ord] at div
    have := Nat.le_of_dvd (by omega : 0 < m) div
    omega
  have half := (sq_eq_one_iff.mp square).resolve_left noone
  have dv : r∣1+q^m := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_pow,half,add_neg_cancel]
  have rq : r≠q := by
    rintro rfl
    have pwr := dvd_pow_self r (by omega : m≠0)
    exact pr.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_left pwr).mp dv))
  have power : (-(q:ZMod r))^m=1 := by rw [mo.neg_pow,half,neg_neg]
  have divides := orderOf_dvd_of_pow_eq_one power
  let z := orderOf (-(q:ZMod r))
  have done_pow : (-(q:ZMod r))^z=1 := pow_orderOf_eq_one _
  have double_pow : (q:ZMod r)^(2*z)=1 := calc
    _ = (-(q:ZMod r))^(2*z) := (Even.neg_pow (by exact ⟨z,by omega⟩ : Even (2*z)) _).symm
    _ = ((-(q:ZMod r))^z)^2 := by rw [←pow_mul,mul_comm z 2]
    _ = 1 := by rw [done_pow,one_pow]
  have back := orderOf_dvd_of_pow_eq_one double_pow
  rw [ord] at back
  have zd : m∣z := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) back
  have zo : orderOf (-(q:ZMod r))=m := Nat.dvd_antisymm divides zd
  have base : ¬r∣q+1 := by
    intro rb
    have zero : (q:ZMod r)+1=0 := by simpa using (ZMod.natCast_eq_zero_iff _ _).mpr rb
    have one : -(q:ZMod r)=1 := by linear_combination -zero
    rw [one,orderOf_one] at zo
    omega
  exact ⟨r,pr,r2,rq,base,dv,ord,zo⟩

end PrimitiveExponentIndices
namespace PrimitiveExponentIndices
/-- Raising a monoid element to successive squares strips exactly the
corresponding powers of two whenever the resulting order is even. -/
private theorem lift_binary_order {G : Type*} [Monoid G] (t : ℕ) (x : G)
    (even : 2∣orderOf (x^(2^t))) : orderOf x=2^t*orderOf (x^(2^t)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    let z := x^(2^t)
    have sq : x^(2^(t+1))=z^2 := by dsimp [z]; rw [pow_succ,pow_mul]
    have ev2 : 2∣orderOf (z^2) := sq ▸ even
    have evz := ev2.trans (orderOf_pow_dvd 2)
    have old := ih evz
    have f : orderOf (z^2)=orderOf z/2 := orderOf_pow_of_dvd (by decide) evz
    calc orderOf x = 2^t*orderOf z := old
         _ = 2^t*(orderOf (z^2)*2) := by rw [f,Nat.div_mul_cancel evz]
         _ = 2^(t+1)*orderOf (x^(2^(t+1))) := by rw [sq,pow_succ]; ring

/-- Every odd divisor of the odd part of the binary exponent has a different
prime at which the order of 2 includes the whole two-primary part. -/
theorem dyadic_index {t m : ℕ} (tp : 0<t) (mo : Odd m) :
    ∃r : ℕ,r.Prime ∧ r≠2 ∧ r∣1+2^(2^t*m) ∧
      orderOf (2:ZMod r)=2^(t+1)*m ∧ 2^(t+1)*m∣r-1 ∧ 2^(t+1)*m+1≤r := by
  let B := 2^(2^t)
  have ktwo : 2≤2^t := Nat.le_self_pow tp.ne' 2
  have big : 3≤B := le_trans (by decide : 3≤2^2) (Nat.pow_le_pow_right (by decide) ktwo)
  have witness : ∃r : ℕ,r.Prime ∧ r≠2 ∧ r∣1+B^m ∧ orderOf (B:ZMod r)=2*m := by
    by_cases one : m=1
    · subst m
      obtain ⟨r,pr,rd⟩ := Nat.exists_prime_and_dvd (by omega : B+1≠1)
      have baseEven : 2∣B := dvd_pow_self 2 (by omega)
      have r2 : r≠2 := by rintro rfl; omega
      let _ : Fact r.Prime := ⟨pr⟩
      have zero : (B:ZMod r)+1=0 := by simpa using (ZMod.natCast_eq_zero_iff _ _).mpr rd
      have neg : (B:ZMod r)=-1 := eq_neg_of_add_eq_zero_left zero
      have anti : (B:ZMod r)≠1 := by
        intro same
        have z : (2:ZMod r)=0 := by linear_combination zero-same
        exact r2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp
          ((ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using z)))
      have order : orderOf (B:ZMod r)=2^(0+1) := orderOf_eq_prime_pow (p:=2) (n:=0)
        (by simpa only [pow_zero,pow_one] using anti) (by rw [neg]; norm_num)
      exact ⟨r,pr,r2,by simpa only [pow_one,add_comm] using rd,by simpa using order⟩
    · obtain ⟨r,pr,r2,_,_,rd,ord,_⟩ := odd_index big (by have := mo.pos; omega) mo
      exact ⟨r,pr,r2,rd,ord⟩
  obtain ⟨r,pr,r2,rd,ord⟩ := witness
  let _ : Fact r.Prime := ⟨pr⟩
  have orderB : orderOf ((2:ZMod r)^(2^t))=2*m := by
    simpa only [B,Nat.cast_pow,Nat.cast_ofNat] using ord
  have even : 2∣orderOf ((2:ZMod r)^(2^t)) := by rw [orderB]; exact dvd_mul_right _ _
  have all := lift_binary_order t (2:ZMod r) even
  rw [orderB] at all
  have order : orderOf (2:ZMod r)=2^(t+1)*m := by rw [all,pow_succ]; ring
  have nonzero : (2:ZMod r)≠0 := by
    intro zero
    exact r2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using zero)))
  have divides := ZMod.orderOf_dvd_card_sub_one nonzero
  rw [order] at divides
  have ge := Nat.le_of_dvd (by have := pr.one_lt; omega : 0<r-1) divides
  have rs : r∣1+2^(2^t*m) := by simpa only [B,←pow_mul] using rd
  exact ⟨r,pr,r2,rs,order,divides,by have := pr.one_lt; omega⟩

end PrimitiveExponentIndices


namespace E11CompositeOffset
open Polynomial Finset
/-- For odd m, the divisors of 2m outside m are precisely twice the divisors of m. -/
private theorem double_divisors {m : ℕ} (hm : Odd m) :
    (2*m).divisors \ m.divisors = m.divisors.image (2 * ·) := by
  have hm0 : m ≠ 0 := (by obtain ⟨k, hk⟩ := hm; omega)
  ext k
  constructor
  · intro hk
    rcases Finset.mem_sdiff.mp hk with ⟨hk, hn⟩
    have hkd := (Nat.mem_divisors.mp hk).1
    have he : Even k := by
      by_contra h
      have hc : k.Coprime 2 := Nat.coprime_two_right.mpr (Nat.not_even_iff_odd.mp h)
      exact hn (Nat.mem_divisors.mpr ⟨hc.dvd_of_dvd_mul_left hkd, hm0⟩)
    obtain ⟨r, hr⟩ := he
    have hr' : k = 2*r := by omega
    rw [hr'] at hkd
    exact Finset.mem_image.mpr ⟨r, Nat.mem_divisors.mpr
      ⟨Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hkd, hm0⟩, hr'.symm⟩
  · intro hk
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hk
    refine Finset.mem_sdiff.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul_left 2 (Nat.mem_divisors.mp hd).1, by omega⟩, ?_⟩
    intro h
    exact hm.not_two_dvd_nat ((dvd_mul_right 2 d).trans (Nat.mem_divisors.mp h).1)

/-- The plus-one factorization indexed by all divisors of an odd exponent. -/
theorem cyclotomic_plus_one_product {m : ℕ} (hm : Odd m) (q : ℕ) (hq : 1 < q) :
    (∏ d ∈ m.divisors, ((cyclotomic (2*d) ℤ).eval (q : ℤ)).natAbs) = q^m+1 := by
  have hm0 : m ≠ 0 := (by obtain ⟨k, hk⟩ := hm; omega)
  have h := X_pow_sub_one_mul_prod_cyclotomic_eq_X_pow_sub_one_of_dvd ℤ
    (d := m) (n := 2*m) (dvd_mul_left _ _) (by omega)
  rw [double_divisors hm, Finset.prod_image (by intro i _ j _ e; change 2*i = 2*j at e; omega)] at h
  apply_fun Polynomial.eval (q : ℤ) at h
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_prod] at h
  rw [mul_comm 2 m, pow_mul, pow_two] at h
  have hq' : (1:ℤ) < q := by exact_mod_cast hq
  have hpos : 0 < (q:ℤ)^m-1 := by
    have := one_lt_pow₀ hq' hm0
    omega
  have eq : (∏ d ∈ m.divisors, (cyclotomic (2*d) ℤ).eval (q : ℤ)) = (q:ℤ)^m+1 := by
    apply mul_left_cancel₀ (ne_of_gt hpos)
    linear_combination h
  have habs := congrArg Int.natAbs eq
  rw [← Int.natAbsHom_apply, map_prod] at habs
  simpa only [Int.natAbsHom_apply, ← Nat.cast_one (R := ℤ), ← Nat.cast_pow, ← Nat.cast_add, Int.natAbs_natCast] using habs

theorem square_divides_of_exponent {p b e : ℕ} (hp : p.Prime) (odd : Odd p)
    (exp : p ∣ e) (hit : p ∣ b^e+1) : p^2 ∣ b^e+1 := by
  let fact : Fact p.Prime := ⟨hp⟩
  obtain ⟨k,rfl⟩ := exp
  let y := b^k
  have eq : b^(p*k) = y^p := by rw [Nat.mul_comm p k,pow_mul]
  rw [eq] at hit ⊢
  have divides : p ∣ y+1 := by
    have zero := (ZMod.natCast_eq_zero_iff _ p).mpr hit
    push_cast at zero
    rw [ZMod.pow_card] at zero
    exact (ZMod.natCast_eq_zero_iff _ p).mp (by push_cast; exact zero)
  have avoids : ¬ p ∣ y := fun py => hp.not_dvd_one ((Nat.dvd_add_right py).mp divides)
  have lte := padicValNat.pow_add_pow (x:=y) (y:=1) odd divides avoids odd
  rw [one_pow, padicValNat_self] at lte
  apply (padicValNat_dvd_iff_le (by positivity : y^p+1 ≠ 0)).mpr
  rw [lte]
  exact Nat.add_le_add_right (one_le_padicValNat_of_dvd (by positivity) divides) 1


end E11CompositeOffset



namespace E11CompositeOffset
open Finset

theorem source_squarefree {q r : ℕ} {T : Finset ℕ} (qp : q.Prime) (qn : q∉T)
    (tp : ∀p∈T,p.Prime) (dr : r∣∏p∈T,p) :
    ∀z : ℕ,z.Prime → ¬z*z∣q*r := by
  let K := insert q T
  have pr (p : ℕ) (h : p∈K) : p.Prime := by
    rcases mem_insert.mp h with h|h
    · exact h ▸ qp
    · exact tp p h
  have qr : q*r∣∏p∈K,p := by rw [show K=insert q T by rfl,prod_insert qn]; exact Nat.mul_dvd_mul_left q dr
  have pos : ∀p∈K,p≠0 := fun p h => (pr p h).ne_zero
  have pn : (∏p∈K,p)≠0 := Finset.prod_ne_zero_iff.mpr pos
  intro z zp d
  have factor : (∏p∈K,p).factorization z=if z∈K then 1 else 0 := by
    calc _=∑p∈K,p.factorization z := Nat.factorization_prod_apply pos
         _=∑p∈K,if p=z then 1 else 0 := by
           apply sum_congr rfl
           intro p h
           rw [(pr p h).factorization,Finsupp.single_apply]
         _=_ := by simp
  have val := (zp.pow_dvd_iff_le_factorization pn).mp (show z^2∣∏p∈K,p by simpa only [pow_two] using d.trans qr)
  rw [factor] at val
  split at val <;> omega

private theorem negative_prime {N : ℕ} (res : N%3=2) : ∃p : ℕ,p.Prime ∧ p∣N ∧ p%3=2 := by
  by_contra! none
  have all (p : ℕ) (h : p∈N.primeFactorsList) : p%3=1 := by
    have pp:=Nat.prime_of_mem_primeFactorsList h
    have pd:=Nat.dvd_of_mem_primeFactorsList h
    have no:=none p pp pd
    have nz : p%3≠0 := fun z => (show ¬3∣N by omega) ((Nat.dvd_of_mod_eq_zero z).trans pd)
    omega
  have prodOne (L : List ℕ) (good : ∀x∈L,x%3=1) : L.prod%3=1 := by
    induction L with
    | nil => decide
    | cons x L ih => rw [List.prod_cons,Nat.mul_mod,good x (by simp),ih (fun t h => good t (by simp [h]))]
  have eq:=prodOne _ all
  rw [Nat.prod_primeFactorsList (by omega : N≠0)] at eq
  omega

end E11CompositeOffset


namespace E11CompositeOffset
open Polynomial Finset

private theorem composite_index_eval {d : ℕ} (doo : Odd d) (dl : 1<d) :
    (cyclotomic (2*d) (ZMod 3)).eval 1 = 1 := by
  apply eval_one_cyclotomic_not_prime_pow
  intro p pp k eq
  obtain ⟨z,zp,zd⟩:=Nat.exists_prime_and_dvd (by omega : d≠1)
  have z2 : z≠2 := by rintro rfl; exact doo.not_two_dvd_nat zd
  have dp : 2∣p^k := eq ▸ dvd_mul_right _ _
  have zp' : z∣p^k := eq ▸ zd.trans (dvd_mul_left _ _)
  have same := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pp).mp (Nat.prime_two.dvd_of_dvd_pow dp)
  have also := (Nat.prime_dvd_prime_iff_eq zp pp).mp (zp.dvd_of_dvd_pow zp')
  exact z2 (also.trans same.symm)

private theorem layer_mod_three {x d : ℕ} (big : 1<x) (xm : x%3=1) (doo : Odd d) (dl : 1<d) :
    ((cyclotomic (2*d) ℤ).eval (x:ℤ)).natAbs % 3=1 := by
  let R := ((cyclotomic (2*d) ℤ).eval (x:ℤ)).natAbs
  have hp := (cyclotomic_pos' (2*d) (show (1:ℤ)<x by exact_mod_cast big)).le
  have er : (R:ℤ)=(cyclotomic (2*d) ℤ).eval (x:ℤ) := by
    dsimp only [R]; rw [Int.natCast_natAbs,abs_of_nonneg hp]
  have castX : (x:ZMod 3)=1 := by
    apply (ZMod.natCast_eq_natCast_iff x 1 3).mpr
    exact xm
  have castR : (R:ZMod 3)=1 := by
    have h : (cyclotomic (2*d) (ZMod 3)).eval (x:ZMod 3) =
        (((cyclotomic (2*d) ℤ).eval (x:ℤ):ℤ):ZMod 3) := by
      simpa using cyclotomic.eval_apply (x:ℤ) (2*d) (Int.castRingHom (ZMod 3))
    change (R:ZMod 3)=_
    rw [show (R:ZMod 3) = ((R:ℤ):ZMod 3) by norm_cast,er]
    rw [←h,castX]
    exact composite_index_eval doo dl
  exact (ZMod.natCast_eq_natCast_iff R 1 3).mp (by simpa using castR)

/-- Within each non-base cyclotomic factor, a prime equal to two modulo
three has a second such prime of exactly the same multiplicative order. -/
theorem layer_twin {x u q r : ℕ} (big : 1<x) (xe : Even x) (xm : x%3=1) (uo : Odd u)
    (qp : q.Prime) (qmod : q%3=2) (prod : q*r=x^u+1)
    (square : ∀z : ℕ,z.Prime → ¬z*z∣q*r) (off : ¬q∣x+1) :
    ∃ d w : ℕ,d∈u.divisors ∧ 1<d ∧ w.Prime ∧ w≠q ∧ w%3=2 ∧ w∣r ∧ ¬w∣x+1 ∧
      orderOf (x:ZMod q)=2*d ∧ orderOf (x:ZMod w)=2*d := by
  let F (d : ℕ) := ((cyclotomic (2*d) ℤ).eval (x:ℤ)).natAbs
  have factors : (∏ d∈u.divisors,F d)=q*r := (cyclotomic_plus_one_product uo x big).trans prod.symm
  have qd : q∣∏ d∈u.divisors,F d := factors ▸ dvd_mul_right _ _
  obtain ⟨d,du,dq⟩ := (Prime.dvd_finsetProd_iff qp.prime _).mp qd
  have du' := (Nat.mem_divisors.mp du).1
  have oddD := uo.of_dvd_nat du'
  have dl : 1<d := by
    have pos:=Nat.pos_of_mem_divisors du
    by_contra! le
    have : d=1 := by omega
    subst d
    apply off
    simpa only [F,mul_one,cyclotomic_two,eval_add,eval_X,eval_one,←Nat.cast_add_one,Int.natAbs_natCast] using dq
  have block : F d∣q*r := factors ▸ dvd_prod_of_mem F du
  obtain ⟨C,eq⟩:=dq
  have modC := layer_mod_three big xm oddD dl
  change F d%3=1 at modC
  rw [eq,Nat.mul_mod,qmod] at modC
  obtain ⟨w,wp,wc,wm⟩:=negative_prime (show C%3=2 by omega)
  have wF : w∣F d := eq ▸ wc.mul_left q
  have wq : w≠q := by
    rintro rfl
    exact square w qp ((show w*w∣F d by rw [eq]; exact Nat.mul_dvd_mul_left w wc).trans block)
  have wr : w∣r := (wp.dvd_mul.mp (wF.trans block)).resolve_left
    (fun h=>wq ((Nat.prime_dvd_prime_iff_eq wp qp).mp h))
  have exactOrder (p : ℕ) (pp : p.Prime) (pd : p∣F d) : orderOf (x:ZMod p)=2*d := by
    let _ : Fact p.Prime := ⟨pp⟩
    have intoN : p∣x^u+1 := prod ▸ pd.trans block
    have p2 : p≠2 := by
      rintro rfl
      have xd : 2∣x^u := (even_iff_two_dvd.mp xe).trans (dvd_pow_self x uo.pos.ne')
      exact (by omega : ¬2∣x^u+1) intoN
    have pu : ¬p∣u := by
      intro h
      have sq:=square_divides_of_exponent pp (pp.odd_of_ne_two p2) h intoN
      exact square p pp (prod ▸ (show p*p∣x^u+1 by simpa only [pow_two] using sq))
    have away : ¬p∣2*d := by
      intro h
      rcases pp.dvd_mul.mp h with h|h
      · exact p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h)
      · exact pu (h.trans du')
    let _ : NeZero ((2*d:ℕ):ZMod p) := ⟨fun z => away ((ZMod.natCast_eq_zero_iff _ _).mp z)⟩
    have root := isRoot_cyclotomic_iff.mp (PrimitiveExponentIndices.root_of_dvd (M:=2*d) (q:=x) pd)
    exact root.eq_orderOf.symm
  have worder:=exactOrder w wp wF
  have woff : ¬w∣x+1 := by
    intro h
    let _ : Fact w.Prime := ⟨wp⟩
    have zero : (x:ZMod w)+1=0 := by simpa using (ZMod.natCast_eq_zero_iff _ _).mpr h
    have pow : (x:ZMod w)^2=1 := by rw [eq_neg_of_add_eq_zero_left zero]; norm_num
    have small:=orderOf_dvd_of_pow_eq_one pow
    rw [worder] at small
    have := Nat.le_of_dvd (by decide : 0<2) small
    omega
  exact ⟨d,w,du,dl,wp,wq,wm,wr,woff,exactOrder q qp (eq ▸ dvd_mul_right _ _),worder⟩

end E11CompositeOffset


namespace E11CompositeOffset
open Finset

private theorem powers_at_even_index {s : ℕ} (sp : 0<s) :
    1<2^(2^s) ∧ Even (2^(2^s)) ∧ 2^(2^s)%3=1 := by
  have ng : (2^s:ℕ)≠0 := by positivity
  have ev : Even (2^s) := even_iff_two_dvd.mpr (dvd_pow_self 2 sp.ne')
  obtain ⟨t,eq⟩:=ev
  refine ⟨one_lt_pow₀ (by decide) ng,even_iff_two_dvd.mpr (dvd_pow_self 2 ng),?_⟩
  rw [show 2^s=2*t by omega,pow_mul,Nat.pow_mod]
  norm_num

private theorem lift_order {p s d : ℕ} (h : orderOf ((2^(2^s):ℕ):ZMod p)=2*d) :
    orderOf (2:ZMod p)=2^(s+1)*d := by
  have ord : orderOf ((2:ZMod p)^(2^s))=2*d := by simpa only [Nat.cast_pow,Nat.cast_ofNat] using h
  have ev : 2∣orderOf ((2:ZMod p)^(2^s)) := by rw [ord]; exact dvd_mul_right _ _
  rw [PrimitiveExponentIndices.lift_binary_order s (2:ZMod p) ev,ord,pow_succ]
  ring

private theorem card_of_paired_fibres (U A : Finset ℕ) (tag : ℕ→ℕ) (z : ℕ)
    (zu : z∉U) (za : z∈A) (inc : U⊆A) (small : A.card≤8)
    (twin : ∀p∈U,∃w∈U,w≠p ∧ tag w=tag p) : (U.image tag).card≤3 := by
  classical
  let D := U.image tag
  have many (d : ℕ) (hd : d∈D) : 2≤(U.filter (fun p=>tag p=d)).card := by
    obtain ⟨p,hp,eq⟩:=mem_image.mp hd
    obtain ⟨w,hw,ne,same⟩:=twin p hp
    exact one_lt_card.mpr ⟨w,mem_filter.mpr ⟨hw,same.trans eq⟩,p,mem_filter.mpr ⟨hp,eq⟩,ne⟩
  have leaves : D.card*2≤U.card := calc
    D.card*2=∑_d∈D,2 := by simp
    _≤∑d∈D,(U.filter (fun p=>tag p=d)).card := sum_le_sum many
    _=U.card := (card_eq_sum_card_fiberwise (f:=tag) (s:=U) (t:=D)
      (fun p hp=>mem_image_of_mem tag hp)).symm
  have uL : (insert z U).card≤A.card := card_le_card (insert_subset za inc)
  rw [card_insert_of_notMem zu] at uL
  change D.card≤3
  omega

/-- The fixed factor 3^8 can pay for at most three distinct non-base
multiplicative orders carried by source primes equal to two modulo three. -/
theorem binary_negative_strata {a s u : ℕ} {Q : Finset ℕ} (sp : 0<s) (uo : Odd u)
    (ash : a=2^s*u) (square : ∀p : ℕ,p.Prime → ¬p*p∣2^a+1)
    (covered : ∀p∈(2^a+1).primeFactors,p∈Q) (budget : ∑p∈Q,(p+1).factorization 3≤8) :
    let U := (2^a+1).primeFactors.filter (fun p => p%3=2 ∧ ¬p∣2^(2^s)+1)
    (U.image (fun p=>orderOf (2:ZMod p))).card≤3 ∧
      ∀p∈U,∃d∈u.divisors,∃w∈U,1<d ∧ w≠p ∧
        orderOf (2:ZMod p)=2^(s+1)*d ∧ orderOf (2:ZMod w)=2^(s+1)*d := by
  classical
  intro U
  let X := 2^(2^s)
  let A := Q.filter (fun p=>p%3=2)
  obtain ⟨xg,xe,xm⟩:=powers_at_even_index sp
  have factor : 2^a+1=X^u+1 := by rw [ash,pow_mul]
  have one (p : ℕ) (h : p∈A) : 1≤(p+1).factorization 3 := by
    have m: p%3=2 := (mem_filter.mp h).2
    exact Nat.prime_three.factorization_pos_of_dvd (by omega) (by omega)
  have Ac : A.card≤8 := calc
    A.card = ∑p∈A,1 := by simp
    _≤∑p∈A,(p+1).factorization 3 := sum_le_sum one
    _≤∑p∈Q,(p+1).factorization 3 := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros;omega)
    _≤8 := budget
  have inj : U⊆A := by
    intro p hp
    obtain ⟨pm,nr,_⟩:=mem_filter.mp hp
    exact mem_filter.mpr ⟨covered p pm,nr⟩
  have xdiv : X+1∣2^a+1 := by rw [factor]; simpa only [one_pow] using uo.nat_add_dvd_pow_add_pow X 1
  have xres : (X+1)%3=2 := by omega
  obtain ⟨z,zp,dz,zm⟩:=negative_prime xres
  have zmemb : z∈(2^a+1).primeFactors := Nat.mem_primeFactors.mpr ⟨zp,dz.trans xdiv,by omega⟩
  have za : z∈A := mem_filter.mpr ⟨covered z zmemb,zm⟩
  have zu : z∉U := fun h=>(mem_filter.mp h).2.2 dz
  have twins (p : ℕ) (hp : p∈U) : ∃d∈u.divisors,∃w∈U,1<d ∧ w≠p ∧
      orderOf (2:ZMod p)=2^(s+1)*d ∧ orderOf (2:ZMod w)=2^(s+1)*d := by
    obtain ⟨pm,pres,poff⟩:=mem_filter.mp hp
    have pp:=Nat.prime_of_mem_primeFactors pm
    obtain ⟨r,eq⟩:=Nat.dvd_of_mem_primeFactors pm
    have prod : p*r=X^u+1 := eq.symm.trans factor
    obtain ⟨d,w,du,dl,wp,ne,wm,wr,woff,po,wo⟩:=
      layer_twin xg xe xm uo pp pres prod (fun z zp=>eq ▸ square z zp) poff
    have wsrc : w∈(2^a+1).primeFactors := Nat.mem_primeFactors.mpr
      ⟨wp,eq ▸ wr.mul_left p,by omega⟩
    exact ⟨d,du,w,mem_filter.mpr ⟨wsrc,wm,woff⟩,dl,ne,lift_order po,lift_order wo⟩
  refine ⟨card_of_paired_fibres U A _ z zu za inj Ac ?_,twins⟩
  intro p hp
  obtain ⟨d,_,w,hw,_,ne,po,wo⟩:=twins p hp
  exact ⟨w,hw,ne,wo.trans po.symm⟩

end E11CompositeOffset



namespace E11CompositeOffset

private theorem proper_semiprime_divisor {q r d : ℕ} (qp : q.Prime) (rp : r.Prime)
    (div : d∣q*r) (one : 1<d) (less : d<q*r) : d=q ∨ d=r := by
  obtain ⟨p,pp,dp⟩ := Nat.exists_prime_and_dvd (show d≠1 by omega)
  have pdiv := pp.dvd_mul.mp (dp.trans div)
  rcases pdiv with pq|pr
  · have pq := (Nat.prime_dvd_prime_iff_eq pp qp).mp pq
    subst p
    obtain ⟨u,eq⟩ := dp
    have ur : u∣r := Nat.dvd_of_mul_dvd_mul_left qp.pos (eq ▸ div)
    rcases rp.eq_one_or_self_of_dvd u ur with h|h
    · exact Or.inl (by simpa [h] using eq)
    · rw [eq,h] at less; exact (lt_irrefl _ less).elim
  · have pr := (Nat.prime_dvd_prime_iff_eq pp rp).mp pr
    subst p
    obtain ⟨u,eq⟩ := dp
    have uq : u∣q := Nat.dvd_of_mul_dvd_mul_left rp.pos (show r*u∣r*q by
      rw [←eq,Nat.mul_comm r q]; exact div)
    rcases qp.eq_one_or_self_of_dvd u uq with h|h
    · exact Or.inr (by simpa [h] using eq)
    · rw [eq,h,Nat.mul_comm r q] at less; exact (lt_irrefl _ less).elim

private theorem chain_forbidden {x d e q r : ℕ} (xp : 1<x) (dp : 1<d) (ep : 1<e)
    (od : Odd d) (oe : Odd e) (qp : q.Prime) (rp : r.Prime)
    (eq : q*r=(x^d)^e+1) : False := by
  have cd : x+1∣x^d+1 := by simpa only [one_pow] using od.nat_add_dvd_pow_add_pow x 1
  have ce : x^d+1∣(x^d)^e+1 := by simpa only [one_pow] using oe.nat_add_dvd_pow_add_pow (x^d) 1
  have lt : x<x^d := by simpa only [pow_one] using Nat.pow_lt_pow_right xp dp
  have lt2 : x^d<(x^d)^e := by simpa only [pow_one] using Nat.pow_lt_pow_right (show 1<x^d by omega) ep
  rw [←eq] at ce
  have h1:=proper_semiprime_divisor qp rp (cd.trans ce) (by omega) (by omega)
  have h2:=proper_semiprime_divisor qp rp ce (by omega) (by omega)
  have pA : (x+1).Prime := h1.elim (fun h => h ▸ qp) (fun h => h ▸ rp)
  have pB : (x^d+1).Prime := h2.elim (fun h => h ▸ qp) (fun h => h ▸ rp)
  have := (Nat.prime_dvd_prime_iff_eq pA pB).mp cd
  omega

theorem semiprime_odd_part {a u g q r : ℕ} (gp : 0<g) (ou : Odd u)
    (shape : a=g*u) (qp : q.Prime) (rp : r.Prime) (source : q*r=2^a+1) :
    u=1 ∨ u.Prime := by
  by_contra! h
  obtain ⟨d,dp,du⟩:=Nat.exists_prime_and_dvd h.1
  obtain ⟨e,de⟩:=du
  have e1 : 1<e := by
    have ep:=ou.pos
    by_contra! l
    interval_cases e
    · simp at de; omega
    · simp only [mul_one] at de; exact h.2 (de ▸ dp)
  have parity:=Nat.odd_mul.mp (de ▸ ou)
  have xbig : 1<2^g := by exact one_lt_pow₀ (by decide) gp.ne'
  apply chain_forbidden xbig dp.one_lt e1 parity.1 parity.2 qp rp
  simp only [source,shape,de,←pow_mul,Nat.mul_assoc]

theorem prime_base_in_mixed_case {a u g q r : ℕ} (gp : 0<g) (ev : Even g)
    (pu : u.Prime) (ou : Odd u) (shape : a=g*u) (qp : q.Prime) (rp : r.Prime)
    (res : r%3=1) (source : q*r=2^a+1) : q=2^g+1 := by
  have fdiv : 2^g+1∣q*r := by rw [source,shape,pow_mul]; simpa only [one_pow] using ou.nat_add_dvd_pow_add_pow (2^g) 1
  have glt : g<a := by rw [shape]; simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left pu.one_lt gp
  have plt:=Nat.pow_lt_pow_right (by decide : 1<2) glt
  have ppos : 0<(2:ℕ)^g := by positivity
  have choice:=proper_semiprime_divisor qp rp fdiv (by omega) (by omega)
  obtain ⟨v,ve⟩:=ev
  have fr : (2^g+1)%3=2 := by
    rw [show g=2*v by omega,pow_mul,Nat.add_mod,Nat.pow_mod]
    norm_num
  rcases choice with c|c
  · exact c.symm
  · rw [c] at fr; omega

end E11CompositeOffset


namespace E11CompositeOffset
open Finset

theorem dyadic_form {b : ℕ} (hb : Odd b) :
    ∃s u : ℕ,0<s ∧ Odd u ∧ b+1=2^s*u := by
  have pos : 0<b+1 := by omega
  have even : 2∣b+1 := by have := Nat.odd_iff.mp hb; omega
  let s := (b+1).factorization 2
  let u := (b+1)/(2^s)
  have non : ¬2∣u := Nat.not_dvd_ordCompl Nat.prime_two pos.ne'
  exact ⟨s,u,Nat.prime_two.factorization_pos_of_dvd pos.ne' even,
    Nat.odd_iff.mpr (by omega),(Nat.ordProj_mul_ordCompl_eq_self (b+1) 2).symm⟩

theorem source_census {a s u q r : ℕ} (spos : 0<s) (uo : Odd u) (ash : a=2^s*u)
    (qp : q.Prime) (rpos : 0<r) (qr : q*r=2^a+1) :
    (∀d∈u.divisors,∃p∈insert q r.primeFactors,p.Prime ∧ orderOf (2:ZMod p)=2^(s+1)*d ∧
      2^(s+1)*d∣p-1) ∧ u.divisors.card≤(insert q r.primeFactors).card := by
  classical
  have witness (d : ℕ) (hd : d∈u.divisors) :
      ∃p∈insert q r.primeFactors,p.Prime ∧ orderOf (2:ZMod p)=2^(s+1)*d ∧ 2^(s+1)*d∣p-1 := by
    obtain ⟨k,uk⟩:=(Nat.mem_divisors.mp hd).1
    have odds := Nat.odd_mul.mp (uk ▸ uo)
    obtain ⟨p,pp,_,pd,ord,div,_⟩:=PrimitiveExponentIndices.dyadic_index spos odds.1
    have chain : 2^(2^s*d)+1∣2^a+1 := by
      rw [ash,uk,←Nat.mul_assoc,pow_mul (2:ℕ) (2^s*d) k]
      simpa only [one_pow] using odds.2.nat_add_dvd_pow_add_pow (2^(2^s*d)) 1
    have total : p∣q*r := by rw [qr]; exact (show p∣2^(2^s*d)+1 by simpa only [add_comm] using pd).trans chain
    have mem : p∈insert q r.primeFactors := by
      rcases pp.dvd_mul.mp total with h|h
      · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq pp qp).mp h))
      · exact mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨pp,h,rpos.ne'⟩)
    exact ⟨p,mem,pp,ord,div⟩
  refine ⟨witness,?_⟩
  let tag (d : ℕ) := if hd : d∈u.divisors then (witness d hd).choose else 0
  have label (d : ℕ) (hd : d∈u.divisors) :
      tag d∈insert q r.primeFactors ∧ orderOf (2:ZMod (tag d))=2^(s+1)*d := by
    have eq : tag d=(witness d hd).choose := dif_pos hd
    rw [eq]
    exact ⟨(witness d hd).choose_spec.1,(witness d hd).choose_spec.2.2.1⟩
  have count : u.divisors.card≤(insert q r.primeFactors).card := by
    apply card_le_card_of_injOn tag (fun d hd => (label d hd).1)
    intro j hj k hk eq
    have ord := (label k hk).2
    rw [←eq] at ord
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^(s+1)) ((label j hj).2.symm.trans ord)
  exact count

theorem base_exact_order {p s : ℕ} (pp : p.Prime) (p2 : p≠2) (div : p∣2^(2^s)+1) :
    orderOf (2:ZMod p)=2^(s+1) := by
  let _ : Fact p.Prime := ⟨pp⟩
  have zero : (2:ZMod p)^(2^s)+1=0 := by simpa using (ZMod.natCast_eq_zero_iff _ _).mpr div
  have neg := eq_neg_of_add_eq_zero_left zero
  apply orderOf_eq_prime_pow (p:=2) (n:=s)
  · intro one
    have two : (2:ZMod p)=0 := by linear_combination zero-one
    exact p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using two)))
  · rw [pow_succ,pow_mul,neg]; norm_num

theorem mixed_exact_order {s u q r : ℕ} (sp : 0<s) (uo : Odd u) (up : u.Prime)
    (qp : q.Prime) (q2 : q≠2) (rp : r.Prime) (base : q=2^(2^s)+1) (qr : q*r=2^(2^s*u)+1) :
    orderOf (2:ZMod r)=2^(s+1)*u := by
  have census := (source_census sp uo rfl qp rp.pos qr).1
  obtain ⟨z,hz,_,ord,_⟩:=census u (Nat.mem_divisors.mpr ⟨dvd_refl u,up.ne_zero⟩)
  rw [rp.primeFactors,mem_insert,mem_singleton] at hz
  rcases hz with h|h
  · subst z
    have tmp := base_exact_order qp q2 (show q∣2^(2^s)+1 by rw [←base])
    have eqm : 2^(s+1)*1=2^(s+1)*u := (mul_one _).trans (tmp.symm.trans ord)
    have bad := Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^(s+1)) eqm
    exact False.elim (up.ne_one bad.symm)
  · exact h ▸ ord

end E11CompositeOffset


namespace E11CompositeOffset
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (sum_udiv_eq_sum_proper_add sum_udiv_eq_prod)
theorem realize_explicit {a e : ℕ} (ap : 0 < a) (ep : 2 ≤ e) (P : Finset ℕ)
    (primes : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (balance : (2^a+1)*(3^e+1)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^e*(∏ p ∈ P, p)) :
    ∃ n : ℕ, Erdos1052.IsUnitaryPerfect n ∧ n.factorization 2 = a ∧ n.factorization 3 = e ∧
      (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) ∧ n=2^a*3^e*(∏p∈P,p) ∧
      n.primeFactors=insert 2 (insert 3 P) ∧ (∀p∈P,n.factorization p=1) := by
  classical
  let m := ∏ p ∈ P, p
  let n := 2^a * 3^e * m
  have pos : ∀ p ∈ P, p ≠ 0 := fun p h => (primes p h).1.ne_zero
  have mp : m ≠ 0 := Finset.prod_ne_zero_iff.mpr pos
  have np : n ≠ 0 := mul_ne_zero (by positivity) mp
  have no2 : 2 ∉ P := fun h => by have := (primes 2 h).2; omega
  have no3 : 3 ∉ P := fun h => by have := (primes 3 h).2; omega
  have simpleFactor (q : ℕ) : m.factorization q = if q ∈ P then 1 else 0 := by
    calc
      m.factorization q = ∑ p ∈ P, p.factorization q := Nat.factorization_prod_apply pos
      _ = ∑ p ∈ P, if p = q then 1 else 0 := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [(primes p hp).1.factorization, Finsupp.single_apply]
      _ = _ := by simp
  have fac (q : ℕ) : n.factorization q =
      (if 2 = q then a else 0) + (if 3 = q then e else 0) + (if q ∈ P then 1 else 0) := by
    simp only [n, Nat.factorization_mul (by positivity : 2^a*3^e ≠ 0) mp,
      Nat.factorization_mul (by positivity : 2^a ≠ 0) (by positivity : 3^e ≠ 0),
      Finsupp.add_apply, Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow,
      Finsupp.single_apply, simpleFactor q]
  have fa : n.factorization 2 = a := by simp [fac, no2]
  have fe : n.factorization 3 = e := by simp [fac, no3]
  have fp (p : ℕ) (hp : p ∈ P) : n.factorization p = 1 := by
    have lt := (primes p hp).2
    simp [fac, hp, show 2 ≠ p by omega, show 3 ≠ p by omega]
  have support : n.primeFactors = insert 2 (insert 3 P) := by
    ext q
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, fac]
    by_cases h2 : q = 2
    · subst q; simp [ap.ne',no2]
    by_cases h3 : q = 3
    · subst q; simp [show e ≠ 0 by omega,no3]
    simp [h2,h3,Ne.symm h2,Ne.symm h3]
  have partialProduct : (∏ p ∈ P, (1+p^n.factorization p)) = ∏ p ∈ P, (p+1) := by
    exact Finset.prod_congr rfl (fun p hp => by rw [fp p hp,pow_one,Nat.add_comm])
  have full : (∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n := by
    rw [support, Finset.prod_insert (by simpa using no2), Finset.prod_insert no3,
      fa, fe, partialProduct, Nat.add_comm 1 (2^a), Nat.add_comm 1 (3^e), ← Nat.mul_assoc, balance,
      pow_succ]
    dsimp [n,m]
    ring
  have proper := (sum_udiv_eq_sum_proper_add np).symm.trans ((sum_udiv_eq_prod np).trans full)
  refine ⟨n, ⟨by omega, Nat.pos_of_ne_zero np⟩, fa, fe, ?_, rfl,support,fp⟩
  intro p
  constructor
  · rintro ⟨pp,p2,big⟩
    by_contra p3
    have low := (pp.pow_dvd_iff_le_factorization np).mp big
    rw [fac, if_neg (Ne.symm p2), if_neg (Ne.symm p3)] at low
    split at low <;> omega
  · rintro rfl
    exact ⟨Nat.prime_three, by decide, (Nat.prime_three.pow_dvd_iff_le_factorization np).mpr (fe ▸ ep)⟩

end E11CompositeOffset


namespace E11CompositeOffset
open Finset

theorem reverse_shift {b q r : ℕ} {T : Finset ℕ} (qn : q∉T)
    (prod : q*r=2^(b+1)+1) (r12 : r%12=1)
    (bal : (2^b+(r+1)/2)*8192*∏p∈T,(p+1)=2^(b+1)*6561*∏p∈T,p) :
    (2^(b+1)+1)*8192*∏p∈insert q T,(p+1)=2^(b+1+1)*6561*∏p∈insert q T,p := by
  have shift : 2*(2^b+(r+1)/2)=r*(q+1) := by
    have even : 2*((r+1)/2)=r+1 := by omega
    calc 2*(2^b+(r+1)/2) = 2^(b+1)+(r+1) := by rw [pow_succ]; omega
         _ = r*(q+1) := by nlinarith only [prod]
  rw [prod_insert qn,prod_insert qn]
  calc (2^(b+1)+1)*8192*((q+1)*∏p∈T,(p+1)) = q*(r*(q+1))*8192*∏p∈T,(p+1) := by rw [←prod]; ring
       _ = 2*q*((2^b+(r+1)/2)*8192*∏p∈T,(p+1)) := by rw [←shift]; ring
       _ = 2^(b+1+1)*6561*(q*∏p∈T,p) := by rw [bal,pow_succ (2:ℕ) (b+1)]; ring

set_option maxRecDepth 4096 in
theorem realize_shifted {b q r : ℕ} {T : Finset ℕ} (qp : q.Prime) (q5 : 5≤q)
    (eq : q*r=2^(b+1)+1) (r12 : r%12=1) (qban : q∉({7,17,67,83,331,661}:Finset ℕ)) (qn : q∉T)
    (tp : ∀p∈T,p.Prime ∧ p∉({2,3,7,17,67,83,331,661}:Finset ℕ))
    (bal : (2^b+(r+1)/2)*8192*∏p∈T,(p+1)=2^(b+1)*6561*∏p∈T,p) :
    let K : Finset ℕ := {7,17,67,83,331,661}
    let P := insert q T ∪ K
    ∃n : ℕ,Erdos1052.IsUnitaryPerfect n ∧ n.factorization 2=b+1 ∧ n.factorization 3=11 ∧
      (∀p : ℕ,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) ∧ n=2^(b+1)*3^11*(∏p∈P,p) ∧
       n.primeFactors=insert 2 (insert 3 P) ∧ (∀p∈P,n.factorization p=1) := by
  intro K P
  have smallPrime (p : ℕ) (h : p∈K) : p.Prime ∧ 3<p := by
    simp only [K,mem_insert,mem_singleton] at h
    rcases h with h|h|h|h|h|h <;> subst p <;> norm_num
  have pP (p : ℕ) (h : p∈P) : p.Prime ∧ 3<p := by
    rcases mem_union.mp h with h|h
    · rcases mem_insert.mp h with h|h
      · exact h ▸ ⟨qp,by omega⟩
      · obtain ⟨prime,ban⟩:=tp p h
        have lower:=prime.two_le
        simp only [mem_insert,mem_singleton,not_or] at ban
        exact ⟨prime,by obtain ⟨h2,h3,_⟩:=ban;omega⟩
    · exact smallPrime p h
  have dis : Disjoint (insert q T) K := by
    apply disjoint_left.mpr
    intro p hp hk
    rcases mem_insert.mp hp with h|h
    · exact qban (h ▸ hk)
    · exact (tp p h).2 (mem_insert_of_mem (mem_insert_of_mem hk))
  have aK : (∏p∈K,(p+1))=180778493952 := by decide +kernel
  have vK : (∏p∈K,p)=144786913369 := by decide +kernel
  have E:=reverse_shift qn eq r12 bal
  have full : (2^(b+1)+1)*(3^11+1)*(∏p∈P,(p+1))=2^(b+1+1)*3^11*(∏p∈P,p) := by
    change (2^(b+1)+1)*(3^11+1)*(∏p∈insert q T∪K,(p+1))=2^(b+1+1)*3^11*(∏p∈insert q T∪K,p)
    rw [prod_union dis,prod_union dis,aK,vK]
    norm_num1
    nlinarith only [E]
  exact realize_explicit (Nat.zero_lt_succ b) (by decide : 2≤11) P pP full

end E11CompositeOffset


namespace E11CompositeOffset
open Finset
theorem stripped_three_budget {a : ℕ} {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 3)
    (E : (2 ^ a + 1) * 8192 * ∏ p ∈ Q, (p + 1) = 2 ^ (a + 1) * 6561 * ∏ p ∈ Q, p) :
    ∑ q ∈ Q, (q + 1).factorization 3 ≤ 8 := by
  have dn : (∏ p ∈ Q, (p + 1)) ∣ 2 ^ (a + 1) * 6561 * ∏ p ∈ Q, p := E ▸ dvd_mul_left _ _
  have hnq : ∀ p ∈ Q, p ≠ 0 := fun p hp => (hQ p hp).1.ne_zero
  have hnp : (∏ p ∈ Q, p) ≠ 0 := prod_ne_zero_iff.mpr hnq
  have hd : ∀ p ∈ Q, p + 1 ≠ 0 := fun p _ => by omega
  have v := (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr hd) (by positivity)).mpr dn 3
  have hq0 (q : ℕ) (hq : q ∈ Q) : q.factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => (hQ q hq).2 ((Nat.prime_dvd_prime_iff_eq
      (show Nat.Prime 3 by decide) (hQ q hq).1).mp h).symm)
  have htwo : (2 ^ (a + 1)).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => (by decide : ¬ 3 ∣ 2) ((show Nat.Prime 3 by decide).dvd_of_dvd_pow h))
  have hkernel : Nat.factorization 6561 3 = 8 := by decide +kernel
  rw [Nat.factorization_prod_apply hd, Nat.factorization_mul (by positivity) hnp,
      Nat.factorization_mul (by positivity) (by decide), Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_prod_apply hnq, htwo, hkernel] at v
  have hz : ∑ q ∈ Q, q.factorization 3 = 0 := sum_eq_zero hq0
  simpa [hz] using v

end E11CompositeOffset


namespace E11CompositeOffset
open Finset

theorem three_of_composite {q r : ℕ} (qp : q.Prime) (rp : 1<r) (np : ¬r.Prime)
    (square : ∀z : ℕ,z.Prime → ¬z*z∣q*r) : 3≤(q*r).primeFactors.card := by
  obtain ⟨p,pp,t,rt⟩:=Nat.exists_prime_and_dvd (by omega : r≠1)
  have tp : 1<t := by
    by_contra! small
    interval_cases t
    · simp at rt; omega
    · simp only [mul_one] at rt; exact np (rt ▸ pp)
  obtain ⟨w,wp,wt⟩:=Nat.exists_prime_and_dvd (by omega : t≠1)
  have pr : p∣r := ⟨t,rt⟩
  have wr : w∣r := rt ▸ wt.mul_left p
  have pq : p≠q := by rintro rfl; exact square p pp (Nat.mul_dvd_mul_left p pr)
  have wq : w≠q := by rintro rfl; exact square w wp (Nat.mul_dvd_mul_left w wr)
  have pw : p≠w := by
    rintro rfl
    exact square p pp ((show p*p∣r by rw [rt]; exact Nat.mul_dvd_mul_left p wt).mul_left q)
  let V : Finset ℕ := {q,p,w}
  have cc : V.card=3 := by simp [V,pq.symm,pw,wq.symm]
  have nz : q*r≠0 := Nat.mul_ne_zero qp.ne_zero (by omega)
  have sub : V⊆(q*r).primeFactors := by
    intro z hz
    simp only [V,mem_insert,mem_singleton] at hz
    rcases hz with h|h|h <;> subst z
    · exact Nat.mem_primeFactors.mpr ⟨qp,dvd_mul_right _ _,nz⟩
    · exact Nat.mem_primeFactors.mpr ⟨pp,pr.mul_left q,nz⟩
    · exact Nat.mem_primeFactors.mpr ⟨wp,wr.mul_left q,nz⟩
  exact cc ▸ card_le_card sub

theorem shifted_data {b q r : ℕ} {T : Finset ℕ} (qp : q.Prime) (q5 : 5≤q)
    (qr : q*r=2^(b+1)+1) (r12 : r%12=1) (avoid : q∉({7,17,67,83,331,661}:Finset ℕ))
    (qn : q∉T) (tp : ∀p∈T,p.Prime ∧ p∉({2,3,7,17,67,83,331,661}:Finset ℕ))
    (five : 5∈insert q T) (dr : r∣∏p∈T,p)
    (bal : (2^b+(r+1)/2)*8192*∏p∈T,(p+1)=2^(b+1)*6561*∏p∈T,p) :
    (∀p∈(2^(b+1)+1).primeFactors,p∈insert q T) ∧
    (∑p∈insert q T,(p+1).factorization 3≤8) ∧
    ∃n : ℕ,Erdos1052.IsUnitaryPerfect n ∧ (∀p : ℕ,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) ∧
      n.factorization 2=b+1 ∧ n.factorization 3=11 ∧ 5∣n := by
  have all (z : ℕ) (hz : z∈insert q T) : z.Prime ∧ z≠3 := by
    rcases mem_insert.mp hz with h|h
    · exact h ▸ ⟨qp,by omega⟩
    · refine ⟨(tp z h).1,?_⟩
      rintro rfl; exact (tp 3 h).2 (by decide)
  have whole : 2^(b+1)+1∣∏p∈insert q T,p := by rw [←qr,prod_insert qn]; exact Nat.mul_dvd_mul_left q dr
  have cov (p : ℕ) (hp : p∈(2^(b+1)+1).primeFactors) : p∈insert q T := by
    have pp:=Nat.prime_of_mem_primeFactors hp
    obtain ⟨z,hz,d⟩:=(Prime.dvd_finsetProd_iff pp.prime _).mp ((Nat.dvd_of_mem_primeFactors hp).trans whole)
    exact ((Nat.prime_dvd_prime_iff_eq pp (all z hz).1).mp d) ▸ hz
  have money:=stripped_three_budget all (reverse_shift qn qr r12 bal)
  obtain ⟨n,hn,n2,n3,unique,_,support,_⟩:=realize_shifted qp q5 qr r12 avoid qn tp bal
  have fiveN : 5∈n.primeFactors := by rw [support]; exact mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ five))
  exact ⟨cov,money,n,hn,unique,n2,n3,Nat.dvd_of_mem_primeFactors fiveN⟩

theorem base_witness {s u : ℕ} (sp : 0<s) (uo : Odd u) :
    ∃z∈(2^(2^s*u)+1).primeFactors,z%3=2 ∧ z∣2^(2^s)+1 ∧ orderOf (2:ZMod z)=2^(s+1) := by
  obtain ⟨_,xe,xm⟩:=powers_at_even_index sp
  have res : (2^(2^s)+1)%3=2 := by omega
  obtain ⟨z,zp,zd,zm⟩:=negative_prime res
  have z2 : z≠2 := by have even:=even_iff_two_dvd.mp xe; rintro rfl; omega
  have lift : 2^(2^s)+1∣2^(2^s*u)+1 := by
    rw [pow_mul]; simpa only [one_pow] using uo.nat_add_dvd_pow_add_pow (2^(2^s)) 1
  have pm:=Nat.mem_primeFactors.mpr ⟨zp,zd.trans lift,by positivity⟩
  exact ⟨z,pm,zm,zd,base_exact_order zp z2 zd⟩

end E11CompositeOffset


end OffsetSource

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R3_H2_R1

/-- Bound the two-prime source with its classified odd exponent and exact orders. -/
def H1 : Prop := ∃B : ℕ,∀n s u q r : ℕ, 0<s → Odd u → 1000^6<2^s*u → Erdos1052.IsUnitaryPerfect n →
  (∀p : ℕ,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) → n.factorization 2=2^s*u →
  n.factorization 3=11 → 5∣n →
  q.Prime → r.Prime → q%3=2 → r%12=1 → q.Coprime r → q*r=2^(2^s*u)+1 →
  ((u=1 ∧ orderOf (2:ZMod q)=2^(s+1) ∧ orderOf (2:ZMod r)=2^(s+1)) ∨
    (u.Prime ∧ q=2^(2^s)+1 ∧ orderOf (2:ZMod r)=2^(s+1)*u)) → 2^s*u≤B

/-- Bound the source with at least three prime factors and all residue-two primes in the base. -/
def H2 : Prop := ∃B : ℕ,∀n s u : ℕ, 0<s → Odd u → 1000^6<2^s*u → Erdos1052.IsUnitaryPerfect n →
  (∀p : ℕ,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) → n.factorization 2=2^s*u →
  n.factorization 3=11 → 5∣n →
  (∀p : ℕ,p.Prime → ¬p*p∣2^(2^s*u)+1) → 3≤(2^(2^s*u)+1).primeFactors.card →
  (∀d∈u.divisors,∃p∈(2^(2^s*u)+1).primeFactors,p.Prime ∧
    orderOf (2:ZMod p)=2^(s+1)*d ∧ 2^(s+1)*d∣p-1) →
  u.divisors.card≤(2^(2^s*u)+1).primeFactors.card →
  (∃z∈(2^(2^s*u)+1).primeFactors,z%3=2 ∧ z∣2^(2^s)+1 ∧ orderOf (2:ZMod z)=2^(s+1)) →
  (∀p∈(2^(2^s*u)+1).primeFactors,p%3=2 → p∣2^(2^s)+1) → 2^s*u≤B

/-- Bound the complementary source with at most three distinct, paired non-base orders. -/
def H3 : Prop := ∃B : ℕ,∀n s u : ℕ, 0<s → Odd u → 1000^6<2^s*u → Erdos1052.IsUnitaryPerfect n →
  (∀p : ℕ,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) → n.factorization 2=2^s*u →
  n.factorization 3=11 → 5∣n →
  (∀p : ℕ,p.Prime → ¬p*p∣2^(2^s*u)+1) → 3≤(2^(2^s*u)+1).primeFactors.card →
  (∀d∈u.divisors,∃p∈(2^(2^s*u)+1).primeFactors,p.Prime ∧
    orderOf (2:ZMod p)=2^(s+1)*d ∧ 2^(s+1)*d∣p-1) →
  u.divisors.card≤(2^(2^s*u)+1).primeFactors.card →
  (∃z∈(2^(2^s*u)+1).primeFactors,z%3=2 ∧ z∣2^(2^s)+1 ∧ orderOf (2:ZMod z)=2^(s+1)) →
  let U := (2^(2^s*u)+1).primeFactors.filter (fun p=>p%3=2 ∧ ¬p∣2^(2^s)+1)
  U.Nonempty → (U.image (fun p=>orderOf (2:ZMod p))).card≤3 →
  (∀p∈U,∃d∈u.divisors,∃w∈U,1<d ∧ w≠p ∧
    orderOf (2:ZMod p)=2^(s+1)*d ∧ orderOf (2:ZMod w)=2^(s+1)*d) → 2^s*u≤B

open Finset OffsetSource.E11CompositeOffset

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R3.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max A (max B C),?_⟩
  intro b q r T hb big qp q5 qres qr rpos r12 cop qban qn tp five dr bal
  obtain ⟨s,u,sp,uo,ash⟩:=dyadic_form hb
  obtain ⟨cover,budget,n,unit,unique,n2,n3,fiveN⟩:=
    shifted_data qp q5 qr r12 qban qn tp five dr bal
  have source : q*r=2^(2^s*u)+1 := ash ▸ qr
  have nval := n2.trans ash
  have large : 1000^6<2^s*u := by omega
  have squareQR:=source_squarefree qp qn (fun p h=>(tp p h).1) dr
  have square : ∀p : ℕ,p.Prime → ¬p*p∣2^(2^s*u)+1 := source ▸ squareQR
  have pf : (2^(2^s*u)+1).primeFactors=insert q r.primeFactors := by
    rw [←source,Nat.primeFactors_mul qp.ne_zero (by omega),qp.primeFactors,singleton_union]
  have census:=source_census sp uo rfl qp (by omega : 0<r) source
  rw [←pf] at census
  by_cases rp : r.Prime
  · have gpos : 0<2^s := by positivity
    have ge : Even (2^s) := even_iff_two_dvd.mpr (dvd_pow_self 2 sp.ne')
    have shape := semiprime_odd_part gpos uo rfl qp rp source
    have form : (u=1 ∧ orderOf (2:ZMod q)=2^(s+1) ∧ orderOf (2:ZMod r)=2^(s+1)) ∨
        (u.Prime ∧ q=2^(2^s)+1 ∧ orderOf (2:ZMod r)=2^(s+1)*u) := by
      rcases shape with one|pu
      · have base : q*r=2^(2^s)+1 := by simpa only [one,mul_one] using source
        exact Or.inl ⟨one,base_exact_order qp (by omega) (base ▸ dvd_mul_right q r),
          base_exact_order rp (by omega) (base ▸ dvd_mul_left r q)⟩
      · have base:=prime_base_in_mixed_case gpos ge pu uo rfl qp rp (by omega : r%3=1) source
        exact Or.inr ⟨pu,base,mixed_exact_order sp uo pu qp (by omega) rp base source⟩
    have bound:=hA n s u q r sp uo large unit unique nval n3 fiveN qp rp qres r12 cop source form
    omega
  · have many : 3≤(2^(2^s*u)+1).primeFactors.card := source ▸ three_of_composite qp rpos rp squareQR
    have base:=base_witness sp uo
    let U := (2^(2^s*u)+1).primeFactors.filter (fun p=>p%3=2 ∧ ¬p∣2^(2^s)+1)
    by_cases active : U.Nonempty
    · have layers := binary_negative_strata sp uo rfl square (ash ▸ cover) budget
      have bound:=hC n s u sp uo large unit unique nval n3 fiveN square many census.1 census.2
        base active layers.1 layers.2
      omega
    · have inside (p : ℕ) (hp : p∈(2^(2^s*u)+1).primeFactors) (pm : p%3=2) : p∣2^(2^s)+1 := by
        by_contra off
        exact active ⟨p,mem_filter.mpr ⟨hp,pm,off⟩⟩
      have bound:=hB n s u sp uo large unit unique nval n3 fiveN square many census.1 census.2 base inside
      omega


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R3_H2_R1

