import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R2
import Mathlib

/-!
On the 3^764 branch every ordinary prime above 1+3^764 has a binary seed
or a larger shift supplying it. Follow the dyadic links up to their first
break or the binary seed. A purely dyadic route to the seed has an explicit
terminal run of doublings minus one. Its length gives simultaneous sieves at 5, 11, 13 and 19.
-/
-- Credit: @romius
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R2_H2_R1
open Finset
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_mul_le prime_dvd_prime_pow two_pow_of_no_odd_prime)

/-- When the first non-dyadic shift uses 3, its lower endpoint is strictly above p. -/
def H1 : Prop :=
  ∃ D : ℕ, ∀ m : ℕ, 0 < m → m % 2 = 0 → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 3 ∉ P →
    (2 ^ m + 1) * (1 + 3 ^ 764) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 3 ^ 764 * ∏ p ∈ P, p →
    41 ∈ P → 7 ∈ P →
    ∀ p ∈ P, p % 24 = 23 → ¬ p ∣ 2 ^ m + 1 → ¬ 7 ∣ p + 1 →
    (∃ q ∈ P, p ∣ q + 1 ∧ q % 3 = 1) → 1 + 3 ^ 764 < p →
    (∃ t∈P, ∃ s∈P, Relation.ReflTransGen (fun u v : ℕ => v∈P ∧ ∃ j : ℕ, 0<j ∧ v+1=2^j*u) p t ∧
      p<t ∧ t%3=1 ∧ t<s ∧ ¬t∣2^m+1 ∧ t∣s+1 ∧ 3∣s+1) →
    (p + 1).factorization 2 ≤ D

/-- A shift with no factor of 3 must have a distinct ordinary sibling. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ m : ℕ, 0 < m → m % 2 = 0 → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 3 ∉ P →
    (2 ^ m + 1) * (1 + 3 ^ 764) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 3 ^ 764 * ∏ p ∈ P, p →
    41 ∈ P → 7 ∈ P →
    ∀ p ∈ P, p % 24 = 23 → ¬ p ∣ 2 ^ m + 1 → ¬ 7 ∣ p + 1 →
    (∃ q ∈ P, p ∣ q + 1 ∧ q % 3 = 1) → 1 + 3 ^ 764 < p →
    (∃ t∈P, ∃ s∈P, ∃ z∈P, Relation.ReflTransGen (fun u v : ℕ => v∈P ∧ ∃ j : ℕ, 0<j ∧ v+1=2^j*u) p t ∧
      (t=p ∨ (p<t ∧ t%3=1)) ∧ t<s ∧ ¬t∣2^m+1 ∧ s%3=1 ∧ z≠t ∧ t*z∣s+1) →
    (p + 1).factorization 2 ≤ D

/-- A route reaching a binary seed has a terminal run of primes in specific residue classes. -/
def H3 : Prop :=
  ∃ D : ℕ, ∀ m : ℕ, 0 < m → m % 2 = 0 → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 3 ∉ P →
    (2 ^ m + 1) * (1 + 3 ^ 764) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 3 ^ 764 * ∏ p ∈ P, p →
    41 ∈ P → 7 ∈ P →
    ∀ p ∈ P, p % 24 = 23 → ¬ p ∣ 2 ^ m + 1 → ¬ 7 ∣ p + 1 →
    (∃ q ∈ P, p ∣ q + 1 ∧ q % 3 = 1) → 1 + 3 ^ 764 < p →
    (∃ r∈P, ∃ x h : ℕ, Relation.ReflTransGen (fun u v : ℕ => v∈P ∧ ∃ j : ℕ, 0<j ∧ v+1=2^j*u) p r ∧
      r∣2^m+1 ∧ r%3=1 ∧ p<x ∧ x%12=7 ∧ r=1+2^h*(x-1) ∧
      (∀ i ≤ h, 1+2^i*(x-1)∈P) ∧ (r-1).factorization 2=h+1 ∧
      m.factorization 2≤h ∧ (2 ≤ m.factorization 2 → m.factorization 2+1≤h) ∧
      (3≤h → r%5=1) ∧ (9≤h → r%11=1) ∧ (11≤h → r%13=1) ∧ (17≤h → r%19=1) ∧
      (16 ≤ m.factorization 2 → r%40755=1)) →
    (p + 1).factorization 2 ≤ D

set_option maxRecDepth 5000 in
theorem small_vertex {p : ℕ} (hp : p ≤ 1+3^764) : (p+1).factorization 2 ≤ 1210 := by
  by_contra! large
  have d := (Nat.pow_dvd_pow 2 large).trans (Nat.ordProj_dvd (p+1) 2)
  have lo := Nat.le_of_dvd (Nat.succ_pos p) d
  have hi : (1+3^764)+1 < (2:ℕ)^1211 := by decide
  exact (not_lt_of_ge lo) (lt_of_le_of_lt (Nat.add_le_add_right hp 1) hi)

theorem depth_of_negative_power {r k : ℕ} (rp : r.Prime) (r2 : r≠2) {x : ZMod r}
    (minus : x^(2^k) = -1) : 2^(k+1) ∣ r-1 := by
  have : Fact r.Prime := ⟨rp⟩
  have : Fact (2<r) := ⟨lt_of_le_of_ne rp.two_le r2.symm⟩
  have nz : x≠0 := by
    rintro rfl
    rw [zero_pow (pow_ne_zero _ (by decide : (2:ℕ)≠0))] at minus
    exact (neg_ne_zero.mpr one_ne_zero) minus.symm
  have order : orderOf x = 2^(k+1) := by
    apply orderOf_eq_prime_pow
    · rw [minus]; exact ZMod.neg_one_ne_one
    · rw [pow_succ,pow_mul,minus,neg_one_sq]
  rw [←order]
  exact ZMod.orderOf_dvd_card_sub_one nz

/-- A binary seed has one additional factor of two in r-1 once 4 divides m. -/
theorem binary_depth {r m : ℕ} (rp : r.Prime) (r2 : r≠2) (rd : r ∣ 2^m+1) :
    m.factorization 2+1 ≤ (r-1).factorization 2 ∧
    (2 ≤ m.factorization 2 → m.factorization 2+2 ≤ (r-1).factorization 2) := by
  have : Fact r.Prime := ⟨rp⟩
  have rz : r-1≠0 := by have := rp.two_le; omega
  have minus : (2 : ZMod r)^m = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    exact_mod_cast (ZMod.natCast_eq_zero_iff (2^m+1) r).mpr rd
  let t := m.factorization 2
  obtain ⟨u,eq⟩ := Nat.ordProj_dvd m 2
  have power : ((2 : ZMod r)^u)^(2^t) = -1 := by rw [←pow_mul,Nat.mul_comm u,←eq]; exact minus
  have basic : 2^(t+1) ∣ r-1 := depth_of_negative_power rp r2 power
  refine ⟨(Nat.prime_two.pow_dvd_iff_le_factorization rz).mp basic,?_⟩
  intro ht
  change 2 ≤ t at ht
  have eight : 8 ∣ r-1 := (Nat.pow_dvd_pow 2 (show 3≤t+1 by omega)).trans basic
  have r8 : r%8=1 := by have := rp.two_le; omega
  have sq : IsSquare (2 : ZMod r) := (ZMod.exists_sq_eq_two_iff r2).2 (Or.inl r8)
  obtain ⟨x,hx⟩ := sq
  have x2 : x^2=(2 : ZMod r) := by rw [pow_two]; exact hx.symm
  have twice : (x^u)^(2^(t+1)) = -1 := by
    have expo : u*(2^t*2)=2*m := calc
      u*(2^t*2) = 2*(2^t*u) := by ring
      _ = 2*m := congrArg (2*·) eq.symm
    rw [pow_succ,←pow_mul,expo,pow_mul,x2]
    exact minus
  exact (Nat.prime_two.pow_dvd_iff_le_factorization rz).mp (depth_of_negative_power rp r2 twice)

/-- A full period of powers of two detects every nonzero starting residue
whenever those powers exhaust the nonzero residues modulo the chosen prime. -/
theorem run_sieve {l x h r : ℕ} (lp : l.Prime) (lx : l<x) (depth : l-2 ≤ h)
    (top : r=1+2^h*(x-1)) (primes : ∀ i ≤ h, (1+2^i*(x-1)).Prime)
    (cover : ∀ b : Fin l, b.val≠0 → ∃ i : Fin (l-1), (1+2^i.val*b.val)%l=0) : r%l=1 := by
  let b : Fin l := ⟨(x-1)%l,Nat.mod_lt _ lp.pos⟩
  have zero : b.val=0 := by
    by_contra ne
    obtain ⟨i,test⟩ := cover b ne
    have eq : (1+2^i.val*(x-1))%l=0 := by
      rw [Nat.add_mod,Nat.mul_mod] at test ⊢
      simpa only [b,Nat.mod_mod] using test
    have il := i.isLt
    have pr := primes i.val (by omega)
    have same := (Nat.prime_dvd_prime_iff_eq lp pr).mp (Nat.dvd_of_mod_eq_zero eq)
    have growth := Nat.le_mul_of_pos_left (x-1) (Nat.two_pow_pos i.val)
    omega
  change (x-1)%l=0 at zero
  rw [top,Nat.add_mod,Nat.mul_mod,zero]
  simp [Nat.mod_eq_of_lt lp.one_lt]

theorem fixed_sieves {x h r : ℕ} (xlo : 19<x) (top : r=1+2^h*(x-1))
    (primes : ∀ i ≤ h, (1+2^i*(x-1)).Prime) :
    (3≤h → r%5=1) ∧ (9≤h → r%11=1) ∧ (11≤h → r%13=1) ∧ (17≤h → r%19=1) := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro depth
  · exact run_sieve (by decide : Nat.Prime 5) (by omega) depth top primes (by decide)
  · exact run_sieve (by decide : Nat.Prime 11) (by omega) depth top primes (by decide)
  · exact run_sieve (by decide : Nat.Prime 13) (by omega) depth top primes (by decide)
  · exact run_sieve (by decide : Nat.Prime 19) xlo depth top primes (by decide)

theorem path_facts {P : Finset ℕ} {p r : ℕ} (hp : p∈P) (hP : ∀ y∈P, y.Prime ∧ y≠2)
    (no3 : 3∉P) (hp24 : p%24=23)
    (path : Relation.ReflTransGen (fun x y : ℕ => y∈P ∧ ∃ j : ℕ, 0<j ∧ y+1=2^j*x) p r) :
    r∈P ∧ (r=p ∨ (p<r ∧ r%3=1)) ∧
    ∃ x h : ℕ, p≤x ∧ x%4=3 ∧ r=1+2^h*(x-1) ∧
      (∀ i ≤ h, 1+2^i*(x-1)∈P) ∧ (r-1).factorization 2=h+1 ∧ (r=p ∨ (p<x ∧ x%3=1)) := by
  have ple : 23≤p := by omega
  have val {x : ℕ} (xm : x%4=3) : (x-1).factorization 2=1 := by
    have nz : x-1≠0 := by omega
    have lo := (Nat.prime_two.pow_dvd_iff_le_factorization nz (k:=1)).mp (by omega)
    have hi : ¬2≤(x-1).factorization 2 := by
      intro ge
      have := (Nat.prime_two.pow_dvd_iff_le_factorization nz).mpr ge
      norm_num at this
      omega
    omega
  have start {y : ℕ} (py : p≤y) (ym : y%4=3) (mem : y∈P) (side : y=p ∨ (p<y ∧ y%3=1)) :
      ∃ x h : ℕ, p≤x ∧ x%4=3 ∧ y=1+2^h*(x-1) ∧
        (∀ i ≤ h, 1+2^i*(x-1)∈P) ∧ (y-1).factorization 2=h+1 ∧ (y=p ∨ (p<x ∧ x%3=1)) := by
    have base : 1+2^0*(y-1)=y := by simp; omega
    refine ⟨y,0,py,ym,base.symm,?_,val ym,side⟩
    intro i hi
    rw [show i=0 by omega,base]
    exact mem
  induction path with
  | refl => exact ⟨hp,Or.inl rfl,start le_rfl (by omega) hp (Or.inl rfl)⟩
  | @tail t y _ edge ih =>
    obtain ⟨tm,cmp,x,h,px,xm,top,run,dep,side⟩ := ih
    obtain ⟨ym,j,jpos,link⟩ := edge
    have pt : p≤t := by rcases cmp with e|e <;> omega
    have ty : t<y := by
      have le := two_mul_le (hP t tm).1 (hP t tm).2 (hP y ym).1 (hP y ym).2
        (show t∣y+1 from ⟨2^j,by simpa [Nat.mul_comm] using link⟩)
      omega
    have avoid {c : ℕ} (cm : c∈P) : ¬3∣c := by
      intro d
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP c cm).1).mp d
      exact no3 (eq.symm ▸ cm)
    have n3 : ¬3∣y+1 := by
      rw [link]
      exact fun d => (Nat.prime_three.dvd_mul.mp d).elim
        (fun d => (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow d)) (avoid tm)
    have y3 : y%3=1 := by have := avoid ym; omega
    have psy : p<y ∧ y%3=1 := ⟨by omega,y3⟩
    refine ⟨ym,Or.inr psy,?_⟩
    by_cases one : j=1
    · have eq : y+1=2*t := by simpa [one] using link
      have form : y=1+2^(h+1)*(x-1) := by rw [pow_succ]; nlinarith only [eq,top]
      have yn : y-1=2^(h+1)*(x-1) := by omega
      have nz : x-1≠0 := by omega
      have sx : p<x ∧ x%3=1 := by
        rcases side with same|good
        · have := avoid ym
          omega
        · exact good
      refine ⟨x,h+1,px,xm,form,?_,?_,Or.inr sx⟩
      · intro i hi
        rcases Nat.eq_or_lt_of_le hi with e|e
        · simpa [e,←form] using ym
        · exact run i (by omega)
      · rw [yn,Nat.factorization_mul (pow_ne_zero _ (by decide)) nz,Finsupp.add_apply,
            Nat.factorization_pow_self Nat.prime_two,val xm]
    · have four : 4∣y+1 := by
        rw [link]
        exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (show 2≤j by omega)) _
      exact start (by omega) (by omega) ym (Or.inr psy)

/-- Maximal dyadic ascent in the finite support. A non-dyadic supplier either
uses the repeated prime 3 or has a second, distinct ordinary child. -/
theorem maximal_end {P : Finset ℕ} {p m e F : ℕ} (Fp : 0<F) (large : F<p)
    (hP : ∀ y∈P, y.Prime ∧ y≠2) (no3 : 3∉P) (hp : p∈P) (hp24 : p%24=23)
    (E : (2^m+1)*F*∏ y∈P, (y+1) = 2^(m+1)*3^e*∏ y∈P, y) :
    ∃ t∈P, Relation.ReflTransGen (fun x y : ℕ => y∈P ∧ ∃ j : ℕ, 0<j ∧ y+1=2^j*x) p t ∧
      (t∣2^m+1 ∨ (¬t∣2^m+1 ∧ ∃ s∈P, t<s ∧ t∣s+1 ∧
        (3∣s+1 ∨ (s%3=1 ∧ ∃ z∈P, z≠t ∧ t*z∣s+1)))) := by
  classical
  let R := fun x y : ℕ => y∈P ∧ ∃ j : ℕ, 0<j ∧ y+1=2^j*x
  let T := P.filter (fun t => Relation.ReflTransGen R p t)
  have ne : T.Nonempty := ⟨p,mem_filter.mpr ⟨hp,Relation.ReflTransGen.refl⟩⟩
  let t := T.max' ne
  obtain ⟨tm,path⟩ := mem_filter.mp (T.max'_mem ne)
  change t∈P at tm
  change Relation.ReflTransGen R p t at path
  refine ⟨t,tm,path,?_⟩
  by_cases seed : t∣2^m+1
  · exact Or.inl seed
  refine Or.inr ⟨seed,?_⟩
  have pt : p≤t := T.le_max' p (mem_filter.mpr ⟨hp,Relation.ReflTransGen.refl⟩)
  have td : t∣(2^m+1)*F*∏ y∈P, (y+1) := by
    rw [E]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun y => y) tm) _
  have prodD : t∣∏ y∈P, (y+1) := by
    rcases (hP t tm).1.dvd_mul.mp td with a|b
    · rcases (hP t tm).1.dvd_mul.mp a with a|a
      · exact (seed a).elim
      · have := Nat.le_of_dvd Fp a
        omega
    · exact b
  obtain ⟨s,sm,d⟩ := ((hP t tm).1.prime.dvd_finsetProd_iff _).mp prodD
  have ts : t<s := by
    have le := two_mul_le (hP t tm).1 (hP t tm).2 (hP s sm).1 (hP s sm).2 d
    have := (hP t tm).1.two_le
    omega
  refine ⟨s,sm,ts,d,?_⟩
  by_cases d3 : 3∣s+1
  · exact Or.inl d3
  have neq3 {a : ℕ} (aP : a∈P) : a≠3 := fun eq => no3 (eq ▸ aP)
  have s3 : ¬3∣s := fun sd => neq3 sm ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP s sm).1).mp sd).symm
  refine Or.inr ⟨by omega,?_⟩
  by_contra noSibling
  obtain ⟨b,eq⟩ := d
  obtain ⟨closure,_,_,_,_,square,_,_⟩ := facts hP (prime_dvd_prime_pow (z:=3) (by norm_num)) E
  have avoidOdd (z : ℕ) (zp : z.Prime) (z2 : z≠2) (zb : z∣b) : False := by
    have both : t*z∣s+1 := eq ▸ Nat.mul_dvd_mul_left t zb
    have zd : z∣s+1 := (dvd_mul_left z t).trans both
    have z3 : z≠3 := fun h => d3 (h ▸ zd)
    have zP := closure z zp z2 (by simpa using z3) s sm zd
    by_cases zt : z=t
    · subst z
      exact square t (hP t tm).1 (hP t tm).2 (by simpa using neq3 tm) s sm both
    · exact noSibling ⟨z,zP,zt,both⟩
  obtain ⟨j,jb⟩ := two_pow_of_no_odd_prime avoidOdd
  have jp : 0<j := by
    by_contra! nonpos
    have j0 : j=0 := by omega
    rw [j0,pow_zero] at jb
    rw [jb,mul_one] at eq
    omega
  have edge : R t s := ⟨sm,j,jp,by rw [eq,jb,Nat.mul_comm]⟩
  have le : s≤t := T.le_max' s (mem_filter.mpr ⟨sm,path.tail edge⟩)
  omega

theorem combine_sieves {r : ℕ} (lo : 1≤r) (r3 : r%3=1) (r5 : r%5=1)
    (r11 : r%11=1) (r13 : r%13=1) (r19 : r%19=1) : r%40755=1 := by
  have shift {q : ℕ} (one : 1<q) (hm : r%q=1) : q∣r-1 :=
    (Nat.modEq_iff_dvd' lo).mp (show 1%q=r%q by rw [Nat.mod_eq_of_lt one,hm])
  have d15 : 15∣r-1 := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd (shift (by decide) r3) (shift (by decide) r5)
  have d165 : 165∣r-1 := (by decide : Nat.Coprime 15 11).mul_dvd_of_dvd_of_dvd d15 (shift (by decide) r11)
  have d2145 : 2145∣r-1 := (by decide : Nat.Coprime 165 13).mul_dvd_of_dvd_of_dvd d165 (shift (by decide) r13)
  have d40755 : 40755∣r-1 := (by decide : Nat.Coprime 2145 19).mul_dvd_of_dvd_of_dvd d2145 (shift (by decide) r19)
  exact ((Nat.modEq_iff_dvd' lo).mpr d40755).symm

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R2.H2 := by
  rintro ⟨A,a⟩ ⟨B,b⟩ ⟨C,c⟩
  refine ⟨max 1210 (max A (max B C)),?_⟩
  intro m hm hm2 P hP no3 E p41 p7 p hp hp24 ns n7 par
  by_cases small : p≤1+3^764
  · exact (small_vertex small).trans (le_max_left _ _)
  have large := lt_of_not_ge small
  obtain ⟨t,tm,path,source⟩ := maximal_end (by positivity) large hP no3 hp hp24 E
  obtain ⟨_,cmp,x,h,px,x4,form,run,dep,side⟩ := path_facts hp hP no3 hp24 path
  rcases source with seed | ⟨off,s,sm,ts,div,stop⟩
  · have distinct : t≠p := fun eq => ns (eq ▸ seed)
    have t3 := (cmp.resolve_left distinct).2
    obtain ⟨px',x3⟩ := side.resolve_left distinct
    obtain ⟨base,lifted⟩ := binary_depth (hP t tm).1 (hP t tm).2 seed
    rw [dep] at base lifted
    have xlo : 19<x := by omega
    obtain ⟨s5,s11,s13,s19⟩ := fixed_sieves xlo form (fun i hi => (hP _ (run i hi)).1)
    have total (hi : 16 ≤ m.factorization 2) : t%40755=1 := by
      have long : 17≤h := by have := lifted (by omega); omega
      exact combine_sieves (hP t tm).1.one_lt.le t3 (s5 (by omega)) (s11 (by omega))
        (s13 (by omega)) (s19 long)
    have bound := c m hm hm2 P hP no3 E p41 p7 p hp hp24 ns n7 par large
      ⟨t,tm,x,h,path,seed,t3,px',by omega,form,run,dep,by omega,
        fun hi => by have := lifted hi; omega,s5,s11,s13,s19,total⟩
    exact bound.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · rcases stop with ternary | ⟨s3,z,zm,zt,product⟩
    · have distinct : t≠p := by
        intro eq
        obtain ⟨q,qm,qd,q3⟩ := par
        obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts hP (prime_dvd_prime_pow (z:=3) (by norm_num)) E
        have p3 : p∉({3} : Finset ℕ) := by simp only [mem_singleton]; omega
        have same := unique p (hP p hp).1 (hP p hp).2 p3 s sm q qm (eq ▸ div) qd
        omega
      obtain ⟨pt,t3⟩ := cmp.resolve_left distinct
      have bound := a m hm hm2 P hP no3 E p41 p7 p hp hp24 ns n7 par large
        ⟨t,tm,s,sm,path,pt,t3,ts,off,div,ternary⟩
      exact bound.trans ((le_max_left _ _).trans (le_max_right _ _))
    · have bound := b m hm hm2 P hP no3 E p41 p7 p hp hp24 ns n7 par large
        ⟨t,tm,s,sm,z,zm,path,cmp,ts,off,s3,zt,product⟩
      exact bound.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

theorem of_parent (sol : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R2.H2) : H1 ∧ H2 ∧ H3 := by
  obtain ⟨D,d⟩ := sol
  refine ⟨⟨D,?_⟩,⟨D,?_⟩,⟨D,?_⟩⟩ <;>
    intro m hm hm2 P hP h3 E hm41 hm7 p hp h24 ns n7 par _ _ <;>
    exact d m hm hm2 P hP h3 E hm41 hm7 p hp h24 ns n7 par

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R2_H2_R1
