import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3
import Mathlib

/-! Partition the simple odd prime factors according to the prime-power
component that supplies them. The two exact product identities give
constraints on the dyadic power nearest the contribution of the repeated
prime. The unitary divisor product is due to M. V. Subbarao and L. J. Warren. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H1_R1

open Finset
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- For a collection of distinct primes, a single occurrence is equivalent
to membership. -/
private theorem prime_product_val {P : Finset ℕ} (prime : ∀ p∈P, p.Prime) (r : ℕ) :
    (∏ p∈P,p).factorization r = if r∈P then 1 else 0 := by
  rw [Nat.factorization_prod_apply (fun p hp => (prime p hp).ne_zero)]
  calc ∑ p∈P,p.factorization r = ∑ p∈P, (if p=r then 1 else 0) := by
         apply sum_congr rfl
         intro p hp
         rw [(prime p hp).factorization,Finsupp.single_apply]
       _ = _ := by simp

/-- The factors reachable from the binary source are exactly the simple
prime divisors of the product of that source and their own shifts. -/
theorem reachable_divisors (P : Finset ℕ) (seed : ℕ) (pr : ∀ p∈P, p.Prime) :
    let edge := fun x y : ℕ => x∈P ∧ y∈P ∧ y∣x+1
    let R := P.filter (fun p => ∃ q∈P, q∣seed ∧ Relation.ReflTransGen edge q p)
    (∀ p∈P, p∣seed*(∏ q∈R,(q+1)) ↔ p∈R) ∧
    (∀ p∈P, p∣seed → p∈R) ∧ (∀ q∈R, ∀ p∈P, p∣q+1 → p∈R) := by
  classical
  intro edge R
  have start (p : ℕ) (hp : p∈P) (div : p∣seed) : p∈R :=
    mem_filter.mpr ⟨hp,p,hp,div,Relation.ReflTransGen.refl⟩
  have descend (q : ℕ) (qr : q∈R) (p : ℕ) (pp : p∈P) (div : p∣q+1) : p∈R := by
    obtain ⟨qP,r,rP,seedr,path⟩ := mem_filter.mp qr
    exact mem_filter.mpr ⟨pp,r,rP,seedr,path.tail (show edge q p from ⟨qP,pp,div⟩)⟩
  refine ⟨?_,start,descend⟩
  intro p hp
  constructor
  · intro div
    rcases (pr p hp).dvd_mul.mp div with h|h
    · exact start _ hp h
    · obtain ⟨q,qr,dv⟩ := (Prime.dvd_finsetProd_iff (pr p hp).prime _).mp h
      exact descend q qr p hp dv
  · intro red
    obtain ⟨_,q,qp,dq,path⟩ := mem_filter.mp red
    cases path with
    | refl => exact dq.trans (dvd_mul_right ..)
    | @tail x y path h =>
      obtain ⟨xP,_,dv⟩ := h
      have xR : x∈R := mem_filter.mpr ⟨xP,q,qp,dq,path⟩
      exact (dv.trans (dvd_prod_of_mem (fun v : ℕ => v+1) xR)).trans (dvd_mul_left ..)

/-- Factor a cut into its two distinguished primes and its simple support. -/
private theorem product_from_valuations {M z : ℕ} {G : Finset ℕ} (M0 : M≠0)
    (zp : z.Prime) (z2 : z≠2) (gp : ∀ q∈G, q.Prime)
    (two : 2∉G) (out : z∉G)
    (hv : ∀ r : ℕ, r≠2 → r≠z → M.factorization r=if r∈G then 1 else 0) :
    M=2^(M.factorization 2)*z^(M.factorization z)*(∏ p∈G,p) := by
  have g0 : (∏ p∈G,p)≠0 := prod_ne_zero_iff.mpr (fun p hp => (gp p hp).ne_zero)
  have a0 : (2:ℕ)^(M.factorization 2)≠0 := by positivity
  have z0 := pow_ne_zero (M.factorization z) zp.ne_zero
  apply Nat.eq_of_factorization_eq M0 (mul_ne_zero (mul_ne_zero a0 z0) g0)
  intro r
  rw [Nat.factorization_mul (mul_ne_zero a0 z0) g0,Finsupp.add_apply,
    Nat.factorization_mul a0 z0,Finsupp.add_apply,prime_product_val gp]
  simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
    Nat.prime_two.factorization,zp.factorization,Finsupp.single_apply]
  by_cases r2 : r=2
  · subst r; simp [z2,two]
  by_cases rz : r=z
  · subst r; simp [z2.symm,out]
  simpa [Ne.symm r2,Ne.symm rz] using hv r r2 rz

/-- The binary source and the repeated odd source have complementary
simple supports. Their valuations at the two distinguished primes sum
to the prescribed totals. -/
theorem two_root_balance {a e z : ℕ} {P : Finset ℕ}
    (zp : z.Prime) (z2 : z≠2) (zout : z∉P) (hp : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+z^e)*(∏ q∈P,(q+1))=2^(a+1)*z^e*(∏ q∈P,q)) :
    let edge := fun x y : ℕ => x∈P ∧ y∈P ∧ y∣x+1
    let R := P.filter (fun p => ∃ q∈P, q∣2^a+1 ∧ Relation.ReflTransGen edge q p)
    let B := P\R
    let X := (2^a+1)*(∏ q∈R,(q+1))
    let Y := (1+z^e)*(∏ q∈B,(q+1))
    let α := X.factorization 2
    let β := Y.factorization 2
    let t := X.factorization z
    α+β=a+1 ∧ t+Y.factorization z=e ∧
    X=2^α*z^t*(∏ q∈R,q) ∧ Y=2^β*z^(e-t)*(∏ q∈B,q) ∧
    (∀ p∈P,p∣2^a+1 → p∈R) ∧ (∀ q∈R, ∀ p∈P, p∣q+1 → p∈R) ∧
    (∀ p∈P, p∣1+z^e → p∈B) ∧ (∀ q∈B, ∀ p∈P, p∣q+1 → p∈B) := by
  classical
  intro edge R B X Y α β t
  have red : R⊆P := filter_subset ..
  have blue : B⊆P := sdiff_subset
  have px (Q : Finset ℕ) : (∏ q∈Q,(q+1))≠0 := prod_ne_zero_iff.mpr fun _ _ => Nat.succ_ne_zero _
  have id0 {Q : Finset ℕ} (sub : Q⊆P) : (∏ q∈Q,q)≠0 :=
    prod_ne_zero_iff.mpr fun q hq => (hp q (sub hq)).1.ne_zero
  have X0 : X≠0 := mul_ne_zero (by positivity) (px R)
  have Y0 : Y≠0 := mul_ne_zero (by positivity) (px B)
  have z0 := pow_ne_zero e zp.ne_zero
  have a0 : (2:ℕ)^(a+1)≠0 := by positivity
  have joint : X*Y=2^(a+1)*z^e*(∏ q∈P,q) := by
    calc X*Y = (2^a+1)*(1+z^e)*((∏ q∈B,(q+1))*(∏ q∈R,(q+1))) := by dsimp [X,Y]; ring
         _ = _ := by rw [prod_sdiff red]; exact balance
  have vals (r : ℕ) : X.factorization r+Y.factorization r =
      (if r=2 then a+1 else 0)+(if r=z then e else 0)+(if r∈P then 1 else 0) := by
    have v := congrArg (fun n : ℕ => n.factorization r) joint
    change (X*Y).factorization r = (2^(a+1)*z^e*(∏ q∈P,q)).factorization r at v
    rw [Nat.factorization_mul X0 Y0,Finsupp.add_apply,
        Nat.factorization_mul (mul_ne_zero a0 z0) (id0 (Subset.rfl : P⊆P)),Finsupp.add_apply,
        Nat.factorization_mul a0 z0,Finsupp.add_apply,prime_product_val fun q hq => (hp q hq).1] at v
    simpa only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
      Nat.prime_two.factorization,zp.factorization,Finsupp.single_apply,eq_comm,
      mul_ite,mul_one,mul_zero] using v
  have no2 : 2∉P := fun h => (hp _ h).2 rfl
  have dyadic : α+β=a+1 := by simpa [α,β,no2,Ne.symm z2] using vals 2
  have core : t+Y.factorization z=e := by simpa [t,z2,zout] using vals z
  obtain ⟨members,seed,closed⟩ := reachable_divisors P (2^a+1) (fun q hq => (hp q hq).1)
  have colors (r : ℕ) (r2 : r≠2) (rz : r≠z) :
      X.factorization r=(if r∈R then 1 else 0) ∧ Y.factorization r=(if r∈B then 1 else 0) := by
    have total := vals r
    rw [if_neg r2,if_neg rz,zero_add,zero_add] at total
    by_cases rp : r∈P
    · rw [if_pos rp] at total
      by_cases rr : r∈R
      · have xb := ((hp r rp).1.dvd_iff_one_le_factorization X0).mp ((members r rp).mpr rr)
        have nb : r∉B := fun h => (mem_sdiff.mp h).2 rr
        rw [if_pos rr,if_neg nb]
        omega
      · have xn := Nat.factorization_eq_zero_of_not_dvd (mt (members r rp).mp rr)
        change X.factorization r=0 at xn
        rw [if_neg rr,if_pos (mem_sdiff.mpr ⟨rp,rr⟩ : r∈B)]
        omega
    · have nr : r∉R := fun h => rp (red h)
      have nb : r∉B := fun h => rp (blue h)
      rw [if_neg rp] at total
      simp only [if_neg nr,if_neg nb]; omega
  have xform := product_from_valuations X0 zp z2 (fun q hq => (hp q (red hq)).1)
    (fun h => no2 (red h)) (fun h => zout (red h)) (fun r r2 rz => (colors r r2 rz).1)
  have yform := product_from_valuations Y0 zp z2 (fun q hq => (hp q (blue hq)).1)
    (fun h => no2 (blue h)) (fun h => zout (blue h)) (fun r r2 rz => (colors r r2 rz).2)
  have rem : Y.factorization z=e-t := by omega
  rw [rem] at yform
  have inBlue (p : ℕ) (ps : p∈P) (div : p∣Y) : p∈B := by
    have pz : p≠z := fun eq => zout (eq ▸ ps)
    have yes := ((hp p ps).1.dvd_iff_one_le_factorization Y0).mp div
    have v := (colors p (hp p ps).2 pz).2
    by_contra nb
    rw [if_neg nb] at v
    omega
  refine ⟨dyadic,core,xform,yform,seed,closed,?_,?_⟩
  · exact fun p ps div => inBlue p ps (div.trans (dvd_mul_right ..))
  · intro q qb p ps div
    exact inBlue p ps ((div.trans (dvd_prod_of_mem (fun r : ℕ => r+1) qb)).trans (dvd_mul_left ..))

/-- The product of the local ratios over a subset is at most the product
over its containing set, in a denominator-free form. -/
private theorem subset_ratios {I S : Finset ℕ} (sub : I⊆S) :
    (∏ q∈I,(q+1))*(∏ q∈S,q) ≤ (∏ q∈I,q)*(∏ q∈S,(q+1)) := by
  have r := prod_sdiff (f:=fun q : ℕ => q) sub
  have s := prod_sdiff (f:=fun q : ℕ => q+1) sub
  have mono : (∏ q∈S\I,q) ≤ ∏ q∈S\I,(q+1) := prod_le_prod' fun q _ => Nat.le_succ q
  rw [←r,←s]
  calc _ = ((∏ q∈I,(q+1))*(∏ q∈I,q))*(∏ q∈S\I,q) := by ring
       _ ≤ ((∏ q∈I,(q+1))*(∏ q∈I,q))*(∏ q∈S\I,(q+1)) := Nat.mul_le_mul_left _ mono
       _ = _ := by ring

private theorem source_ratio {x s w r A D : ℕ} (spos : 0<s) (rpos : 0<r) (Dpos : 0<D)
    (eq : (x+1)*s=w*r) (bound : A*r≤D*s) : A*x<D*w := by
  apply (Nat.mul_lt_mul_right rpos).mp
  calc (A*x)*r = x*(A*r) := by ring
       _ ≤ x*(D*s) := Nat.mul_le_mul_left x bound
       _ < D*((x+1)*s) := by have pos := Nat.mul_pos Dpos spos; nlinarith
       _ = (D*w)*r := by rw [eq]; ring

/-- Every selection of simple primes in either component gives a rational
endpoint for the same dyadic power. -/
theorem root_windows {a e z α β t : ℕ} {R B : Finset ℕ} (zp : 0<z)
    (rp : ∀ q∈R,0<q) (bp : ∀ q∈B,0<q) (binary : α+β=a+1) (te : t≤e)
    (red : (2^a+1)*(∏ q∈R,(q+1))=2^α*z^t*(∏ q∈R,q))
    (blue : (1+z^e)*(∏ q∈B,(q+1))=2^β*z^(e-t)*(∏ q∈B,q)) :
    (∀ I⊆R, (∏ q∈I,(q+1))*2^β < 2*(∏ q∈I,q)*z^t) ∧
    (∀ J⊆B, (∏ q∈J,(q+1))*z^t < (∏ q∈J,q)*2^β) := by
  have pos (S : Finset ℕ) : 0<∏ q∈S,(q+1) := prod_pos fun q _ => Nat.succ_pos q
  constructor
  · intro I sub
    let A := ∏ q∈I,(q+1)
    let D := ∏ q∈I,q
    have w : A*2^a < D*(2^α*z^t) := source_ratio (pos R) (prod_pos rp)
      (prod_pos fun q hq => rp q (sub hq)) red (subset_ratios sub)
    have rise : 2^α*2^β=2^a*2 := by rw [←pow_add,binary,pow_succ]
    apply (Nat.mul_lt_mul_right (pow_pos (by decide : 0<(2:ℕ)) a)).mp
    change (A*2^β)*2^a < (2*D*z^t)*2^a
    calc (A*2^β)*2^a = (A*2^a)*2^β := by ring
         _ < (D*(2^α*z^t))*2^β := Nat.mul_lt_mul_of_pos_right w (by positivity)
         _ = (D*z^t)*(2^α*2^β) := by ring
         _ = _ := by rw [rise]; ring
  · intro J sub
    let C := ∏ q∈J,(q+1)
    let D := ∏ q∈J,q
    have blue' : (z^e+1)*(∏ q∈B,(q+1))=2^β*z^(e-t)*(∏ q∈B,q) := by rwa [Nat.add_comm (z^e)]
    have w : C*z^e < D*(2^β*z^(e-t)) := source_ratio (pos B) (prod_pos bp)
      (prod_pos fun q hq => bp q (sub hq)) blue' (subset_ratios sub)
    apply (Nat.mul_lt_mul_right (pow_pos zp (e-t))).mp
    change (C*z^t)*z^(e-t) < (D*2^β)*z^(e-t)
    calc (C*z^t)*z^(e-t) = C*z^e := by rw [Nat.mul_assoc,←pow_add,Nat.add_sub_of_le te]
         _ < D*(2^β*z^(e-t)) := w
         _ = _ := by ring

/-- The four small primes 3, 5, 7 and 13 produce the endpoints 64/65
and 16/13 depending on which component supplies 13. -/
theorem small_windows {z β t : ℕ} {R B : Finset ℕ} (three : 3∈R) (five : 5∈R)
    (red : ∀ I⊆R, (∏ q∈I,(q+1))*2^β < 2*(∏ q∈I,q)*z^t)
    (blue : ∀ J⊆B, (∏ q∈J,(q+1))*z^t < (∏ q∈J,q)*2^β) :
    4*2^β<5*z^t ∧ z^t<2^β ∧
    (7∈R → 13∈R → 64*2^β<65*z^t ∧ ∀ r∈B, 64<r) ∧
    (7∈B → 13∈B → 16*z^t<13*2^β) := by
  have first := red {3,5} (by intro r hr; simp only [mem_insert,mem_singleton] at hr; rcases hr with rfl|rfl <;> assumption)
  have bottom := blue ∅ (empty_subset _)
  norm_num [prod_insert] at first bottom
  refine ⟨by omega,by omega,?_,?_⟩
  · intro seven thirteen
    have interval := red {3,5,7,13} (by
      intro r hr
      simp only [mem_insert,mem_singleton] at hr
      rcases hr with rfl|rfl|rfl|rfl <;> assumption)
    norm_num [prod_insert] at interval
    have hi : 64*2^β<65*z^t := by omega
    refine ⟨hi,?_⟩
    intro r rb
    have other := blue {r} (singleton_subset_iff.mpr rb)
    simp only [prod_singleton] at other
    by_contra! le
    have m := Nat.mul_le_mul_right (2^β-z^t) le
    have equality : r*(2^β-z^t)+r*z^t=r*2^β := by
      rw [←mul_add,Nat.sub_add_cancel (Nat.le_of_lt bottom)]
    nlinarith
  · intro seven thirteen
    have two := blue {7,13} (by intro r hr; simp only [mem_insert,mem_singleton] at hr; rcases hr with rfl|rfl <;> assumption)
    norm_num [prod_insert] at two
    omega

/-- The excess of the product of local abundancies is at most
(2^card-1)/m when all entries are at least m. -/
private theorem min_ratio_gain (S : Finset ℕ) {m : ℕ} (mp : 0 < m)
    (least : ∀ x∈S,m≤x) :
    m*(∏ x∈S,(x+1)) ≤ (m+(2^S.card-1))*(∏ x∈S,x) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert r T fresh ih =>
    have rm := least r (mem_insert_self ..)
    have rtpos : 0<r := mp.trans_le rm
    have ihBound := ih (fun x hx => least x (mem_insert_of_mem hx))
    let k := 2^T.card-1
    have two : 2^T.card=k+1 := by have := Nat.two_pow_pos T.card; dsimp [k]; omega
    have next : 2^(T.card+1)-1=2*k+1 := by rw [pow_succ,two]; omega
    have cost : k≤r*k := Nat.le_mul_of_pos_left k rtpos
    have add : (r+1)*(m+k)≤(m+(2*k+1))*r := by nlinarith
    rw [prod_insert fresh,prod_insert fresh,card_insert_of_notMem fresh,next]
    calc m*((r+1)*(∏ x∈T,(x+1))) = (r+1)*(m*(∏ x∈T,(x+1))) := by ring
         _ ≤ (r+1)*((m+k)*(∏ x∈T,x)) := Nat.mul_le_mul_left _ ihBound
         _ = ((r+1)*(m+k))*(∏ x∈T,x) := by ring
         _ ≤ ((m+(2*k+1))*r)*(∏ x∈T,x) := Nat.mul_le_mul_right _ add
         _ = _ := by ring

/-- An integer gap in the ratio bounds the least denominator. -/
private theorem min_product_bound {S : Finset ℕ} {A D m : ℕ} (non : S.Nonempty)
    (dpos : 0<D) (pos : ∀ q∈S,0<q) (ms : m∈S) (least : ∀ q∈S,m≤q)
    (eq : D*(∏ x∈S,(x+1))=A*(∏ x∈S,x)) : m≤D*(2^S.card-1) := by
  let X := ∏ q∈S,q
  let Y := ∏ q∈S,(q+1)
  have xp : 0<X := prod_pos pos
  have rel : D*Y=A*X := eq
  have strict : X<Y := prod_lt_prod_of_nonempty (fun q hq => pos q hq) (fun q _ => Nat.lt_succ_self q) non
  have grown : D*X<A*X := (Nat.mul_lt_mul_of_pos_left strict dpos).trans_eq rel
  have more : D<A := (Nat.mul_lt_mul_right xp).mp grown
  have bounded := min_ratio_gain S (pos m ms) least
  change m*Y≤(m+(2^S.card-1))*X at bounded
  have close : ((D+1)*m)*X ≤ (D*(m+(2^S.card-1)))*X := calc
    ((D+1)*m)*X ≤ (A*m)*X := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ more)
    _ = m*(A*X) := by ring
    _ = D*(m*Y) := by rw [←rel]; ring
    _ ≤ D*((m+(2^S.card-1))*X) := Nat.mul_le_mul_left _ bounded
    _ = _ := by ring
  have c := Nat.le_of_mul_le_mul_right close xp
  nlinarith

/-- A constructive uniform bound on every denominator in an exact product
of at most k unitary abundancies, using only the initial denominator D. -/
theorem product_coordinates (N k : ℕ) (kn : k≤N) {S : Finset ℕ} {A D : ℕ}
    (size : S.card≤k) (dpos : 0<D) (pos : ∀ x∈S,0<x)
    (eq : D*(∏ x∈S,(x+1))=A*(∏ x∈S,x)) :
    let f := fun b : ℕ => (2^N+1)*b^2
    ∀ x∈S, x≤f^[k] D := by
  classical
  intro f
  have mono : Monotone f := by
    intro b b' le
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 2)
  have grow (b : ℕ) : b≤f b := by
    change b≤(2^N+1)*b^2
    have sq : b≤b^2 := by nlinarith [Nat.mul_self_le_mul_self_iff.mpr (Nat.zero_le b)]
    exact sq.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  induction k generalizing S A D with
  | zero =>
    have empty : S=∅ := card_eq_zero.mp (by omega)
    simp [empty]
  | succ k ih =>
    intro x xs
    let m := S.min' ⟨x,xs⟩
    have ms : m∈S := min'_mem _ _
    have least (q : ℕ) (qs : q∈S) : m≤q := min'_le S q qs
    have sm := min_product_bound ⟨x,xs⟩ dpos pos ms least eq
    have power : 2^S.card≤2^N := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (size.trans kn)
    have mp : m≤D*2^N := sm.trans (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans power))
    have db : D*(m+1)≤f D := by
      change D*(m+1)≤(2^N+1)*D^2
      nlinarith [Nat.mul_le_mul_left D mp,Nat.mul_le_mul_left D (show 1≤D from dpos)]
    have rk := mono.iterate k
    rw [Function.iterate_succ_apply]
    by_cases isMin : x=m
    · rw [isMin]
      have mb : m≤D*(m+1) := (Nat.le_succ m).trans (Nat.le_mul_of_pos_left _ dpos)
      have iterGrow : ∀ j b, b≤f^[j] b := by
        intro j b
        induction j with
        | zero => exact le_rfl
        | succ j h => rw [Function.iterate_succ_apply']; exact h.trans (grow _)
      exact (mb.trans db).trans (iterGrow k _)
    · have smaller := card_erase_add_one ms
      have eq' : (D*(m+1))*(∏ v∈S.erase m,(v+1))=(A*m)*(∏ v∈S.erase m,v) := by
        rw [mul_assoc,mul_assoc,mul_prod_erase _ (fun v : ℕ => v+1) ms,
          mul_prod_erase _ (fun v : ℕ => v) ms]
        exact eq
      have limit := ih (by omega) (S:=S.erase m) (A:=A*m) (D:=D*(m+1)) (by omega)
        (Nat.mul_pos dpos (Nat.succ_pos _)) (fun y hy => pos y (mem_of_mem_erase hy)) eq' x (mem_erase.mpr ⟨isMin,xs⟩)
      exact limit.trans (rk db)

/-- The repeated prime power itself is a denominator of the component
ratio. Its size and that of every simple prime in this component are thus
effectively bounded in terms of z and the exponent received from the
binary component. -/
theorem core_coordinates {e z β t : ℕ} {B : Finset ℕ} (zp : z.Prime) (z2 : z≠2)
    (ep : 0<e) (te : t≤e) (out : z∉B) (bp : ∀ q∈B,q.Prime ∧ q≠2)
    (bv : β=((1+z^e)*(∏ q∈B,(q+1))).factorization 2)
    (blue : (1+z^e)*(∏ q∈B,(q+1))=2^β*z^(e-t)*(∏ q∈B,q)) :
    let f := fun b : ℕ => (2^β+1)*b^2
    B.card+1 ≤ β ∧ ∀ x∈insert (z^e) B, x≤f^[β] (z^t) := by
  classical
  have zodd := zp.odd_of_ne_two z2
  have evenSupply : 1≤(1+z^e).factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp
      (by have := Nat.odd_iff.mp (zodd.pow (n:=e)); omega)
  have ones : B.card ≤ ∑ q∈B,(q+1).factorization 2 := by
    calc B.card = ∑ _q∈B,1 := by simp
         _ ≤ _ := sum_le_sum fun q qb =>
           (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero q)).mp
             (by have := Nat.odd_iff.mp ((bp q qb).1.odd_of_ne_two (bp q qb).2); omega)
  have product0 : (∏ q∈B,(q+1))≠0 := prod_ne_zero_iff.mpr (fun _ _ => Nat.succ_ne_zero _)
  rw [Nat.factorization_mul (by positivity) product0,Finsupp.add_apply,
      Nat.factorization_prod_apply (fun _ _ => Nat.succ_ne_zero _)] at bv
  change β=(1+z^e).factorization 2+∑ q∈B,(q+1).factorization 2 at bv
  have count : B.card+1≤β := by omega
  have outside : z^e∉B := by
    intro mem
    have same := (Nat.prime_dvd_prime_iff_eq zp (bp _ mem).1).mp (dvd_pow_self z ep.ne')
    exact out (same ▸ mem)
  have zt : z^t*z^(e-t)=z^e := by rw [←pow_add,Nat.add_sub_of_le te]
  have eq : z^t*(∏ q∈insert (z^e) B,(q+1))=2^β*(∏ q∈insert (z^e) B,q) := by
    rw [prod_insert outside,prod_insert outside]
    calc z^t*((z^e+1)*(∏ q∈B,(q+1))) = z^t*((1+z^e)*(∏ q∈B,(q+1))) := by rw [Nat.add_comm (z^e)]
         _ = z^t*(2^β*z^(e-t)*(∏ q∈B,q)) := by rw [blue]
         _ = 2^β*((z^t*z^(e-t))*(∏ q∈B,q)) := by ring
         _ = _ := by rw [zt]
  have pos (x : ℕ) (xs : x∈insert (z^e) B) : 0<x := by
    rcases mem_insert.mp xs with rfl|mem
    · exact pow_pos zp.pos _
    · exact (bp x mem).1.pos
  have size : (insert (z^e) B).card≤β := by rwa [card_insert_of_notMem outside]
  exact ⟨count,product_coordinates β β le_rfl size (pow_pos zp.pos t) pos eq⟩

theorem binary_exponent_range {z β t : ℕ} (lo : 13≤z) (hi : z≤499)
    (s : 4*2^β<5*z^t) (g : z^t<2^β) : 0<t ∧ 3*t<β ∧ β≤9*t := by
  have positive : 0<t := by
    by_contra! no
    have tz : t=0 := by omega
    rw [tz,pow_zero] at s g
    omega
  have low : (2:ℕ)^(3*t)≤z^t := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by omega : 2^3≤z) t
  have high : z^t≤(2:ℕ)^(9*t) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by omega : z≤2^9) t
  have top : (2:ℕ)^β < 2^(9*t+1) := by
    rw [pow_succ]
    omega
  exact ⟨positive,(Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp (low.trans_lt g),
    Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp top)⟩

/-- When the binary component supplies exactly one copy of the repeated
prime, either sharpened interval determines both z and β. -/
theorem one_copy_windows {z β : ℕ} (zp : z.Prime) (lo : 13≤z) (hi : z≤499)
    (mod3 : z%3=1) (b : β≤9) :
    (64*2^β<65*z → z<2^β → z=127 ∧ β=7) ∧
    (4*2^β<5*z → 16*z<13*2^β → z=103 ∧ β=7) := by
  have composite (q : ℕ) (bad : ¬q.Prime) : z≠q := fun e => bad (e ▸ zp)
  have n253 := composite 253 (Nat.not_prime_of_dvd_of_lt (by decide : 11∣253) (by decide) (by decide))
  have n205 := composite 205 (Nat.not_prime_of_dvd_of_lt (by decide : 5∣205) (by decide) (by decide))
  have n412 := composite 412 (Nat.not_prime_of_dvd_of_lt (by decide : 2∣412) (by decide) (by decide))
  have n415 := composite 415 (Nat.not_prime_of_dvd_of_lt (by decide : 5∣415) (by decide) (by decide))
  constructor <;> intro left right <;> interval_cases β <;> norm_num at left right ⊢ <;> omega

/-- Iterating the denominator estimate gives an explicit bound for the
whole repeated exponent from its contribution in the binary component. -/
theorem exponent_from_supply {z e β t : ℕ} (large : 13≤z) (tp : 0<t)
    (window : 4*2^β<5*z^t) (limit : z^e≤(fun b : ℕ => (2^β+1)*b^2)^[β] (z^t)) :
    e≤t*(3*2^β-2) := by
  let s := z^t
  let f := fun b : ℕ => (2^β+1)*b^2
  change z^e≤f^[β] s at limit
  have big : 2 ≤ s := (by omega : 2≤z).trans (le_self_pow (by omega : 1≤z) tp.ne')
  change 4*2^β<5*s at window
  have coeff : 2^β+1 ≤ s^2 := by nlinarith [Nat.mul_le_mul_right s big]
  have step {b j : ℕ} (le : b ≤ s^j) : f b ≤ s^(2+j*2) := by
    change (2^β+1)*b^2 ≤ s^(2+j*2)
    rw [pow_add,pow_mul]
    exact Nat.mul_le_mul coeff (Nat.pow_le_pow_left le _)
  have iter (k : ℕ) : f^[k] s ≤ s^(3*2^k-2) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have idx : 2+(3*2^k-2)*2=3*2^(k+1)-2 := by
        rw [pow_succ]
        have := Nat.two_pow_pos k
        omega
      rw [Function.iterate_succ_apply',←idx]
      exact step ih
  have total : z^e≤z^(t*(3*2^β-2)) := by
    rw [pow_mul]
    exact limit.trans (iter β)
  exact (Nat.pow_le_pow_iff_right (by omega : 1<z)).mp total

/-- Any uncancelled copy of the repeated prime on the blue side has a simple supplier. -/
theorem smallBlueSupplier {z e β t : ℕ} {B : Finset ℕ} (zp : z.Prime) (less : t<e)
    (blue : (1+z^e)*(∏ q∈B,(q+1))=2^β*z^(e-t)*(∏ q∈B,q)) :
    ∃ q∈B, z∣q+1 := by
  have d : z∣z^(e-t) := dvd_pow_self _ (by omega)
  have rhs : z∣2^β*z^(e-t)*(∏ q∈B,q) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d _) _
  rw [←blue] at rhs
  rcases zp.dvd_mul.mp rhs with first | second
  · exact (zp.not_dvd_one ((Nat.dvd_add_left (dvd_pow_self z (by omega : e≠0))).mp first)).elim
  · exact (zp.prime.dvd_finsetProd_iff (fun q : ℕ => q+1)).mp second

private theorem smallBlueLimit {z e : ℕ} {B : Finset ℕ} (zo : Odd z)
    (bo : ∀ q∈B, Odd q)
    (blue : (1+z^e)*(∏ q∈B,(q+1))=2^7*z^(e-1)*(∏ q∈B,q)) :
    ¬ 256∣(1+z^e)*(∏ q∈B,(q+1)) := by
  have po : Odd (∏ q∈B,q) := by
    apply Nat.not_even_iff_odd.mp
    intro even
    obtain ⟨q,hq,d⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp
      (even_iff_two_dvd.mp even)
    exact (bo q hq).not_two_dvd_nat d
  intro h
  rw [blue, Nat.mul_assoc] at h
  exact ((zo.pow (n:=e-1)).mul po).not_two_dvd_nat
    (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<128) h)

private theorem smallModuloFour {z e : ℕ}
    (d2 : z^2 ≡ 4 [MOD 5]) (d4 : z^4 ≡ 1 [MOD 5])
    (absent : ¬5∣1+z^e) (notOdd : ¬Odd e) : 4∣e := by
  have rem : e%4≠2 := by
    intro two
    have form : e=4*(e/4)+2 := by omega
    have w : z^e ≡ 4 [MOD 5] := by
      rw [form, pow_add, pow_mul]
      simpa only [one_pow,one_mul] using ((d4.pow (e/4)).mul d2)
    exact absent (((w.add_left 1).dvd_iff (dvd_refl 5)).mpr (by decide))
  have ev := Nat.even_iff.mp (Nat.not_odd_iff_even.mp notOdd)
  omega

theorem smallSingle127 {e : ℕ} {B : Finset ℕ} (elo : 2≤e)
    (bo : ∀ q∈B, Odd q) (absent : ¬5∣1+127^e)
    (blue : (1+127^e)*(∏ q∈B,(q+1))=2^7*127^(e-1)*(∏ q∈B,q)) :
    4∣e := by
  obtain ⟨q,hq,_⟩ := smallBlueSupplier (by decide : Nat.Prime 127) (by omega : 1<e) blue
  apply smallModuloFour (z:=127) (by decide) (by decide) absent
  intro odd
  have shift : 128∣1+127^e := by
    simpa only [one_pow, Nat.add_comm 1] using (odd.nat_add_dvd_pow_add_pow 127 1)
  have two : 2∣q+1 := by have := Nat.odd_iff.mp (bo q hq); omega
  have whole : 2∣∏ q∈B,(q+1) := two.trans (Finset.dvd_prod_of_mem (fun p : ℕ => p+1) hq)
  exact smallBlueLimit (by decide : Odd 127) bo blue (Nat.mul_dvd_mul shift whole)

theorem smallSingle103 {e : ℕ} {B : Finset ℕ} (elo : 2≤e)
    (bo : ∀ q∈B, Odd q) (seven : 7∈B) (thirteen : 13∈B) (absent : ¬5∣1+103^e)
    (blue : (1+103^e)*(∏ q∈B,(q+1))=2^7*103^(e-1)*(∏ q∈B,q)) :
    4∣e := by
  obtain ⟨q,hq,hit⟩ := smallBlueSupplier (by decide : Nat.Prime 103) (by omega : 1<e) blue
  have diff7 : q≠7 := by rintro rfl; exact (by decide : ¬103∣7+1) hit
  have diff13 : q≠13 := by rintro rfl; exact (by decide : ¬103∣13+1) hit
  apply smallModuloFour (z:=103) (by decide) (by decide) absent
  intro odd
  have raw : 104∣1+103^e := by
    simpa only [one_pow, Nat.add_comm 1] using (odd.nat_add_dvd_pow_add_pow 103 1)
  have shift : 8∣1+103^e := (by decide : 8∣104).trans raw
  have two : 2∣q+1 := by have := Nat.odd_iff.mp (bo q hq); omega
  have sub : insert q ({7,13} : Finset ℕ) ⊆ B := Finset.insert_subset hq
    (Finset.insert_subset seven (Finset.singleton_subset_iff.mpr thirteen))
  have whole := Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p+1) sub
  have fresh : q∉({7,13} : Finset ℕ) := by simp [diff7,diff13]
  rw [Finset.prod_insert fresh, Finset.prod_insert (by decide : (7:ℕ)∉({13} : Finset ℕ)),
    Finset.prod_singleton] at whole
  have more : 32∣∏ q∈B,(q+1) :=
    (Nat.mul_dvd_mul two (by decide : 16∣(7+1)*(13+1))).trans whole
  exact smallBlueLimit (by decide : Odd 103) bo blue (Nat.mul_dvd_mul shift more)

private def seedExcluded : Finset ℕ := {5,9,11,13,17,19,23,29,31}

/-- The row for 6i+1 records an annihilating exponent of minus four
and a prime-power witness. Composite rows record a nontrivial divisor. -/
private def smallOrderData : Array (ℕ × ℕ) := #[
  (1,0),(6,2),(3,3),(18,2),(5,0),(10,2),(9,9),(14,2),(7,0),(5,0),
  (15,5),(66,2),(18,2),(78,2),(5,0),(7,0),(24,2),(102,2),(9,9),(5,0),
  (11,0),(14,2),(7,0),(138,2),(5,0),(30,2),(13,13),(162,2),(13,0),(5,0),
  (45,5),(11,0),(48,2),(198,2),(5,0),(210,2),(7,0),(74,2),(19,19),(5,0),
  (12,2),(13,0),(11,0),(7,0),(5,0),(270,2),(23,23),(94,2),(17,0),(5,0),
  (7,0),(102,2),(39,13),(11,0),(5,0),(30,2),(42,2),(7,0),(87,29),(5,0),
  (19,0),(366,2),(93,31),(378,2),(5,0),(17,0),(11,11),(13,0),(51,17),(5,0),
  (105,5),(7,0),(36,2),(146,2),(5,0),(11,0),(19,19),(462,2),(7,0),(5,0),
  (13,0),(486,2),(17,0),(166,2)]

private def smallSeedWitness (p : ℕ) : ℕ × ℕ := (smallOrderData[p/6]?).getD (0,0)

private abbrev SmallSeedOrderRow (p : ℕ) : Prop :=
  let d := (smallSeedWitness p).2
  let N := (smallSeedWitness p).1
  let r := if d=9 then 3 else d
  let b := if d=9 then 2 else 1
  r.Prime ∧ r^b ∣ N ∧ ((-4:ℤ)^N ≡ 1 [ZMOD p]) ∧ ¬((-4:ℤ)^(N/r) ≡ 1 [ZMOD p]) ∧
  (r^b=2 ∨ (p=13 ∧ r^b=3) ∨ r^b ∈ seedExcluded)

set_option maxRecDepth 6000 in
private theorem small_seed_order_row {p : ℕ} (pp : p.Prime) (odd : Odd p)
    (md : p%3=1) (hi : p≤499) : SmallSeedOrderRow p := by
  have check : ∀ j : Fin 84, let p := 6*j.val+1
      let f := (smallSeedWitness p).1
      p=1 ∨ (1<f ∧ f<p ∧ f ∣ p) ∨ SmallSeedOrderRow p := by decide +kernel
  obtain ⟨k,hk⟩ := odd
  have form : 6*(p/6)+1=p := by omega
  have h := check ⟨p/6,by omega⟩
  dsimp only at h
  rw [form] at h
  rcases h with one | ⟨big,lt,dv⟩ | row
  · exact False.elim (pp.ne_one one)
  · rcases (Nat.dvd_prime pp).mp dv with eq|eq <;> omega
  · exact row

private theorem small_seed_forced_power {O N r b : ℕ} (rp : r.Prime)
    (on : O ∣ N) (non : ¬O ∣ N/r) (pow : r^b ∣ N) : r^b ∣ O := by
  obtain ⟨j,hj⟩ := on
  have cop : ¬r ∣ j := by
    rintro ⟨k,hk⟩
    apply non
    rw [hj,hk,show O*(r*k)=(O*k)*r by ac_rfl,Nat.mul_div_cancel _ rp.pos]
    exact dvd_mul_right _ _
  exact ((rp.coprime_iff_not_dvd.mpr cop).pow_left b).dvd_of_dvd_mul_right (hj ▸ pow)

private theorem seed_power_cycle {c t p : ℕ} (period : c^t ≡ 1 [MOD p]) (k : ℕ) :
    c^k ≡ c^(k%t) [MOD p] := by
  have h := (period.pow (k/t)).mul_left (c^(k%t))
  rwa [←pow_mul,←pow_add,Nat.mod_add_div,one_pow,mul_one] at h

private theorem seed_bad_prime {N : ℕ} (mod3 : N%3=2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ p%3=2 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    let p := N.minFac
    have pp : p.Prime := Nat.minFac_prime (by omega)
    have pd : p ∣ N := Nat.minFac_dvd _
    by_cases p2 : p%3=2
    · exact ⟨p,pp,pd,p2⟩
    have pn : ¬3 ∣ p := fun d => by have := d.trans pd; omega
    have p1 : p%3=1 := by omega
    obtain ⟨b,hb⟩ := pd
    have small : b < N := by nlinarith only [pp.two_le,hb,show 0 < N by omega]
    have b2 : b%3=2 := by rwa [hb,Nat.mul_mod,p1,one_mul,Nat.mod_mod] at mod3
    obtain ⟨s,sp,sd,s2⟩ := ih b small b2
    exact ⟨s,sp,sd.trans (hb ▸ dvd_mul_left _ _),s2⟩

private theorem seed_period_dvd {u t p : ℕ} (h : 4^t ≡ 1 [MOD p])
    (pd : p ∣ 4^u+1) : p ∣ 4^(u%t)+1 := by
  have r := (seed_power_cycle h u).add_right 1
  exact Nat.modEq_zero_iff_dvd.mp (r.symm.trans (Nat.modEq_zero_iff_dvd.mpr pd))

private theorem seed_unreduce {d t u : ℕ} (dt : d ∣ t) (du : d ∣ u%t) : d ∣ u := by
  rw [← Nat.mod_add_div u t]
  exact dvd_add du (dt.mul_right _)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
/-- The binary seed is squarefree. Before 500 its prime support is precisely
5 and, when the exponent is divisible by three, 13. -/
theorem small_seed_profile {a e z : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p≠2) (hz : z.Prime) (lo : 13 ≤ z) (hi : z ≤ 499)
    (z3 : z%3=1)
    (bal : (2^a+1)*(1+z^e)*∏ p ∈ P, (p+1) = 2^(a+1)*z^e*∏ p ∈ P, p)
    (a4 : a%4=2) (a20 : a%20≠10) :
    Squarefree (2^a+1) ∧ (13 ∣ 2^a+1 ↔ 3 ∣ a) ∧
    ∀ p : ℕ, p.Prime → p ∣ 2^a+1 → p=5 ∨ p=13 ∨ 499 < p := by
  have hK : ∀ r : ℕ, r.Prime → r ∣ z^e → r ∈ ({z} : Finset ℕ) :=
    fun r rp rd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq rp hz).mp (rp.dvd_of_dvd_pow rd))
  obtain ⟨step,root,unique,spent,square,_,_,_⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hP hK bal
  let u := a/2
  have au : a=2*u := by dsimp [u]; omega
  have uodd : Odd u := ⟨a/4,by dsimp [u]; omega⟩
  have seed : 2^a=4^u := by rw [au,pow_mul]; rfl
  have embed (d : ℕ) (du : d ∣ u) : 4^d+1 ∣ 2^a+1 := by
    obtain ⟨j,hj⟩ := du
    have jo : Odd j := ((Nat.odd_mul.mp (hj ▸ uodd))).2
    simpa only [seed,hj,pow_mul,one_pow] using jo.nat_add_dvd_pow_add_pow (4^d) 1
  have f5 : 5 ∣ 2^a+1 := by simpa only [pow_one] using embed 1 (one_dvd _)
  have P5 : 5 ∈ P := root 5 (by decide) (by decide) (by simp; omega) f5
  have no5 : ∀ p ∈ P, ¬5 ∣ p+1 := spent 5 (by decide) (by decide) (by simp; omega) f5
  have only5 (p : ℕ) (pP : p ∈ P) (p3 : 3 ∣ p+1) : p=5 :=
    unique 3 (by decide) (by decide) (by simp; omega) p pP 5 P5 p3 (by decide)
  have fromSeed {p : ℕ} (pp : p.Prime) (pn : p≠2) (pz : p≠z) (d : p ∣ 2^a+1) : p ∈ P :=
    root p pp pn (by simpa using pz) d
  have fromShift {p q : ℕ} (pp : p.Prime) (pn : p≠2) (pz : p≠z)
      (qP : q ∈ P) (d : p ∣ q+1) : p ∈ P := step p pp pn (by simpa using pz) q qP d
  have noTwo : ¬2 ∣ 2^a+1 := by
    have d : 2 ∣ 2^a := dvd_pow_self _ (by omega : a≠0)
    intro v
    have := (Nat.dvd_add_right d).mp v
    omega
  have bad {D : ℕ} (dd : D ∣ 2^a+1) (D3 : D%3=2) (D5 : ¬5 ∣ D) : False := by
    obtain ⟨p,pp,pd,p3⟩ := seed_bad_prime D3
    have d := pd.trans dd
    have pP := fromSeed pp (fun eq => noTwo (eq ▸ d)) (by clear * - p3 z3; omega) d
    have eq := only5 p pP (by clear * - p3; omega)
    exact D5 (eq ▸ pd)
  have excluded (d : ℕ) (ds : d ∈ seedExcluded) : ¬d ∣ u := by
    intro hd
    have whole := embed d hd
    simp only [seedExcluded,Finset.mem_insert,Finset.mem_singleton] at ds
    rcases ds with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · clear * - hd a4 a20 au; omega
    · have d109 := (by decide : 109 ∣ 4^9+1).trans whole
      have eq : z=109 := by
        by_contra hn
        exact no5 109 (fromSeed (by decide) (by decide) (Ne.symm hn) d109) (by decide)
      have h37 := fromSeed (by norm_num : Nat.Prime 37) (by decide) (by clear * - eq; omega)
        ((by decide : 37 ∣ 4^9+1).trans whole)
      have h19 := fromShift (by norm_num : Nat.Prime 19) (by decide) (by clear * - eq; omega) h37 (by decide)
      exact no5 19 h19 (by decide)
    · have hgate : z=397 ∨ z=199 := by
        by_contra! neq
        have h397 := fromSeed (by norm_num : Nat.Prime 397) (by decide) (Ne.symm neq.1)
          ((by decide : 397 ∣ 4^11+1).trans whole)
        exact no5 199 (fromShift (by norm_num : Nat.Prime 199) (by decide) (Ne.symm neq.2) h397 (by decide)) (by decide)
      have h2113 := fromSeed (by norm_num : Nat.Prime 2113) (by decide) (by clear * - hi; omega)
        ((by decide : 2113 ∣ 4^11+1).trans whole)
      have h151 := fromShift (by norm_num : Nat.Prime 151) (by decide) (by clear * - hgate; omega) h2113 (by decide)
      have h19 := fromShift (by norm_num : Nat.Prime 19) (by decide) (by clear * - hgate; omega) h151 (by decide)
      exact no5 19 h19 (by decide)
    · exact bad ((by decide : 53 ∣ 4^13+1).trans whole) (by decide) (by decide)
    · exact bad ((by decide : 137 ∣ 4^17+1).trans whole) (by decide) (by decide)
    · have h525313 := fromSeed (by norm_num : Nat.Prime 525313) (by decide) (by clear * - hi; omega)
        ((by decide : 525313 ∣ 4^19+1).trans whole)
      have h262657 := fromShift (by norm_num : Nat.Prime 262657) (by decide) (by clear * - hi; omega) h525313 (by decide)
      have h11 := fromShift (by norm_num : Nat.Prime 11) (by decide) (by clear * - lo; omega) h262657 (by decide)
      exact (by decide : 11 ≠ 5) (only5 11 h11 (by decide))
    · exact bad ((by decide : 1013 ∣ 4^23+1).trans whole) (by decide) (by decide)
    · exact bad ((by decide : 107367629 ∣ 4^29+1).trans whole) (by decide) (by decide)
    · exact bad ((by decide : 8681 ∣ 4^31+1).trans whole) (by decide) (by decide)
  have small (p : ℕ) (pp : p.Prime) (pd : p ∣ 2^a+1) (p5 : p≠5) (p499 : p≤499) :
      p=13 ∧ 3 ∣ u := by
    have p2 : p≠2 := fun eq => noTwo (eq ▸ pd)
    have p3 : p%3=1 := by
      by_contra nr
      by_cases zero : p%3=0
      · have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.dvd_of_mod_eq_zero zero)
        have md : 4^u ≡ 1 [MOD 3] := by simpa only [one_pow] using (show 4 ≡ 1 [MOD 3] by decide).pow u
        change (4^u)%3=1 at md
        rw [seed,←eq] at pd
        omega
      · have pP := fromSeed pp p2 (by omega) pd
        exact p5 (only5 p pP (by omega))
    let : Fact p.Prime := ⟨pp⟩
    have zero := (ZMod.natCast_eq_zero_iff (4^u+1) p).mpr (by rwa [←seed])
    push_cast at zero
    have hu : (4:ZMod p)^u = -1 := eq_neg_of_add_eq_zero_left zero
    let x := -(4:ZMod p)
    have xu : x^u=1 := by dsimp only [x]; rw [uodd.neg_pow,hu,neg_neg]
    have ou := orderOf_dvd_iff_pow_eq_one.mpr xu
    let N := (smallSeedWitness p).1
    let d := (smallSeedWitness p).2
    let r := if d=9 then 3 else d
    let b := if d=9 then 2 else 1
    have row := small_seed_order_row pp (pp.odd_of_ne_two p2) p3 p499
    change r.Prime ∧ r^b ∣ N ∧ ((-4:ℤ)^N ≡ 1 [ZMOD p]) ∧ ¬((-4:ℤ)^(N/r) ≡ 1 [ZMOD p]) ∧
      (r^b=2 ∨ (p=13 ∧ r^b=3) ∨ r^b∈seedExcluded) at row
    obtain ⟨rp,pow,per,short,alt⟩ := row
    have link (k : ℕ) : x^k=1 ↔ ((-4:ℤ)^k ≡ 1 [ZMOD p]) := by
      simpa only [x,Int.cast_pow,Int.cast_neg,Int.cast_ofNat,Int.cast_one] using
        ZMod.intCast_eq_intCast_iff ((-4:ℤ)^k) 1 p
    have rank := small_seed_forced_power rp (orderOf_dvd_iff_pow_eq_one.mpr ((link N).mpr per))
      (fun h => short ((link _).mp (orderOf_dvd_iff_pow_eq_one.mp h))) pow
    have received := rank.trans ou
    rcases alt with two | ⟨eq,three⟩ | badIndex
    · rw [two] at received
      have := Nat.odd_iff.mp uodd
      omega
    · exact ⟨eq,three ▸ received⟩
    · exact False.elim (excluded _ badIndex received)
  have not169 : ¬169 ∣ 2^a+1 := by
    intro d
    rw [seed] at d
    have hr := seed_period_dvd (t:=78) (by decide : (4:ℕ)^78 ≡ 1 [MOD 169]) d
    have test : ∀ j : Fin 78, 169 ∣ 4^j.val+1 → 13 ∣ j.val := by decide
    exact excluded 13 (by decide) (seed_unreduce (by decide : 13 ∣ 78) (test ⟨_,Nat.mod_lt _ (by decide)⟩ hr))
  refine ⟨Nat.squarefree_iff_prime_squarefree.mpr ?_,⟨?_,?_⟩,?_⟩
  · intro p pp sq
    have pd := (dvd_mul_right p p).trans sq
    by_cases eq : p=z
    · have result := (small p pp pd (by omega) (by omega)).1
      exact not169 (by simpa only [result] using sq)
    · exact square p pp (fun h => noTwo (h ▸ pd)) (by simpa using eq) sq
  · intro d
    exact (small 13 (by decide) d (by decide) (by decide)).2.trans (au ▸ dvd_mul_left _ _)
  · intro d
    have du : 3 ∣ u := by omega
    exact (by decide : 13 ∣ 4^3+1).trans (embed 3 du)
  · intro p pp pd
    by_cases p5 : p=5
    · exact Or.inl p5
    by_cases hi' : p ≤ 499
    · exact Or.inr (Or.inl (small p pp pd p5 hi').1)
    · exact Or.inr (Or.inr (by omega))

private structure SmallSeedData (z e : ℕ) (P : Finset ℕ) : Prop where
  fromCore : ∀ q : ℕ, q.Prime → q≠2 → q≠z → q∣1+z^e → q∈P
  descend : ∀ r∈P, ∀ q : ℕ, q.Prime → q≠2 → q≠z → q∣1+r → q∈P
  residue : ∀ r∈P, (r%3=2 → r=5) ∧ r%5≠4
  coreFive : ¬5∣1+z^e
  coreSquare : ∀ q : ℕ, q.Prime → q≠2 → q≠z → ¬q*q∣1+z^e
  rowSquare : ∀ r∈P, ∀ q : ℕ, q.Prime → q≠2 → q≠z → ¬q*q∣1+r
  apart : ∀ q : ℕ, q.Prime → q≠2 → q≠z → q∣1+z^e → ∀ r∈P, ¬q∣1+r
  unique : ∀ q : ℕ, q.Prime → q≠2 → q≠z → ∀ r∈P, ∀ s∈P, q∣1+r → q∣1+s → r=s

private theorem small_seed_data {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (zp : z.Prime)
    (lo : 13≤z) (unique : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=z)
    (phase : padicValNat 2 n % 4=2) (notFive : ¬5∣1+z^n.factorization z) :
    ∃ P : Finset ℕ, SmallSeedData z (n.factorization z) P := by
  let m := padicValNat 2 n
  obtain ⟨zn,simpP⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hn.2.ne' unique
  have zm := Nat.mem_primeFactors.mpr ⟨zp,zn,hn.2.ne'⟩
  obtain ⟨pr,eq⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one hn zm (by omega) simpP
  rw [Nat.factorization_def n Nat.prime_two] at eq
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({z} : Finset ℕ))
  change (2^m+1)*(1+z^n.factorization z)*(∏ p∈P,(p+1))=2^(m+1)*z^n.factorization z*(∏ p∈P,p) at eq
  have hK := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prime_dvd_prime_pow (e:=n.factorization z) zp
  obtain ⟨up,seed,uniq,spent,_,sq,core,apart⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts pr hK eq
  have nz {r : ℕ} (ne : r≠z) : r∉({z} : Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  have d5 : 5∣2^m+1 := by
    obtain ⟨k,form⟩ : ∃k,m=4*k+2 := ⟨m/4,by dsimp only [m]; omega⟩
    have cyc := (show (2:ℕ)^4 ≡ 1 [MOD 5] by decide).pow k
    have eqm := (cyc.mul_right ((2:ℕ)^2)).add_right 1
    rw [←pow_mul,←pow_add,←form,one_pow] at eqm
    exact (eqm.dvd_iff (dvd_refl 5)).mpr (by decide)
  have p5 : (5:ℕ)∈P := seed 5 (by decide) (by decide) (nz (by omega)) d5
  refine ⟨P,fun q hq q2 qz => core q hq q2 (nz qz),
    fun r hr q hq q2 qz d => up q hq q2 (nz qz) r hr (by rwa [Nat.add_comm]),
    ?_,notFive,?_,?_,?_,?_⟩
  · intro r hr
    constructor
    · intro e
      exact uniq 3 Nat.prime_three (by decide) (nz (by omega)) r hr 5 p5
        (by clear * - e; omega) (by decide)
    · intro e
      exact spent 5 (by decide) (by decide) (nz (by omega)) d5 r hr (by clear * - e; omega)
  · intro q qp q2 qz d
    exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.S_sq pr hK eq qp q2 (nz qz)
      ((d.mul_left _).mul_right _)
  · intro r hr q qp q2 qz d
    apply sq q qp q2 (nz qz) r hr
    rwa [Nat.add_comm]
  · intro q qp q2 qz coreq r hr d
    apply apart q qp q2 (nz qz) coreq r hr
    rwa [Nat.add_comm]
  · intro q qp q2 qz r hr s hs dr ds
    exact uniq q qp q2 (nz qz) r hr s hs (by rwa [Nat.add_comm]) (by rwa [Nat.add_comm])

private def small_primes : List ℕ :=
  [11,17,19,23,29,37,41,43,53,67,71,79,83,113,139,151,157,173,199,211,229,439,457,619,877,1009,1609,1861,2017,3217,4831,4951,9661,9901,19801,35911,36721,60901,71821,83641]

private theorem small_primes_sound {q : ℕ} (hit : q∈small_primes) : q.Prime := by
  simp only [small_primes,List.mem_cons,List.mem_nil_iff,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

private def small_walk (z v : ℕ) : List ℕ → Bool
  | [] => false
  | q::tail => decide (q∈small_primes ∧ q≠2 ∧ q≠z ∧ q∣v) &&
      (decide ((q%3=2 ∧ q≠5) ∨ q%5=4) || small_walk z (1+q) tail)

private theorem small_walk_false {z e : ℕ} {P : Finset ℕ} (D : SmallSeedData z e P)
    (path : List ℕ) {v : ℕ}
    (source : ∀ q : ℕ, q.Prime → q≠2 → q≠z → q∣v → q∈P) :
    small_walk z v path=true → False := by
  induction path generalizing v with
  | nil => simp [small_walk]
  | cons q rest ih =>
    intro test
    simp only [small_walk,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at test
    obtain ⟨⟨qp,q2,qz,dv⟩,bad⟩ := test
    have mem := source q (small_primes_sound qp) q2 qz dv
    rcases bad with (⟨res,q5⟩|res) | more
    · exact q5 ((D.residue q mem).1 res)
    · exact (D.residue q mem).2 res
    · exact ih (D.descend q mem) more

private def small_rows : List (ℕ × List ℕ × List ℕ) :=
  [(13,[],[]),(19,[],[]),(31,[],[37,19]),(37,[19],[]),
   (43,[11],[]),(61,[],[1861,19]),(67,[17],[]),(73,[37,19],[]),
   (79,[],[]),(97,[],[]),(103,[],[]),(109,[],[457,229]),
   (127,[],[]),(139,[],[9661,4831,151,19]),(151,[19],[877,439]),(157,[79],[]),
   (163,[41],[]),(181,[],[]),(193,[],[]),(199,[],[19801,9901,4951,619]),
   (211,[53],[113]),(223,[],[]),(229,[],[2017,1009]),(241,[11],[113]),
   (271,[17],[36721,43,11]),(277,[139],[]),(283,[71],[]),(307,[11],[]),
   (313,[157,79],[]),(331,[83],[29]),(337,[],[]),(349,[],[60901,37,19]),
   (367,[23],[]),(373,[11],[]),(379,[],[71821,35911,67,17]),(397,[199],[]),
   (409,[],[83641,3217,1609]),(421,[211,53],[17]),(433,[],[]),(439,[],[173]),
   (457,[229],[]),(463,[29],[]),(487,[],[]),(499,[],[157,79])]

private def odd_candidates : List ℕ := [13,31,61,97,103,127,181,193,223,337,433,487]
private def twice_candidates : List ℕ := [19,79,181]

private def small_test (allowed : List ℕ) (z b : ℕ) (path : List ℕ) : Bool :=
  decide (z∈allowed) || decide (5∣1+z^b) || small_walk z (1+z^b) path

private theorem small_rows_checked : small_rows.all (fun x =>
    small_test odd_candidates x.1 1 x.2.1 && small_test twice_candidates x.1 2 x.2.2)=true := by
  simp only [small_rows,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem small_rows_cover {z : ℕ} (lo : 13≤z) (hi : z≤499)
    (res : z%3=1) (prime : z.Prime) : z∈small_rows.map Prod.fst := by
  let divisors : List ℕ := [2,5,7,11,13,17,19]
  have scan : (List.range 500).all (fun n =>
      decide (n<13 ∨ n%3≠1 ∨ n∈small_rows.map Prod.fst) ||
        divisors.any (fun d => decide (1<d ∧ d<n ∧ d∣n)))=true := by decide +kernel
  have item := List.all_eq_true.mp scan z (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at item
  rcases item with (small|wrong|yes) | ⟨d,_,one,lt,dv⟩
  · omega
  · exact (wrong res).elim
  · exact yes
  · rcases prime.eq_one_or_self_of_dvd d dv with a | a <;> omega

private theorem small_remaining {z e b : ℕ} {P : Finset ℕ} (D : SmallSeedData z e P)
    (allowed path : List ℕ) (test : small_test allowed z b path=true) (div : 1+z^b ∣ 1+z^e) :
    z∈allowed := by
  simp only [small_test,Bool.or_eq_true,decide_eq_true_eq] at test
  rcases test with (pass|five) | trail
  · exact pass
  · exact (D.coreFive (five.trans div)).elim
  · exact (small_walk_false D path (fun q pr q2 qz d => D.fromCore q pr q2 qz (d.trans div)) trail).elim

/-- Square factors or repeated demand at 7 eliminate the last exceptional
short paths in the odd and exactly-once-even exponent layers. -/
private theorem small_debts {z e : ℕ} {P : Finset ℕ} (D : SmallSeedData z e P) :
    (z∈odd_candidates → 1+z∣1+z^e → z∈([13,31,61,103,127,223,433,487] : List ℕ)) ∧
    (z∈twice_candidates → 1+z^2∣1+z^e → z=181) := by
  constructor
  · intro mem dv
    simp only [odd_candidates,List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | decide | exfalso
    · exact D.coreSquare 7 (by decide) (by decide) (by decide) ((by decide : 7*7∣1+97).trans dv)
    · have p := D.fromCore 13 (by decide) (by decide) (by decide) ((by decide : 13∣1+181).trans dv)
      exact D.apart 7 (by decide) (by decide) (by decide) ((by decide : 7∣1+181).trans dv) 13 p (by decide)
    · have p := D.fromCore 97 (by decide) (by decide) (by decide) ((by decide : 97∣1+193).trans dv)
      exact D.rowSquare 97 p 7 (by decide) (by decide) (by decide) (by decide)
    · exact D.coreSquare 13 (by decide) (by decide) (by decide) ((by decide : 13*13∣1+337).trans dv)
  · intro mem dv
    simp only [twice_candidates,List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · have r := D.fromCore 181 (by norm_num : Nat.Prime 181) (by decide) (by decide) ((by decide : 181∣1+19^2).trans dv)
      have s := D.descend 181 r 13 (by decide) (by decide) (by decide) (by decide)
      exact ((by decide : 181≠13) (D.unique 7 (by decide) (by decide) (by decide) 181 r 13 s (by decide) (by decide))).elim
    · have r := D.fromCore 3121 (by norm_num) (by decide) (by decide) ((by decide : 3121∣1+79^2).trans dv)
      have s := D.descend 3121 r 223 (by norm_num : Nat.Prime 223) (by decide) (by decide) (by decide)
      exact ((by decide : 3121≠223) (D.unique 7 (by decide) (by decide) (by decide) 3121 r 223 s (by decide) (by decide))).elim
    · rfl

/-- The odd layer of the repeated exponent allows only eight bases.
The exactly-once-even layer allows only 181. -/
theorem small_seed_layers {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (zp : z.Prime)
    (lo : 13≤z) (hi : z≤499) (r3 : z%3=1)
    (unique : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=z)
    (phase : padicValNat 2 n % 4=2) (notFive : ¬5∣1+z^n.factorization z) :
    let e := n.factorization z
    (Odd e → z∈([13,31,61,103,127,223,433,487] : List ℕ)) ∧ (e%4=2 → z=181) := by
  intro e
  obtain ⟨P,D⟩ := small_seed_data hn zp lo unique phase notFive
  obtain ⟨x,row,eq⟩ := List.mem_map.mp (small_rows_cover lo hi r3 zp)
  have checks := List.all_eq_true.mp small_rows_checked x row
  simp only [Bool.and_eq_true] at checks
  change x.1=z at eq
  obtain ⟨od,ev⟩ := checks
  rw [eq] at od ev
  have debt := small_debts D
  constructor
  · intro ho
    have dv := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul
      (z:=z) (e0:=1) (e:=e) (Nat.odd_iff.mp ho)
    exact debt.1 (small_remaining D odd_candidates x.2.1 od dv) (by simpa only [pow_one] using dv)
  · intro h
    have dv := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul (z:=z) (e0:=2) (e:=e) h
    exact debt.2 (small_remaining D twice_candidates x.2.2 ev dv) dv

/-- The binary component contains 13 and 7. Its two valuations control the dyadic exponent. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n z : ℕ,
  let a := padicValNat 2 n
  let e := n.factorization z
  let P := (n.primeFactors.erase 2).filter (fun q => q∉({z} : Finset ℕ))
  let edge := fun x y : ℕ => x∈P ∧ y∈P ∧ y∣x+1
  let R := P.filter (fun p => ∃ q∈P, q∣2^a+1 ∧ Relation.ReflTransGen edge q p)
  let B := P\R
  let X := (2^a+1)*(∏ q∈R,(q+1))
  let Y := (1+z^e)*(∏ q∈B,(q+1))
  let α := X.factorization 2
  let β := Y.factorization 2
  let t := X.factorization z
  Erdos1052.IsUnitaryPerfect n → z.Prime → 13≤z → z≤499 → z%3=1 →
  (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=z) → a%20≠10 → a%28≠14 →
  5∣n → ¬3∣1+z^e → ¬5∣1+z^e → a%4=2 →
  (α+β=a+1 ∧ t+Y.factorization z=e ∧
    X=2^α*z^t*(∏ q∈R,q) ∧ Y=2^β*z^(e-t)*(∏ q∈B,q)) →
  (Squarefree (2^a+1) ∧ (13∣2^a+1 ↔ 3∣a) ∧
    ∀ p : ℕ, p.Prime → p∣2^a+1 → p=5 ∨ p=13 ∨ 499<p) →
  ((Odd e → z∈([13,31,61,103,127,223,433,487] : List ℕ)) ∧
    (e%4=2 → z=181)) →
  (0<t ∧ 3*t<β ∧ β≤9*t ∧ B.card+1≤β ∧
    (∀ q∈insert (z^e) B, q≤(fun b : ℕ => (2^β+1)*b^2)^[β] (z^t)) ∧
    4*2^β<5*z^t ∧ z^t<2^β ∧ e≤t*(3*2^β-2)) →
  (13∈R ∧ 7∈R ∧ 64*2^β<65*z^t ∧ (∀ q∈B,64<q) ∧ (t=1 → z=127 ∧ β=7 ∧ 4∣e ∧ e≤382)) → α+t≤K

/-- The other component contains 13 and 7 and supplies the upper endpoint for the ratio. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n z : ℕ,
  let a := padicValNat 2 n
  let e := n.factorization z
  let P := (n.primeFactors.erase 2).filter (fun q => q∉({z} : Finset ℕ))
  let edge := fun x y : ℕ => x∈P ∧ y∈P ∧ y∣x+1
  let R := P.filter (fun p => ∃ q∈P, q∣2^a+1 ∧ Relation.ReflTransGen edge q p)
  let B := P\R
  let X := (2^a+1)*(∏ q∈R,(q+1))
  let Y := (1+z^e)*(∏ q∈B,(q+1))
  let α := X.factorization 2
  let β := Y.factorization 2
  let t := X.factorization z
  Erdos1052.IsUnitaryPerfect n → z.Prime → 13≤z → z≤499 → z%3=1 →
  (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=z) → a%20≠10 → a%28≠14 →
  5∣n → ¬3∣1+z^e → ¬5∣1+z^e → a%4=2 →
  (α+β=a+1 ∧ t+Y.factorization z=e ∧
    X=2^α*z^t*(∏ q∈R,q) ∧ Y=2^β*z^(e-t)*(∏ q∈B,q)) →
  (Squarefree (2^a+1) ∧ (13∣2^a+1 ↔ 3∣a) ∧
    ∀ p : ℕ, p.Prime → p∣2^a+1 → p=5 ∨ p=13 ∨ 499<p) →
  ((Odd e → z∈([13,31,61,103,127,223,433,487] : List ℕ)) ∧
    (e%4=2 → z=181)) →
  (0<t ∧ 3*t<β ∧ β≤9*t ∧ B.card+1≤β ∧
    (∀ q∈insert (z^e) B, q≤(fun b : ℕ => (2^β+1)*b^2)^[β] (z^t)) ∧
    4*2^β<5*z^t ∧ z^t<2^β ∧ e≤t*(3*2^β-2)) →
  (13∈B ∧ 7∈B ∧ ¬3∣a ∧ 16*z^t<13*2^β ∧ (t=1 → z=103 ∧ β=7 ∧ 4∣e ∧ e≤382)) → α+t≤K

/-- The simple prime set omits 13. A binary exponent divisible by three forces the repeated prime to be 13. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ n z : ℕ,
  let a := padicValNat 2 n
  let e := n.factorization z
  let P := (n.primeFactors.erase 2).filter (fun q => q∉({z} : Finset ℕ))
  let edge := fun x y : ℕ => x∈P ∧ y∈P ∧ y∣x+1
  let R := P.filter (fun p => ∃ q∈P, q∣2^a+1 ∧ Relation.ReflTransGen edge q p)
  let B := P\R
  let X := (2^a+1)*(∏ q∈R,(q+1))
  let Y := (1+z^e)*(∏ q∈B,(q+1))
  let α := X.factorization 2
  let β := Y.factorization 2
  let t := X.factorization z
  Erdos1052.IsUnitaryPerfect n → z.Prime → 13≤z → z≤499 → z%3=1 →
  (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=z) → a%20≠10 → a%28≠14 →
  5∣n → ¬3∣1+z^e → ¬5∣1+z^e → a%4=2 →
  (α+β=a+1 ∧ t+Y.factorization z=e ∧
    X=2^α*z^t*(∏ q∈R,q) ∧ Y=2^β*z^(e-t)*(∏ q∈B,q)) →
  (Squarefree (2^a+1) ∧ (13∣2^a+1 ↔ 3∣a) ∧
    ∀ p : ℕ, p.Prime → p∣2^a+1 → p=5 ∨ p=13 ∨ 499<p) →
  ((Odd e → z∈([13,31,61,103,127,223,433,487] : List ℕ)) ∧
    (e%4=2 → z=181)) →
  (0<t ∧ 3*t<β ∧ β≤9*t ∧ B.card+1≤β ∧
    (∀ q∈insert (z^e) B, q≤(fun b : ℕ => (2^β+1)*b^2)^[β] (z^t)) ∧
    4*2^β<5*z^t ∧ z^t<2^β ∧ e≤t*(3*2^β-2)) →
  (13∉P ∧ (z=13 ∨ ¬13∣n) ∧ (3∣a → z=13)) → α+t≤K

/-- A bound on the two valuations of the binary component suffices in
each case, since its contribution at the repeated prime controls the
entire dyadic contribution of the other component. -/
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3.H1 := by
  classical
  intro one two three
  obtain ⟨K₁,redBound⟩ := one
  obtain ⟨K₂,blueBound⟩ := two
  obtain ⟨K₃,absentBound⟩ := three
  refine ⟨9*(max K₁ (max K₂ K₃)),?_⟩
  intro n hn z zp lo hi mod3 hs a20 a28 five no3 no5 a4
  let a := padicValNat 2 n
  let e := n.factorization z
  let P := (n.primeFactors.erase 2).filter (fun q => q∉({z} : Finset ℕ))
  let edge := fun x y : ℕ => x∈P ∧ y∈P ∧ y∣x+1
  let R := P.filter (fun p => ∃ q∈P, q∣2^a+1 ∧ Relation.ReflTransGen edge q p)
  let B := P\R
  let X := (2^a+1)*(∏ q∈R,(q+1))
  let Y := (1+z^e)*(∏ q∈B,(q+1))
  let α := X.factorization 2
  let β := Y.factorization 2
  let t := X.factorization z
  obtain ⟨zd,simple⟩ := simple_of_unique_repeated hn.2.ne' hs
  have z2 := ((hs z).mpr rfl).2.1
  have zpf := Nat.mem_primeFactors.mpr ⟨zp,zd,hn.2.ne'⟩
  obtain ⟨hp,bal⟩ := kernel_balance_one hn zpf z2 simple
  rw [Nat.factorization_def n Nat.prime_two] at bal
  change ∀ q∈P,q.Prime ∧ q≠2 at hp
  change (2^a+1)*(1+z^e)*(∏ q∈P,(q+1))=2^(a+1)*z^e*(∏ q∈P,q) at bal
  have zout : z∉P := by simp [P]
  have rs : R⊆P := filter_subset ..
  have bs : B⊆P := sdiff_subset
  have unit := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prime_dvd_prime_pow (e:=e) zp
  obtain ⟨shift,seed,_,_,_,_,_,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hp unit bal
  have nZ {r : ℕ} (ne : r≠z) : r∉({z} : Finset ℕ) := fun h => ne (mem_singleton.mp h)
  obtain ⟨splitTwo,splitZ,red,blue,start,redClose,_,blueClose⟩ :=
    two_root_balance zp z2 zout hp bal
  change α+β=a+1 at splitTwo
  change t+Y.factorization z=e at splitZ
  change X=2^α*z^t*(∏ r∈R,r) at red
  change Y=2^β*z^(e-t)*(∏ q∈B,q) at blue
  have te : t≤e := by omega
  have seedProfile := small_seed_profile hp zp lo hi mod3 bal a4 a20
  have layers := small_seed_layers hn zp lo hi mod3 hs a4 no5
  have fiveSeed : 5∣2^a+1 := by
    obtain ⟨k,form⟩ : ∃k,a=4*k+2 := ⟨a/4,by change a%4=2 at a4; omega⟩
    have cyc := (show (2:ℕ)^4 ≡ 1 [MOD 5] by decide).pow k
    have eqm := (cyc.mul_right ((2:ℕ)^2)).add_right 1
    rw [←pow_mul,←pow_add,←form,one_pow] at eqm
    exact (eqm.dvd_iff (dvd_refl 5)).mpr (by decide)
  have fiveP := seed 5 (by decide) (by decide) (nZ (by omega)) fiveSeed
  have fiveR : 5∈R := start 5 fiveP fiveSeed
  have threeP := shift 3 (by decide) (by decide) (nZ (by omega)) 5 fiveP (by decide)
  have threeR : 3∈R := redClose 5 fiveR 3 threeP (by decide)
  obtain ⟨redWindow,blueWindow⟩ := root_windows zp.pos
    (fun p pr => (hp p (rs pr)).1.pos) (fun p pb => (hp p (bs pb)).1.pos)
    splitTwo te red blue
  obtain ⟨lower,upper,redBoth,blueBoth⟩ := small_windows threeR fiveR redWindow blueWindow
  have ⟨tp,smallBeta,bigBeta⟩ := binary_exponent_range lo hi lower upper
  obtain ⟨bcard,coords⟩ := core_coordinates zp z2 (zp.factorization_pos_of_dvd hn.2.ne' zd)
    te (fun mem => zout (bs mem)) (fun p pb => hp p (bs pb)) rfl blue
  have exponentBound := exponent_from_supply lo tp lower (coords _ (mem_insert_self ..))
  change e≤t*(3*2^β-2) at exponentBound
  have common := And.intro tp (And.intro smallBeta (And.intro bigBeta
    (And.intro bcard (And.intro coords (And.intro lower (And.intro upper exponentBound))))))
  have product := And.intro splitTwo (And.intro splitZ (And.intro red blue))
  have minE : 2≤e := (zp.pow_dvd_iff_le_factorization hn.2.ne').mp (((hs z).mpr rfl).2.2)
  have oddB (q : ℕ) (qb : q∈B) : Odd q := (hp q (bs qb)).1.odd_of_ne_two (hp q (bs qb)).2
  have atOne (v : ℕ) (pair : z=v) (oneCopy : t=1) (sevenBeta : β=7) :
      (¬5∣1+v^e) ∧ (1+v^e)*(∏ q∈B,(q+1))=2^7*v^(e-1)*(∏ q∈B,q) := by
    constructor
    · simpa only [pair] using (show ¬5∣1+z^e from no5)
    · simpa only [pair,oneCopy,sevenBeta] using
        (show (1+z^e)*(∏ q∈B,(q+1))=2^β*z^(e-t)*(∏ q∈B,q) from blue)
  let M := max K₁ (max K₂ K₃)
  have A : K₁≤M := le_max_left .. 
  have C : K₃≤M := (le_max_right K₂ K₃).trans (le_max_right ..)
  have D : K₂≤M := (le_max_left K₂ K₃).trans (le_max_right ..)
  have redTotal : α+t≤M := by
    by_cases isSimple : 13∈P
    · have sevenP := shift 7 (by decide) (by decide) (nZ (by omega)) 13 isSimple (by decide)
      by_cases red13 : 13∈R
      · have seven := redClose 13 red13 7 sevenP (by decide)
        obtain ⟨window,floor⟩ := redBoth seven red13
        have single (oneCopy : t=1) : z=127 ∧ β=7 ∧ 4∣e ∧ e≤382 := by
          rw [oneCopy,pow_one] at window upper
          obtain ⟨pair,sevenBeta⟩ := (one_copy_windows zp lo hi mod3 (by omega)).1 window upper
          obtain ⟨mod5,eq⟩ := atOne 127 pair oneCopy sevenBeta
          refine ⟨pair,sevenBeta,smallSingle127 minE oddB mod5 eq,?_⟩
          simpa only [oneCopy,sevenBeta,show 1*(3*2^7-2)=(382:ℕ) by decide] using exponentBound
        exact (redBound n z hn zp lo hi mod3 hs a20 a28 five no3 no5 a4
          product seedProfile layers common ⟨red13,seven,window,floor,single⟩).trans A
      · have blue13 : 13∈B := mem_sdiff.mpr ⟨isSimple,red13⟩
        have seven := blueClose 13 blue13 7 sevenP (by decide)
        have offSeed : ¬3∣a := fun yes => red13 (start 13 isSimple (seedProfile.2.1.mpr yes))
        have window := blueBoth seven blue13
        have single (oneCopy : t=1) : z=103 ∧ β=7 ∧ 4∣e ∧ e≤382 := by
          rw [oneCopy,pow_one] at lower window
          obtain ⟨pair,sevenBeta⟩ := (one_copy_windows zp lo hi mod3 (by omega)).2 lower window
          obtain ⟨mod5,eq⟩ := atOne 103 pair oneCopy sevenBeta
          refine ⟨pair,sevenBeta,smallSingle103 minE oddB seven blue13 mod5 eq,?_⟩
          simpa only [oneCopy,sevenBeta,show 1*(3*2^7-2)=(382:ℕ) by decide] using exponentBound
        exact (blueBound n z hn zp lo hi mod3 hs a20 a28 five no3 no5 a4
          product seedProfile layers common ⟨blue13,seven,offSeed,window,single⟩).trans D
    · have away : z=13 ∨ ¬13∣n := by
        by_cases same : z=13
        · exact Or.inl same
        · refine Or.inr (fun d => isSimple (mem_filter.mpr ⟨mem_erase.mpr ⟨by decide,?_⟩,nZ (Ne.symm same)⟩))
          exact Nat.mem_primeFactors.mpr ⟨by decide,d,hn.2.ne'⟩
      have atSeed : 3∣a → z=13 := by
        intro yes
        by_contra ne
        exact isSimple (seed 13 (by decide) (by decide) (nZ (Ne.symm ne)) (seedProfile.2.1.mpr yes))
      exact (absentBound n z hn zp lo hi mod3 hs a20 a28 five no3 no5 a4
        product seedProfile layers common ⟨isSimple,away,atSeed⟩).trans C
  change a≤9*M
  omega

/-- A uniform bound for the parent bounds the two binary-component
valuations, including when 13 is the repeated prime. -/
theorem converse (parent : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3.H1) : H1 ∧ H2 ∧ H3 := by
  obtain ⟨K,bound⟩ := parent
  refine ⟨?_,?_,?_⟩ <;> refine ⟨K,?_⟩ <;>
    intro n z a e P edge R B X Y α β t hn zp lo hi mod3 hs a20 a28 five no3 no5 a4 prod _ _ data _ <;>
    have parentBound : a≤K := bound n hn z zp lo hi mod3 hs a20 a28 five no3 no5 a4
  all_goals
    obtain ⟨add,_,_,_⟩ := prod
    obtain ⟨_,lower,_,_⟩ := data
    omega



end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H1_R1
