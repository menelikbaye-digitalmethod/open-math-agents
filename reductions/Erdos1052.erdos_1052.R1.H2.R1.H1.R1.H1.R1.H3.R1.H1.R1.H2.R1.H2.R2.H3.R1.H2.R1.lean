import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! The odd cyclotomic quotient at a fixed binary level has a prescribed
first binary term. In a squarefree completion this forces matched minima
among the prime factors or a deep congruence shared by every prime factor.
The next term gives a congruence on the sum of their normalized increments.
For prime quotients, following forced primes for at most three exponent blocks
exhibits a first composite with two distinct support primes.
The quotient and multiplicative-order observation appear in desk note 255275.
The additional factor of two uses the supplementary law of quadratic reciprocity.
We use the squarefree-completion setting of PR 47219 and the unitary product
formula of M. V. Subbarao and L. J. Warren. -/
-- uses note #255275

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1

open Finset
open scoped Classical

private theorem quotient_product (A p : ℕ) (odd : Odd p) :
    ((A^p+1)/(A+1))*(A+1) = A^p+1 := by
  apply Nat.div_mul_cancel
  simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow A 1

/-- At every divisor of A+1, the alternating quotient is p modulo that divisor. -/
theorem quotient_residue {A p r : ℕ} (odd : Odd p) (factor : r ∣ A+1) :
    (((A^p+1)/(A+1) : ℕ) : ZMod r) = (p : ZMod r) := by
  let C := (A^p+1)/(A+1)
  have fromProd : (C:ℤ)*((A:ℤ)+1)=(A:ℤ)^p+1 := by exact_mod_cast quotient_product A p odd
  have geom := geom_sum_mul (-(A:ℤ)) p
  rw [odd.neg_pow] at geom
  have hs : (∑ i ∈ range p, (-(A:ℤ))^i) = (C:ℤ) := by
    apply mul_right_cancel₀ (show (A:ℤ)+1≠0 by positivity)
    nlinarith only [geom,fromProd]
  have image := congrArg (fun z : ℤ => (z : ZMod r)) hs
  push_cast at image
  have hz := (ZMod.natCast_eq_zero_iff (A+1) r).mpr factor
  push_cast at hz
  have neg : -(A:ZMod r)=1 := by linear_combination -hz
  simpa only [neg,one_pow,sum_const,card_range,nsmul_one] using image.symm

/-- The order of −A contributes p. The square class of two contributes
one more binary factor than the initial order test. -/
theorem primitive_progression {t p q : ℕ} (pp : p.Prime) (odd : Odd p) (pq : q.Prime)
    (large : 2^(8*2^t)+1 < p) (root : q ∣ (2^(8*2^t*p)+1)/(2^(8*2^t)+1)) :
    2^(t+5)*p ∣ q-1 := by
  let d := 8*2^t
  let A := 2^d
  let C := (A^p+1)/(A+1)
  have hq : q ∣ C := by simpa only [C,A,d,pow_mul] using root
  have total := quotient_product A p odd
  have qr : q ∣ A^p+1 := hq.trans (total ▸ dvd_mul_right _ _)
  have dpos : 0<d := by dsimp [d]; positivity
  have epos : 0<d*p := Nat.mul_pos dpos pp.pos
  have root2 : q ∣ 2^(d*p)+1 := by simpa only [A,pow_mul] using qr
  have q2 : q ≠ 2 := by
    rintro rfl
    exact (by decide : ¬2 ∣ 1) (by simpa using Nat.dvd_sub root2 (dvd_pow_self 2 epos.ne'))
  have : Fact q.Prime := ⟨pq⟩
  have : Fact p.Prime := ⟨pp⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have zn : (2 : ZMod q) ≠ 0 := by
    intro zero
    exact q2 ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using zero)))
  have ne : (-1 : ZMod q) ≠ 1 := fun eq => zn (by linear_combination -eq)
  have minus : (A : ZMod q)^p = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff (A^p+1) q).mpr qr
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have base : -(A : ZMod q) ≠ 1 := by
    intro eq
    have plus0 : ((A+1 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination -eq
    have qA := (ZMod.natCast_eq_zero_iff (A+1) q).mp plus0
    have zC : (C : ZMod q)=0 := (ZMod.natCast_eq_zero_iff C q).mpr hq
    have congr := quotient_residue odd qA
    change (C : ZMod q) = (p : ZMod q) at congr
    have qp := (ZMod.natCast_eq_zero_iff p q).mp (congr.symm.trans zC)
    have eqp := (Nat.prime_dvd_prime_iff_eq pq pp).mp qp
    have le := Nat.le_of_dvd (by dsimp [A]; positivity : 0<A+1) qA
    exact (not_le_of_gt large) (eqp ▸ le)
  have nzA : (-(A : ZMod q)) ≠ 0 := by
    apply neg_ne_zero.mpr
    change ((2^d : ℕ):ZMod q) ≠ 0
    push_cast
    exact pow_ne_zero _ zn
  have po : orderOf (-(A : ZMod q)) = p := orderOf_eq_prime (by rw [odd.neg_pow,minus,neg_neg]) base
  have pd : p ∣ q-1 := po ▸ orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one nzA)
  have form : d=2^(t+3) := by dsimp [d]; rw [pow_add]; ring
  let x := (2:ZMod q)^p
  have xm : x^(2^(t+3)) = -1 := by
    change ((2 : ZMod q)^p)^(2^(t+3)) = -1
    have h : ((2 : ZMod q)^d)^p = -1 := by simpa only [A,Nat.cast_pow,Nat.cast_ofNat] using minus
    rwa [←pow_mul,Nat.mul_comm,form,pow_mul] at h
  have xo : orderOf x = 2^(t+4) := orderOf_eq_prime_pow (fun e => ne (xm.symm.trans e)) (by
    change x^(2^((t+3)+1))=1
    rw [pow_succ,pow_mul,xm]; norm_num)
  have nx : x≠0 := pow_ne_zero _ zn
  have ordinary : 2^(t+4) ∣ q-1 := xo ▸ orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one nx)
  have eight : 8 ∣ q-1 := (pow_dvd_pow 2 (show 3≤t+4 by omega)).trans ordinary
  have q8 : q%8=1 := by have := pq.two_le; omega
  obtain ⟨s,hs⟩ := (ZMod.exists_sq_eq_two_iff q2).mpr (Or.inl q8)
  have sn : s≠0 := fun z => zn (by simpa [z] using hs)
  have half : x^((q-1)/2)=1 := by
    have hpow : (s^p)^(q-1)=1 := ZMod.pow_card_sub_one_eq_one (pow_ne_zero _ sn)
    calc x^((q-1)/2) = ((s^p)^2)^((q-1)/2) := by simp only [x,hs,pow_two,mul_pow]
         _ = (s^p)^(q-1) := by rw [←pow_mul,show 2*((q-1)/2)=q-1 by omega]
         _ = 1 := hpow
  have hd : 2^(t+4) ∣ (q-1)/2 := xo ▸ orderOf_dvd_iff_pow_eq_one.mpr half
  have lifted : 2^(t+5) ∣ q-1 := by
    change 2^((t+4)+1) ∣ q-1
    rw [pow_succ,←show ((q-1)/2)*2=q-1 by omega]
    exact Nat.mul_dvd_mul hd (dvd_refl 2)
  exact ((Nat.prime_two.coprime_iff_not_dvd.mpr odd.not_two_dvd_nat).pow_left _).mul_dvd_of_dvd_of_dvd lifted pd

/-- The quotient has initial base-A digits 1, −1, before any factorization. -/
theorem quotient_digits {A p : ℕ} (hA : 1<A) (odd : Odd p) (hp : 2≤p) :
    let C := (A^p+1)/(A+1)
    1<C ∧ A*A ∣ (C-1)+A := by
  intro C
  have eq : C*(A+1)=A^p+1 := quotient_product A p odd
  have high : A<A^p := by simpa only [pow_one] using Nat.pow_lt_pow_right hA (show 1<p by omega)
  have c1 : 1<C := by
    by_contra! le
    have h := Nat.mul_le_mul_right (A+1) le
    rw [eq,one_mul] at h
    omega
  refine ⟨c1,?_⟩
  have cop : A.Coprime (A+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right A)
  apply (cop.mul_left cop).dvd_of_dvd_mul_left
  have calcEq : (A+1)*((C-1)+A) = A^p + A*A := by
    have hC : C=(C-1)+1 := by omega
    conv at eq => lhs; lhs; rw [hC]
    nlinarith only [eq]
  rw [calcEq]
  apply dvd_add _ (dvd_refl _)
  simpa only [pow_two] using pow_dvd_pow A hp

private theorem linear_product (R : Finset ℕ) (B : ℕ) (f : ℕ → ℕ) :
    ∃ j : ℕ, (∏ r ∈ R, (1+B*f r)) = 1+B*(∑ r ∈ R,f r)+B*B*j := by
  induction R using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert q R out ih =>
    obtain ⟨j,hj⟩ := ih
    refine ⟨j+f q*(∑ r ∈ R,f r)+B*f q*j,?_⟩
    rw [prod_insert out,sum_insert out,hj]
    ring

/-- For a squarefree product C with its prescribed first two base-2^d
digits, give the minimum dyadic order, its parity multiplicity, and the
coefficient sum congruence through twice the minimum order. -/
theorem minimum_checksum {C d e p : ℕ} (prodC : Squarefree C) (high : 1<C)
    (dpos : 0<d) (epos : 0<e) (odd : Odd p)
    (digits : 2^d*2^d ∣ (C-1)+2^d)
    (progression : ∀ q ∈ C.primeFactors, 2^e*p ∣ q-1) :
    ∃ m : ℕ, e ≤ m ∧ m ≤ d ∧ (∀ q ∈ C.primeFactors, 2^m*p ∣ q-1) ∧
      2^m ∣ (∑ q ∈ C.primeFactors, (q-1)/2^m) + 2^(d-m) ∧
      (let L := C.primeFactors.filter (fun q => (q-1).factorization 2=m)
       L.Nonempty ∧ (Even L.card ↔ m<d)) := by
  classical
  let R := C.primeFactors
  let v := fun q : ℕ => (q-1).factorization 2
  have Rne : R.Nonempty := Nat.nonempty_primeFactors.mpr high
  let m := (R.image v).min' (Rne.image v)
  obtain ⟨r0,hr0,eq0⟩ := mem_image.mp ((R.image v).min'_mem (Rne.image v))
  change v r0 = m at eq0
  have least {q : ℕ} (hq : q ∈ R) : m ≤ v q := min'_le _ _ (mem_image_of_mem v hq)
  have dec {q : ℕ} (hq : q ∈ R) : q-1≠0 := Nat.sub_ne_zero_of_lt (Nat.prime_of_mem_primeFactors hq).one_lt
  have low : e ≤ m := by
    have hd := (dvd_mul_right (2^e) p).trans (progression r0 hr0)
    rw [←eq0]
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (dec hr0)).mp hd
  let B := 2^m
  let f := fun q : ℕ => (q-1)/B
  have Bd {q : ℕ} (hq : q ∈ R) : B ∣ q-1 := (Nat.prime_two.pow_dvd_iff_le_factorization (dec hq)).mpr (least hq)
  have allq {q : ℕ} (hq : q ∈ R) : B*p ∣ q-1 :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr odd.not_two_dvd_nat).pow_left _).mul_dvd_of_dvd_of_dvd
      (Bd hq) ((dvd_mul_left p (2^e)).trans (progression q hq))
  have bpos : 0<B := by dsimp [B]; positivity
  have feq {q : ℕ} (hq : q∈R) : B*f q=q-1 := Nat.mul_div_cancel' (Bd hq)
  have close : (∏ q ∈ R,(1+B*f q)) = C := by
    rw [←Nat.prod_primeFactors_of_squarefree prodC]
    apply prod_congr rfl
    intro q hq
    have := (Nat.prime_of_mem_primeFactors hq).two_le
    rw [feq hq]; omega
  obtain ⟨j,hj⟩ := linear_product R B f
  rw [close] at hj
  let s := ∑ q ∈ R, f q
  have terms : C-1 = B*s+B*B*j := by change C=1+B*s+B*B*j at hj; omega
  have bdv : B ∣ C-1 := terms ▸ dvd_add (dvd_mul_right _ _) ((dvd_mul_right _ _).trans (dvd_mul_right (B*B) j))
  have bound : m ≤ d := by
    by_contra! bad
    have tw : 2^(d+1) ∣ C-1 := (pow_dvd_pow 2 bad).trans bdv
    have prior : 2^(d+1) ∣ 2^d*2^d := by rw [←pow_add]; exact pow_dvd_pow 2 (by omega)
    have impossible := (Nat.dvd_add_iff_right tw).mpr (prior.trans digits)
    have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp impossible
    omega
  let u := 2^(d-m)
  have bdu : 2^d=B*u := by dsimp [B,u]; rw [←pow_add, Nat.add_sub_of_le bound]
  have bd2 : B ∣ 2^d := pow_dvd_pow 2 bound
  have div : B*B ∣ ((C-1)+2^d) := (Nat.mul_dvd_mul bd2 bd2).trans digits
  have form : (C-1)+2^d = B*(s+u)+B*B*j := by rw [terms,bdu]; ring
  rw [form] at div
  have checksum : B ∣ s+u := Nat.dvd_of_mul_dvd_mul_left bpos
    ((Nat.dvd_add_iff_left (dvd_mul_right (B*B) j)).mpr div)
  refine ⟨m,low,bound,fun q hq => allq hq,checksum,?_⟩
  let L := R.filter (fun q => v q=m)
  have nz : L.Nonempty := ⟨r0,mem_filter.mpr ⟨hr0,eq0⟩⟩
  refine ⟨nz,?_⟩
  have odd_at_min {q : ℕ} (hq : q∈R) : Odd (f q) ↔ v q=m := by
    have val1 : v q = m + (f q).factorization 2 := by
      have f0 : f q ≠ 0 := fun h => dec hq (by rw [←feq hq,h,mul_zero])
      change (q-1).factorization 2 = _
      rw [←feq hq,Nat.factorization_mul bpos.ne' f0,Finsupp.add_apply]
      simp only [B,Nat.prime_two.factorization_pow,Finsupp.single_eq_same]
    have f0 : f q≠0 := fun h => dec hq (by rw [←feq hq,h,mul_zero])
    have equiv := Nat.prime_two.dvd_iff_one_le_factorization f0
    rw [Nat.odd_iff]
    omega
  have sets : R.filter (fun q => Odd (f q))=L := by
    ext q
    simp only [L,mem_filter]
    exact and_congr_right (fun hq => odd_at_min hq)
  have ls : Even s ↔ Even L.card := (even_sum_iff_even_card_odd f).trans (by rw [sets])
  have twoB : 2 ∣ B := dvd_pow_self 2 (show m≠0 by omega)
  have su : Even (s+u) := even_iff_two_dvd.mpr (twoB.trans checksum)
  have same := Nat.even_add.mp su
  have eu : Even u ↔ m<d := by
    by_cases eq : m=d
    · simp [u,eq]
    · have du : 2 ∣ u := dvd_pow_self 2 (show d-m ≠ 0 by omega)
      exact iff_of_true (even_iff_two_dvd.mpr du) (by omega)
  exact ls.symm.trans (same.trans eu)


/-- A prime product has no repeated prime divisor. -/
private theorem simple_supply {S : Finset ℕ} (pr : ∀ s ∈ S, s.Prime) : Squarefree (∏ s ∈ S,s) := by
  apply squarefree_prod_of_pairwise_isCoprime
  · intro x hx y hy different
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (pr x hx) (pr y hy)).mpr different)
  · exact fun q hq => (pr q hq).prime.squarefree

private theorem large_coprime {z : ℕ} (above : ∀ q, q.Prime → q ∣ z → 3<q) (k b : ℕ) :
    z.Coprime (2^k * 3^b) := by
  have two := Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => by have := above 2 Nat.prime_two h; omega)
  have three := Nat.prime_three.coprime_iff_not_dvd.mpr (fun h => by have := above 3 Nat.prime_three h; omega)
  exact (two.symm.pow_right k).mul_right (three.symm.pow_right b)

/-- An admissible completion makes the moving quotient squarefree, forces
every quotient prime into S, and excludes specific residue classes when
the whole quotient is prime. -/
theorem completion_data {t p k : ℕ} {S : Finset ℕ} (pp : p.Prime) (odd : Odd p)
    (large : 2^(8*2^t)+1 < p) (pr : ∀ q ∈ S,q.Prime ∧ 3<q)
    (hd : ((2^(8*2^t*p)+1)*(3^764+1)*∏ q ∈ S,(q+1)) ∣ 2^k*3^764*∏ q ∈ S,q) :
    let d := 8*2^t
    let A := 2^d
    let C := (A^p+1)/(A+1)
    Squarefree C ∧ (∀ q ∈ C.primeFactors, q ∈ S) ∧
    (C.Prime → ∀ r ∈ (A+1).primeFactors, 3<r → ¬r ∣ p+1) := by
  intro d A C
  have full : C*(A+1)=2^(8*2^t*p)+1 := by simpa only [C,A,d,pow_mul] using quotient_product A p odd
  have simple := simple_supply (fun q hq => (pr q hq).1)
  have divC : C ∣ 2^(8*2^t*p)+1 := full ▸ dvd_mul_right C (A+1)
  have into : C ∣ (2^(8*2^t*p)+1)*(3^764+1)*∏ q ∈ S,(q+1) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left divC _) _
  have reach : C ∣ 2^k*3^764*∏ q ∈ S,q := into.trans hd
  have ordinary : ∀ q, q.Prime → q ∣ C → 3<q := by
    intro q pq qc
    have lock := primitive_progression pp odd pq large (by simpa only [C,A,d,pow_mul] using qc)
    have dv : 8 ∣ q-1 := (pow_dvd_pow 2 (show 3≤t+5 by omega)).trans ((dvd_mul_right _ p).trans lock)
    have := pq.two_le
    omega
  have onlyS := (large_coprime ordinary k 764).dvd_of_dvd_mul_left reach
  have listed {q : ℕ} (pq : q.Prime) (qc : q ∣ C) : q ∈ S := by
    obtain ⟨s,hs,qs⟩ := (pq.prime.dvd_finsetProd_iff id).mp (qc.trans onlyS)
    exact ((Nat.prime_dvd_prime_iff_eq pq (pr s hs).1).mp qs) ▸ hs
  refine ⟨simple.squarefree_of_dvd onlyS,fun q hq => listed (Nat.prime_of_mem_primeFactors hq)
    (Nat.dvd_of_mem_primeFactors hq),?_⟩
  intro prime r hr r3 hit
  have sC := listed prime dvd_rfl
  have rF := Nat.dvd_of_mem_primeFactors hr
  have rp := Nat.prime_of_mem_primeFactors hr
  have congr := quotient_residue (A:=A) odd rF
  change (C : ZMod r)=(p : ZMod r) at congr
  have second : r ∣ C+1 := by
    apply (ZMod.natCast_eq_zero_iff (C+1) r).mp
    have hzero := (ZMod.natCast_eq_zero_iff (p+1) r).mpr hit
    simpa only [Nat.cast_add,Nat.cast_one,congr] using hzero
  have dv1 : r ∣ (2^(8*2^t*p)+1)*(3^764+1) :=
    (rF.trans (full ▸ dvd_mul_left (A+1) C)).mul_right _
  have dv2 := second.trans (dvd_prod_of_mem (fun x : ℕ => x+1) sC)
  have double : r^2 ∣ 2^k*3^764*∏ q ∈ S,q := by simpa only [sq] using (Nat.mul_dvd_mul dv1 dv2).trans hd
  have cp : (r^2).Coprime (2^k*3^764) := (large_coprime (fun z pz zd => (Nat.prime_dvd_prime_iff_eq pz rp).mp zd ▸ r3) k 764).pow_left 2
  exact (Nat.squarefree_iff_prime_squarefree.mp simple r rp) (by simpa only [sq] using cp.dvd_of_dvd_mul_left double)

private theorem decrement_product (a j : ℕ) :
    ((a^(2*j+1)+1)/(a+1))*(a+1)=a^(2*j+1)+1 := by
  apply Nat.div_mul_cancel
  simpa only [one_pow] using (show Odd (2*j+1) from ⟨j,rfl⟩).nat_add_dvd_pow_add_pow a 1

/-- For two successive odd exponents, the larger alternating quotient is
`A*(A*Q-1)+1`, where `Q` is the smaller alternating quotient. -/
theorem decrement_identity {a : ℕ} (ha : 2 ≤ a) (j : ℕ) :
    (a^(2*(j+1)+1)+1)/(a+1) = a*(a*((a^(2*j+1)+1)/(a+1))-1)+1 := by
  let q := (a^(2*j+1)+1)/(a+1)
  have prod : q*(a+1)=a^(2*j+1)+1 := decrement_product a j
  have qp : 0 < q := by
    by_contra! z
    have q0 : q=0 := Nat.le_zero.mp z
    rw [q0,zero_mul] at prod
    exact Nat.succ_ne_zero _ prod.symm
  have aq : 1 ≤ a*q := by nlinarith
  have sub := Nat.sub_add_cancel aq
  apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < a+1)
  rw [decrement_product,show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add]
  change a^(2*j+1)*a^2+1=(a*(a*q-1)+1)*(a+1)
  nlinarith only [congrArg (fun z : ℕ => a^2*z) prod,
    congrArg (fun z : ℕ => a*(a+1)*z) sub]

/-- If an entire block consists of primes, their forced successors supply the
quotient at the next smaller odd exponent. Otherwise the statement records
the first composite and the complete prime path before reaching it. -/
theorem decrement_block {d j N : ℕ} {S : Finset ℕ} (hd : 2 ≤ d)
    (root : ∀ x : ℕ, x.Prime → 3 < x → x ∣ N → x ∈ S)
    (shift : ∀ x ∈ S, x+1 ∣ N) :
    let a := 2^d
    let Q := fun n : ℕ => (a^(2*n+1)+1)/(a+1)
    let w := fun i : ℕ => 2^i*(a*Q j-1)+1
    Q (j+1) ∣ N →
      (∃ i : ℕ, 1 ≤ i ∧ i ≤ d ∧ ¬ (w i).Prime ∧ w i ∣ N ∧
        ∀ l : ℕ, i < l → l ≤ d → (w l).Prime ∧ w l ∈ S) ∨
      (Q j ∣ N ∧ ∀ l : ℕ, 1 ≤ l → l ≤ d → (w l).Prime ∧ w l ∈ S) := by
  intro a Q w start
  have ae : 4 ≤ a := by change 2^2 ≤ 2^d; exact Nat.pow_le_pow_right (by decide) hd
  have qp : 0 < Q j := by
    have eq : Q j*(a+1)=a^(2*j+1)+1 := decrement_product a j
    by_contra! z
    have q0 : Q j=0 := by omega
    rw [q0,zero_mul] at eq
    omega
  have raw : 4 ≤ a*Q j := by nlinarith
  have sub := Nat.sub_add_cancel (show 1 ≤ a*Q j by omega)
  have step (i : ℕ) : w (i+1)+1=2*w i := by dsimp [w]; rw [pow_succ]; ring
  have bottom : w 1+1=2*(a*Q j) := by dsimp [w]; omega
  have top : Q (j+1)=w d := decrement_identity (by omega) j
  have solve (i : ℕ) : 1 ≤ i → i ≤ d → w i ∣ N →
      (∀ l : ℕ, i < l → l ≤ d → (w l).Prime ∧ w l ∈ S) →
      (∃ i : ℕ, 1 ≤ i ∧ i ≤ d ∧ ¬ (w i).Prime ∧ w i ∣ N ∧
        ∀ l : ℕ, i < l → l ≤ d → (w l).Prime ∧ w l ∈ S) ∨
      (Q j ∣ N ∧ ∀ l : ℕ, 1 ≤ l → l ≤ d → (w l).Prime ∧ w l ∈ S) := by
    induction i with
    | zero => omega
    | succ i ih =>
      intro _ active divides prior
      by_cases prime : (w (i+1)).Prime
      · have large : 3 < w (i+1) := by
          have pos : 0 < (2:ℕ)^(i+1) := pow_pos (by decide) _
          dsimp [w]
          nlinarith [Nat.sub_add_cancel (show 1 ≤ a*Q j by omega)]
        have member := root _ prime large divides
        have path (l : ℕ) (h : i < l) (lim : l ≤ d) : (w l).Prime ∧ w l ∈ S := by
          by_cases eq : l=i+1
          · exact eq ▸ ⟨prime,member⟩
          · exact prior l (by omega) lim
        have next := shift _ member
        by_cases base : i=0
        · subst i
          rw [bottom] at next
          exact Or.inr ⟨(dvd_mul_left (Q j) (2*a) |>.trans (by simpa only [mul_assoc] using next)),path⟩
        · rw [step] at next
          exact ih (by omega) (by omega) ((dvd_mul_left (w i) 2).trans next) path
      · exact Or.inl ⟨i+1,by omega,active,prime,divides,prior⟩
  exact solve d (by omega) le_rfl (top ▸ start) (by intro l h hl; omega)

private theorem decrement_large {a j : ℕ} (ha : 2 ≤ a) (hj : 0 < j) :
    1 < (a^(2*j+1)+1)/(a+1) := by
  let Q := (a^(2*j+1)+1)/(a+1)
  have eq : Q*(a+1)=a^(2*j+1)+1 := decrement_product a j
  have lo : a^2 ≤ a^(2*j+1) := Nat.pow_le_pow_right (by omega) (by omega)
  change 1 < Q
  by_contra! le
  have bad := Nat.mul_le_mul_right (a+1) le
  rw [eq,one_mul] at bad
  nlinarith

/-- An odd multiple of three greater than three already has a composite
alternating quotient, with one factor coming from exponent three itself. -/
theorem decrement_multiple_three {a : ℕ} (ha : 2 ≤ a) (s : ℕ) (hs : 0 < s) :
    ¬ ((a^(2*(3*s+1)+1)+1)/(a+1)).Prime := by
  let u := (a^3+1)/(a+1)
  let v := ((a^3)^(2*s+1)+1)/(a^3+1)
  have hu : u*(a+1)=a^3+1 := decrement_product a 1
  have hv : v*(a^3+1)=(a^3)^(2*s+1)+1 := decrement_product (a^3) s
  have eq : (a^(2*(3*s+1)+1)+1)/(a+1)=u*v := by
    apply Nat.eq_of_mul_eq_mul_right (by omega : 0<a+1)
    rw [decrement_product,show u*v*(a+1)=v*(u*(a+1)) by ring,hu,hv,←pow_mul]
    congr 2; omega
  have u1 : 1<u := decrement_large ha (j:=1) (by decide)
  have v1 : 1<v := decrement_large (a:=a^3) (by nlinarith [Nat.pow_le_pow_right (by omega : 0<a) (by decide : 1≤3)]) hs
  rw [eq]
  exact Nat.not_prime_mul (by omega) (by omega)

/-- The first composite occurs within three consecutive quotient blocks.
The higher rows in that block and all higher blocks are forced primes. -/
theorem decrement_three_blocks {d j N : ℕ} {S : Finset ℕ} (hd : 2 ≤ d) (hj : 4 ≤ j)
    (root : ∀ x : ℕ, x.Prime → 3 < x → x ∣ N → x ∈ S)
    (shift : ∀ x ∈ S, x+1 ∣ N) :
    let a := 2^d
    let Q := fun n : ℕ => (a^(2*n+1)+1)/(a+1)
    let w := fun n i : ℕ => 2^i*(a*Q n-1)+1
    let clear := fun n => ∀ i : ℕ, 1 ≤ i → i ≤ d → (w n i).Prime ∧ w n i ∈ S
    Q j ∣ N → ∃ b : ℕ, b < j ∧ j ≤ b+3 ∧
      (∃ i : ℕ, 1 ≤ i ∧ i ≤ d ∧ ¬(w b i).Prime ∧ w b i ∣ N ∧
        ∀ l : ℕ, i < l → l ≤ d → (w b l).Prime ∧ w b l ∈ S) ∧
      ∀ n : ℕ, b < n → n < j → clear n := by
  intro a Q w clear start
  let bad := fun b => ∃ i : ℕ, 1 ≤ i ∧ i ≤ d ∧ ¬(w b i).Prime ∧ w b i ∣ N ∧
    ∀ l : ℕ, i < l → l ≤ d → (w b l).Prime ∧ w b l ∈ S
  let s := (j-1)/3
  have sp : 0<s := by dsimp [s]; omega
  have ae : 2≤a := by change 2^1≤2^d; exact Nat.pow_le_pow_right (by decide) (by omega)
  have comp : ¬(Q (3*s+1)).Prime := decrement_multiple_three ae s sp
  have st (b : ℕ) (src : Q (b+1) ∣ N) : bad b ∨ Q b ∣ N ∧ clear b :=
    decrement_block hd root shift src
  have walk (L : ℕ) : Q (3*s+1+L) ∣ N →
      ∃ b : ℕ, 3*s ≤ b ∧ b < 3*s+1+L ∧ bad b ∧
        ∀ n : ℕ, b < n → n < 3*s+1+L → clear n := by
    induction L with
    | zero =>
      intro src
      rcases st (3*s) src with split|⟨_,full⟩
      · exact ⟨3*s,le_rfl,by omega,split,by intro n h h'; omega⟩
      · have prime := (full d (by omega) le_rfl).1
        have e : Q (3*s+1)=w (3*s) d := decrement_identity ae (3*s)
        exact (comp (e ▸ prime)).elim
    | succ L ih =>
      intro src
      rcases st (3*s+1+L) src with split|⟨prev,full⟩
      · exact ⟨3*s+1+L,by omega,by omega,split,by intro n h h'; omega⟩
      · obtain ⟨b,low,up,split,prior⟩ := ih prev
        refine ⟨b,low,by omega,split,?_⟩
        intro n hn lim
        by_cases eq : n=3*s+1+L
        · exact eq ▸ full
        · exact prior n hn (by omega)
  have index : j=3*s+1+(j-1)%3 := by dsimp [s]; omega
  obtain ⟨b,bl,bu,split,prior⟩ := walk ((j-1)%3) (index ▸ start)
  refine ⟨b,by omega,by omega,split,?_⟩
  intro n hn lim
  exact prior n hn (by omega)

private theorem decrement_ordinary {N k : ℕ} {S : Finset ℕ}
    (pr : ∀ q ∈ S, q.Prime ∧ 3 < q)
    (fit : N ∣ 2^k*3^764*∏ q ∈ S,q) {r : ℕ} (rp : r.Prime) (r3 : 3 < r) :
    (r ∣ N → r ∈ S) ∧ ¬ r^2 ∣ N := by
  have cop : r.Coprime (2^k*3^764) := large_coprime (fun z zp zd =>
    (Nat.prime_dvd_prime_iff_eq zp rp).mp zd ▸ r3) k 764
  constructor
  · intro dv
    have target := cop.dvd_of_dvd_mul_left (dv.trans fit)
    obtain ⟨q,hq,qr⟩ := (rp.prime.dvd_finsetProd_iff id).mp target
    exact (Nat.prime_dvd_prime_iff_eq rp (pr q hq).1).mp qr ▸ hq
  · intro dv
    have target := (cop.pow_left 2).dvd_of_dvd_mul_left (dv.trans fit)
    have sq : Squarefree (∏ q ∈ S,q) := Finset.squarefree_prod_of_pairwise_isCoprime
      (fun q hq s hs ne => Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (pr q hq).1 (pr s hs).1).mpr ne))
      (fun q hq => (pr q hq).1.prime.squarefree)
    exact Nat.squarefree_iff_prime_squarefree.mp sq r rp (by simpa [pow_two] using target)

private theorem decrement_two_factors {N x : ℕ} {S : Finset ℕ}
    (ordinary : ∀ r : ℕ, r.Prime → 3 < r → (r ∣ N → r ∈ S) ∧ ¬r^2 ∣ N)
    (large : 1 < x) (odd : Odd x) (away : ¬3 ∣ x) (split : ¬ x.Prime) (div : x ∣ N) :
    ∃ r ∈ S, ∃ s ∈ S, r < s ∧ r*s ∣ x := by
  have big {q : ℕ} (pq : q.Prime) (dv : q ∣ x) : 3 < q := by
    have lo := pq.two_le
    have n2 : q ≠ 2 := fun eq => odd.not_two_dvd_nat (eq ▸ dv)
    have n3 : q ≠ 3 := fun eq => away (eq ▸ dv)
    omega
  obtain ⟨r,pr,rx⟩ := Nat.exists_prime_and_dvd (by omega : x ≠ 1)
  obtain ⟨u,eu⟩ := rx
  have u1 : u ≠ 1 := fun eq => split (by simpa [eu,eq] using pr)
  obtain ⟨s,ps,su⟩ := Nat.exists_prime_and_dvd u1
  have pair : r*s ∣ x := eu ▸ Nat.mul_dvd_mul_left r su
  have sx : s ∣ x := (dvd_mul_left s r).trans pair
  have rx : r ∣ x := (dvd_mul_right r s).trans pair
  obtain ⟨rmem,rsq⟩ := ordinary r pr (big pr rx)
  obtain ⟨smem,_⟩ := ordinary s ps (big ps sx)
  rcases lt_trichotomy r s with lt|eq|gt
  · exact ⟨r,rmem (rx.trans div),s,smem (sx.trans div),lt,pair⟩
  · exact (rsq (by simpa [eq,pow_two] using pair.trans div)).elim
  · exact ⟨s,smem (sx.trans div),r,rmem (rx.trans div),gt,by rwa [mul_comm]⟩

private theorem decrement_row {a j i : ℕ} (ha : 4 ≤ a) (a3 : (a : ZMod 3)=1) (hi : 0 < i) :
    let q := (a^(2*j+1)+1)/(a+1)
    let x := 2^i*(a*q-1)+1
    1 < x ∧ Odd x ∧ ¬3 ∣ x := by
  intro q x
  have eq : q*(a+1)=a^(2*j+1)+1 := decrement_product a j
  have qp : 0 < q := by
    by_contra! z
    have q0 : q=0 := Nat.le_zero.mp z
    rw [q0,zero_mul] at eq
    exact Nat.succ_ne_zero _ eq.symm
  have aq : 4 ≤ a*q := by nlinarith
  have raw := Nat.sub_add_cancel (show 1 ≤ a*q by omega)
  have zp : 0 < (2:ℕ)^i := pow_pos (by decide) _
  have q3 : (q : ZMod 3)=1 := by
    have z := congrArg (fun m : ℕ => (m : ZMod 3)) eq
    push_cast at z
    apply mul_right_cancel₀ (show (1:ZMod 3)+1 ≠ 0 by decide)
    simpa [a3] using z
  have sub : ((a*q-1 : ℕ) : ZMod 3)=0 := by
    have z := congrArg (fun m : ℕ => (m : ZMod 3)) raw
    push_cast at z
    rw [a3,q3] at z
    linear_combination z
  refine ⟨?_,?_,?_⟩
  · dsimp [x]
    nlinarith
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    refine ⟨2^i*(a*q-1),?_⟩
    dsimp [x]
    rw [pow_succ]
    ring
  · intro dv
    have zero := (ZMod.natCast_eq_zero_iff x 3).mpr dv
    change (((2^i*(a*q-1)+1 : ℕ) : ZMod 3))=0 at zero
    push_cast at zero
    simp [sub] at zero

/-- In a squarefree completion, the first composite has two distinct ordinary
prime factors. The composite is the initial quotient or divides a forced shift. -/
theorem decrement_completion_fork {t p k : ℕ} {S : Finset ℕ} (odd : Odd p) (large : 7 < p)
    (pr : ∀ q ∈ S, q.Prime ∧ 3 < q)
    (fit : ((2^(8*2^t*p)+1)*(3^764+1)*∏ q ∈ S,(q+1)) ∣ 2^k*3^764*∏ q ∈ S,q) :
    let d := 8*2^t
    let a := 2^d
    let Q := fun n : ℕ => (a^(2*n+1)+1)/(a+1)
    let w := fun n i : ℕ => 2^i*(a*Q n-1)+1
    let j := p/2
    ∃ b i : ℕ, b < j ∧ j ≤ b+3 ∧ 1 ≤ i ∧ i ≤ d ∧ ¬(w b i).Prime ∧
      (w b i = (a^p+1)/(a+1) ∨ ∃ q ∈ S, w b i ∣ q+1) ∧
      (∀ l : ℕ, i < l → l ≤ d → (w b l).Prime ∧ w b l ∈ S) ∧
      (∀ n : ℕ, b < n → n < j → ∀ l : ℕ, 1 ≤ l → l ≤ d → (w n l).Prime ∧ w n l ∈ S) ∧
      ∃ r ∈ S, ∃ s ∈ S, r < s ∧ r*s ∣ w b i := by
  intro d a Q w j
  let N := (a^p+1)*(3^764+1)*∏ q ∈ S,(q+1)
  have admissible : N ∣ 2^k*3^764*∏ q ∈ S,q := by simpa only [N,a,d,pow_mul] using fit
  have ordinary (r : ℕ) (rp : r.Prime) (r3 : 3 < r) := decrement_ordinary pr admissible rp r3
  have shift (q : ℕ) (qs : q ∈ S) : q+1 ∣ N :=
    (Finset.dvd_prod_of_mem (fun z : ℕ => z+1) qs).trans (dvd_mul_left _ _)
  have dpos : 0 < 2^t := pow_pos (by decide) _
  have hd : 2 ≤ d := by dsimp [d]; omega
  have ae : 4 ≤ a := by change 2^2 ≤ 2^d; exact Nat.pow_le_pow_right (by decide) hd
  have a3 : (a : ZMod 3)=1 := by
    dsimp only [a,d]
    push_cast
    rw [pow_mul,show (2:ZMod 3)^8=1 by decide,one_pow]
  have pj : p=2*j+1 := by obtain ⟨u,e⟩ := odd; dsimp [j]; omega
  have first : Q j ∣ a^p+1 := ⟨a+1,by rw [pj]; exact (decrement_product a j).symm⟩
  have seed : a^p+1 ∣ N := (dvd_mul_right _ _).trans (dvd_mul_right _ _)
  obtain ⟨b,bl,bu,⟨i,ipos,itop,composite,div,earlier⟩,prior⟩ :=
    decrement_three_blocks (j:=j) hd (by omega) (fun r rp h3 => (ordinary r rp h3).1)
      shift (first.trans seed)
  have source : w b i = (a^p+1)/(a+1) ∨ ∃ q ∈ S, w b i ∣ q+1 := by
    by_cases top : i=d
    · subst i
      have eq : Q (b+1)=w b d := decrement_identity (by omega) b
      rw [←eq]
      by_cases beg : b+1=j
      · exact Or.inl (by rw [beg,pj])
      · have member := (prior (b+1) (by omega) (by omega) 1 (by omega) (by omega)).2
        have qpos : 0 < Q (b+1) := by
          have g : Q (b+1)*(a+1)=a^(2*(b+1)+1)+1 := decrement_product a (b+1)
          by_contra! z
          rw [Nat.le_zero.mp z,zero_mul] at g
          exact Nat.succ_ne_zero _ g.symm
        have aq : 1 ≤ a*Q (b+1) := by nlinarith
        have bottom : w (b+1) 1+1=(2*a)*Q (b+1) := by
          dsimp only [w]; rw [pow_one,mul_assoc]; omega
        exact Or.inr ⟨_,member,bottom ▸ dvd_mul_left _ _⟩
    · have member := (earlier (i+1) (by omega) (by omega)).2
      have e : w b (i+1)+1=2*w b i := by dsimp [w]; rw [pow_succ]; ring
      exact Or.inr ⟨_,member,e ▸ dvd_mul_left _ _⟩
  obtain ⟨x1,xodd,x3⟩ := decrement_row (j:=b) ae a3 (by omega : 0 < i)
  exact ⟨b,i,bl,bu,ipos,itop,composite,source,earlier,prior,decrement_two_factors ordinary x1 xodd x3 composite div⟩
/-- Bound multipliers with an even, nonzero group of least dyadic order below the binary level. -/
def H1 : Prop :=
  ∀ t : ℕ, ∃ P : ℕ, ∀ p : ℕ, p.Prime → p ≠ 2 → 2^(8*2^t)+1 < p →
    ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ 3<q) → ∀ k : ℕ,
    ((2^(8*2^t*p)+1)*(3^764+1)*∏ q ∈ S,(q+1)) ∣ 2^k*3^764*∏ q ∈ S,q →
    let d := 8*2^t
    let A := 2^d
    let C := (A^p+1)/(A+1)
    (∃ m : ℕ, t+5 ≤ m ∧ m<d ∧ (∀ q ∈ C.primeFactors, 2^m*p ∣ q-1) ∧
      2^m ∣ (∑ q ∈ C.primeFactors,(q-1)/2^m) + 2^(d-m) ∧
      (let L := C.primeFactors.filter (fun q => (q-1).factorization 2=m)
       2≤L.card ∧ Even L.card)) → p≤P

/-- Bound composite quotients whose primes share the deep modulus and whose normalized increments sum to minus one. -/
def H2 : Prop :=
  ∀ t : ℕ, ∃ P : ℕ, ∀ p : ℕ, p.Prime → p ≠ 2 → 2^(8*2^t)+1 < p →
    ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ 3<q) → ∀ k : ℕ,
    ((2^(8*2^t*p)+1)*(3^764+1)*∏ q ∈ S,(q+1)) ∣ 2^k*3^764*∏ q ∈ S,q →
    let d := 8*2^t
    let A := 2^d
    let C := (A^p+1)/(A+1)
    (¬C.Prime ∧ (∀ q ∈ C.primeFactors, A*p ∣ q-1) ∧
      A ∣ (∑ q ∈ C.primeFactors, (q-1)/A) + 1 ∧
      Odd (C.primeFactors.filter (fun q => (q-1).factorization 2=d)).card) → p≤P

/-- Bound prime quotients satisfying the fixed-seed residue exclusions and a forced shift with two distinct ordinary factors within three descending blocks. -/
def H3 : Prop :=
  ∀ t : ℕ, ∃ P : ℕ, ∀ p : ℕ, p.Prime → p ≠ 2 → 2^(8*2^t)+1 < p →
    ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ 3<q) → ∀ k : ℕ,
    ((2^(8*2^t*p)+1)*(3^764+1)*∏ q ∈ S,(q+1)) ∣ 2^k*3^764*∏ q ∈ S,q →
    let d := 8*2^t
    let A := 2^d
    let C := (A^p+1)/(A+1)
    let Q := fun n : ℕ => (A^(2*n+1)+1)/(A+1)
    let w := fun n i : ℕ => 2^i*(A*Q n-1)+1
    let j := p/2
    (C.Prime ∧ (∀ r ∈ (A+1).primeFactors, 3 < r → ¬r ∣ p+1) ∧
    ∃ b i : ℕ, b < j ∧ j ≤ b+3 ∧ 1 ≤ i ∧ i ≤ d ∧ ¬(w b i).Prime ∧
      (∃ q ∈ S, w b i ∣ q+1) ∧
      (∀ l : ℕ, i < l → l ≤ d → (w b l).Prime ∧ w b l ∈ S) ∧
      (∀ n : ℕ, b < n → n < j → ∀ l : ℕ, 1 ≤ l → l ≤ d → (w n l).Prime ∧ w n l ∈ S) ∧
      ∃ r ∈ S, ∃ s ∈ S, r < s ∧ r*s ∣ w b i) → p ≤ P

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1.H2 := by
  classical
  intro one two three t
  obtain ⟨P₁,c₁⟩ := one t
  obtain ⟨P₂,c₂⟩ := two t
  obtain ⟨P₃,c₃⟩ := three t
  let d := 8*2^t
  let A := 2^d
  refine ⟨max (max P₁ P₂) (max P₃ (max (A+1) 9)),?_⟩
  intro p pp pne above S ps k hd
  have large : A+1<p := by omega
  have nine : 9<p := by omega
  have odd := pp.odd_of_ne_two pne
  let C := (A^p+1)/(A+1)
  have d2 : 2≤d := by dsimp [d]; have := Nat.two_pow_pos t; omega
  have a1 : 1<A := one_lt_pow₀ (by decide) (by omega : d≠0)
  obtain ⟨sqC,inS,forbid⟩ := completion_data pp odd large ps hd
  change Squarefree C at sqC
  change ∀ q ∈ C.primeFactors, q ∈ S at inS
  change C.Prime → ∀ r ∈ (A+1).primeFactors, 3<r → ¬r ∣ p+1 at forbid
  by_cases prime : C.Prime
  · obtain ⟨b,i,below,near,ipos,itop,composite,source,rows,blocks,pair⟩ :=
      decrement_completion_fork odd (by omega : 7<p) ps hd
    have shift := source.resolve_left (fun first => composite (first ▸ prime))
    have cap := c₃ p pp pne large S ps k hd
      ⟨prime,forbid prime,b,i,below,near,ipos,itop,composite,shift,rows,blocks,pair⟩
    omega
  · obtain ⟨hiC,digits⟩ := quotient_digits a1 odd pp.two_le
    have lock (q : ℕ) (hq : q ∈ C.primeFactors) : 2^(t+5)*p ∣ q-1 :=
      primitive_progression pp odd (Nat.prime_of_mem_primeFactors hq) large
        (by simpa only [C,A,d,pow_mul] using Nat.dvd_of_mem_primeFactors hq)
    obtain ⟨m,lo,up,common,sum,nonempty,eq⟩ :=
      minimum_checksum (d:=d) sqC hiC (by omega) (by omega : 0<t+5) odd digits lock
    by_cases small : m<d
    · have even := eq.mpr small
      have pos := card_pos.mpr nonempty
      have two : 2 ≤ (C.primeFactors.filter (fun q => (q-1).factorization 2=m)).card := by
        obtain ⟨z,hz⟩ := even
        omega
      have cap := c₁ p pp pne large S ps k hd ⟨m,lo,small,common,sum,two,even⟩
      omega
    · have md : m=d := by omega
      subst m
      have oddCount := Nat.not_even_iff_odd.mp (fun e => (Nat.lt_irrefl d) (eq.mp e))
      have total : A ∣ (∑ q ∈ C.primeFactors,(q-1)/A)+1 := by
        simpa only [Nat.sub_self,pow_zero,A] using sum
      have cap := c₂ p pp pne large S ps k hd ⟨prime,common,total,oddCount⟩
      omega

/-- Each restricted bound also follows from the original obstruction. -/
theorem converse (h : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1.H2) : H1 ∧ H2 ∧ H3 := by
  refine ⟨?_,?_,?_⟩ <;> intro t <;> obtain ⟨P,cap⟩ := h t <;> refine ⟨P,?_⟩ <;>
    intro p pp pne _ S ps k hd <;> dsimp only <;> intro profile <;>
    by_contra! large <;> exact cap p pp pne large S ps k hd

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1
