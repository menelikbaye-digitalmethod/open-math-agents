import OMAReductions.R_Erdos1052_erdos_1052_R2
import Mathlib

/-!
For a fixed odd core, suppose the simple prime factors apart from one prime
can all be cancelled against the corresponding unitary numerator. Large
binary exponents then have odd part one or an odd prime. In the latter
case a Fermat number must divide the fixed remaining denominator.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R23

open Finset

theorem smaller_binary_factor_dvd {D Q A m r : ℕ} (Dpos : 0 < D)
    (primeQ : Q.Prime) (large : 2*D+2 < A) (oddR : Odd r) (rLarge : 1 < r)
    (shape : A=m*r) (divides : 2^A+1 ∣ D*Q) :
    2^m+1 ∣ D := by
  have smallDiv : 2^m+1 ∣ 2^A+1 := by
    have h := oddR.nat_add_dvd_pow_add_pow (x:=2^m) (y:=1)
    simpa [pow_mul,shape] using h
  obtain ⟨V,vEq⟩ := smallDiv
  have r3 : 3 ≤ r := by obtain ⟨j,hj⟩ := oddR; omega
  have mA : 3*m ≤ A := by
    rw [shape]
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left m r3
  have vLarge : D < V := by
    by_contra! hv
    have lower : V < 2^D := hv.trans_lt Nat.lt_two_pow_self
    have power : (2 : ℕ)^(m+1+D) ≤ 2^A :=
      pow_le_pow_right₀ (by decide) (by omega)
    have pm : 1 ≤ (2 : ℕ)^m := Nat.succ_le_of_lt (by positivity)
    have one : (2 : ℕ)^m+1 ≤ 2^(m+1) := by rw [pow_succ]; omega
    have low : ((2 : ℕ)^m+1)*V ≤ 2^(m+1)*V := Nat.mul_le_mul_right V one
    have up : 2^(m+1)*V < (2 : ℕ)^(m+1)*2^D :=
      Nat.mul_lt_mul_of_pos_left lower (by positivity)
    rw [←pow_add] at up
    omega
  have vDiv : V ∣ D*Q := by
    apply dvd_trans ?_ divides
    rw [vEq]
    exact dvd_mul_left _ _
  have qDiv : Q ∣ V := by
    by_contra h
    have qr := (primeQ.coprime_iff_not_dvd.mpr h).symm
    have vd := qr.dvd_of_dvd_mul_right vDiv
    exact (not_le_of_gt vLarge) (Nat.le_of_dvd Dpos vd)
  obtain ⟨j,hj⟩ := qDiv
  obtain ⟨k,hk⟩ := divides
  refine ⟨j*k,Nat.eq_of_mul_eq_mul_right primeQ.pos ?_⟩
  calc
    D*Q = (2^A+1)*k := hk
    _ = ((2^m+1)*(j*k))*Q := by rw [vEq,hj]; ring

private theorem binary_or_odd_prime_factor {n : ℕ} (npos : 0 < n) :
    (∃ e : ℕ, n=2^e) ∨ ∃ r m : ℕ, r.Prime ∧ r≠2 ∧ n=m*r := by
  obtain ⟨e,u,uOdd,eq⟩ := Nat.exists_eq_two_pow_mul_odd npos.ne'
  by_cases h : u=1
  · exact Or.inl ⟨e,by simpa [h] using eq⟩
  have rPrime : u.minFac.Prime := Nat.minFac_prime h
  have rOdd : u.minFac≠2 := by
    intro ht
    have d : 2∣u := by rw [←ht]; exact Nat.minFac_dvd _
    obtain ⟨x,hx⟩ := d
    obtain ⟨y,hy⟩ := uOdd
    omega
  obtain ⟨j,hj⟩ := u.minFac_dvd
  refine Or.inr ⟨u.minFac,2^e*j,rPrime,rOdd,?_⟩
  calc
    n = 2^e*u := eq
    _ = 2^e*(u.minFac*j) := congrArg (fun x => 2^e*x) hj
    _ = (2^e*j)*u.minFac := by ring

/-- With all remaining factors absorbed by one prime and a fixed
denominator, a sufficiently large exponent has a very restricted shape. -/
theorem exponent_shape_with_one_prime {D Q A : ℕ} (Dpos : 0 < D)
    (Qprime : Q.Prime) (large : 2*D+2 < A) (square : D*D < A)
    (divides : 2^A+1 ∣ D*Q) :
    (∃ e : ℕ, A=2^e) ∨
      ∃ e p : ℕ, p.Prime ∧ p≠2 ∧ A=2^e*p ∧ 2^(2^e)+1 ∣ D := by
  have bound {r m : ℕ} (rP : r.Prime) (rOdd : r≠2) (eq : A=m*r) :
      (2^m+1 ∣ D) ∧ m ≤ D := by
    have dv := smaller_binary_factor_dvd Dpos Qprime large (rP.odd_of_ne_two rOdd) rP.one_lt eq divides
    have le := Nat.le_of_dvd Dpos dv
    have pp : m < (2 : ℕ)^m := Nat.lt_two_pow_self
    exact ⟨dv,by omega⟩
  rcases binary_or_odd_prime_factor (show 0 < A by omega) with pure | ⟨r,m,rP,rOdd,eq⟩
  · exact Or.inl pure
  have hm := bound rP rOdd eq
  have mp : 0 < m := by
    by_contra! h
    have z : m=0 := by omega
    simp [z] at eq
    omega
  rcases binary_or_odd_prime_factor mp with ⟨e,he⟩ | ⟨p,k,pP,pOdd,hp⟩
  · refine Or.inr ⟨e,r,rP,rOdd,?_,?_⟩
    · simpa [he] using eq
    · simpa [he] using hm.1
  have ke : A=(k*r)*p := by rw [eq,hp]; ring
  have kPos : 0 < k := by
    by_contra! h
    have z : k=0 := by omega
    simp [z] at hp
    omega
  have kr := (bound pP pOdd ke).2
  have rSmall : r≤D := calc
    r≤k*r := by simpa using Nat.mul_le_mul_right r (show 1≤k by omega)
    _≤D := kr
  have le := Nat.mul_le_mul hm.2 rSmall
  omega

private theorem odd_binary_numerator {a : ℕ} (aPos : 0 < a) : Odd ((2 : ℕ)^a+1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero aPos.ne'
  exact ⟨2^k,by rw [pow_succ']⟩

private theorem fermat_coprime_to_small {D e : ℕ} (dPos : 0 < D)
    (large : D < (2 : ℕ)^e) : ((2 : ℕ)^(2^e)+1).Coprime D := by
  apply Nat.coprime_of_dvd
  intro s sPrime sX sD
  let : Fact s.Prime := ⟨sPrime⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have sLe : s≤D := Nat.le_of_dvd dPos sD
  have sNe : s≠2 := by
    intro eq
    have div : 2 ∣ (2 : ℕ)^(2^e)+1 := eq ▸ sX
    have odd := odd_binary_numerator (show 0 < (2 : ℕ)^e by positivity)
    obtain ⟨a,ha⟩ := odd
    obtain ⟨b,hb⟩ := div
    omega
  have twoNonzero : (2 : ZMod s)≠0 := by
    intro zero
    have dv : s∣2 := (ZMod.natCast_eq_zero_iff 2 s).mp (by simpa using zero)
    exact sNe ((Nat.dvd_prime Nat.prime_two).mp dv |>.resolve_left sPrime.ne_one)
  have castZero : (((2 : ℕ)^(2^e)+1 : ℕ) : ZMod s)=0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr sX
  push_cast at castZero
  have hNeg : (2 : ZMod s)^(2^e)=-1 := by linear_combination castZero
  have notOne : (2 : ZMod s)^(2^e)≠1 := by
    rw [hNeg]
    intro bad
    apply twoNonzero
    linear_combination -bad
  have lim : (2 : ZMod s)^(2^(e+1))=1 := by
    rw [pow_succ 2 e,pow_mul,hNeg]
    norm_num
  have exactOrder := orderOf_eq_prime_pow (p:=2) (n:=e) notOne lim
  have orderDiv := ZMod.orderOf_dvd_card_sub_one twoNonzero
  rw [exactOrder] at orderDiv
  have orderLe := Nat.le_of_dvd (by have := sPrime.two_le; omega) orderDiv
  have small : (2 : ℕ)^e ≤ 2^(e+1) :=
    pow_le_pow_right₀ (by decide) (by omega)
  omega

/-- When the exponent is a large power of two, the residual prime must
itself equal the entire corresponding Fermat number. -/
theorem fermat_equals_residual_prime {D Q e : ℕ} (dPos : 0 < D)
    (large : D < (2 : ℕ)^e) (Qprime : Q.Prime)
    (divides : 2^(2^e)+1 ∣ D*Q) : Q=2^(2^e)+1 := by
  have dv := (fermat_coprime_to_small dPos large).dvd_of_dvd_mul_left divides
  exact ((Nat.dvd_prime Qprime).mp dv |>.resolve_left (by
    have pos : 0 < (2 : ℕ)^(2^e) := by positivity
    omega)).symm

private theorem binomial_cofactor_coprime_to_small {D x r V : ℕ}
    (dPos : 0 < D) (large : D < r) (rPrime : r.Prime) (rOdd : Odd r)
    (shape : x^r+1=(x+1)*V) : V.Coprime D := by
  have eqInt : (x : ℤ)^r+1=((x : ℤ)+1)*V := by exact_mod_cast shape
  have geom : (∑ i∈range r, (-(x : ℤ))^i) = V := by
    apply mul_left_cancel₀ (show (x : ℤ)+1≠0 by positivity)
    have geomId := geom_sum_mul_neg (-(x : ℤ)) r
    rw [rOdd.neg_pow] at geomId
    linear_combination geomId + eqInt
  apply Nat.coprime_of_dvd
  intro s sPrime sV sD
  let : Fact s.Prime := ⟨sPrime⟩
  let : Fact r.Prime := ⟨rPrime⟩
  let z : ZMod s := -(x : ZMod s)
  have sLe : s≤D := Nat.le_of_dvd dPos sD
  have zeroV : (V : ZMod s)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr sV
  have f := congrArg (fun n : ℕ => (n : ZMod s)) shape
  push_cast at f
  rw [zeroV,mul_zero] at f
  have powOne : z^r=1 := by
    dsimp [z]
    rw [rOdd.neg_pow]
    linear_combination -f
  have nonzero : z≠0 := by
    intro h
    rw [h,zero_pow rPrime.ne_zero] at powOne
    exact zero_ne_one powOne
  have zOne : z=1 := by
    by_contra h
    have order := orderOf_eq_prime powOne h
    have dv := ZMod.orderOf_dvd_card_sub_one nonzero
    rw [order] at dv
    have up := Nat.le_of_dvd (by have := sPrime.two_le; omega) dv
    omega
  have transfer := congrArg (fun n : ℤ => (n : ZMod s)) geom
  push_cast at transfer
  change (∑ i∈range r,z^i)=(V : ZMod s) at transfer
  have rZero : (r : ZMod s)=0 := by simpa [zOne,zeroV] using transfer
  have rDiv : s∣r := (ZMod.natCast_eq_zero_iff _ _).mp rZero
  have sr := (Nat.dvd_prime rPrime).mp rDiv |>.resolve_left sPrime.ne_one
  omega

/-- The quotient by the forced Fermat factor is exactly the residual prime
when the odd prime factor of the exponent exceeds the denominator. -/
theorem scaled_prime_equals_residual {D Q e r : ℕ} (dPos : 0 < D)
    (large : D < r) (Qprime : Q.Prime) (rPrime : r.Prime) (rNe : r≠2)
    (divides : 2^((2^e)*r)+1 ∣ D*Q) :
    2^((2^e)*r)+1=(2^(2^e)+1)*Q := by
  let x : ℕ := 2^(2^e)
  have rOdd := rPrime.odd_of_ne_two rNe
  have div : x+1 ∣ x^r+1 := by
    simpa using rOdd.nat_add_dvd_pow_add_pow (x:=x) (y:=1)
  obtain ⟨V,vEq⟩ := div
  have dv : V ∣ D*Q := by
    apply dvd_trans ?_ divides
    rw [pow_mul]
    change V∣x^r+1
    rw [vEq]
    exact dvd_mul_left _ _
  have cop := binomial_cofactor_coprime_to_small dPos large rPrime rOdd vEq
  have vQ : V∣Q := cop.dvd_of_dvd_mul_left dv
  have vNe : V≠1 := by
    intro h
    simp [h] at vEq
    have xBig : 1 < x := by
      have pos : 0 < (2 : ℕ)^e := by positivity
      exact one_lt_pow₀ (by decide) pos.ne'
    have xlt : x < x^r := by
      simpa using (pow_lt_pow_right₀ xBig rPrime.one_lt : x^1 < x^r)
    omega
  have vShape := (Nat.dvd_prime Qprime).mp vQ |>.resolve_left vNe
  rw [pow_mul]
  change x^r+1=(x+1)*Q
  simpa [vShape] using vEq

private abbrev coreProduct (c : ℕ) : ℕ :=
  ∏ p ∈ c.primeFactors,(1+p^c.factorization p)

private theorem coreProduct_pos (c : ℕ) : 0 < coreProduct c :=
  Finset.prod_pos fun _ _ => by positivity

theorem core_expansion {c a : ℕ} (oddC : Odd c) (positive : 0 < a) :
    (∏ p ∈ (2^a*c).primeFactors,(1+p^(2^a*c).factorization p)) =
      (2^a+1)*coreProduct c := by
  have nc : c≠0 := by obtain ⟨t,eq⟩ := oddC; omega
  have noTwo : ¬ 2 ∣ c := by
    intro h
    have zero := Nat.dvd_iff_mod_eq_zero.mp h
    have one := Nat.odd_iff.mp oddC
    omega
  have twoOutside : 2 ∉ c.primeFactors :=
    fun h => noTwo (Nat.dvd_of_mem_primeFactors h)
  have twoPow : (2 : ℕ)^a≠0 := by positivity
  have expanded := Nat.factorization_mul twoPow nc
  have cTwo := Nat.factorization_eq_zero_of_not_dvd noTwo
  have exponentOfTwo : (2^a*c).factorization 2=a := by
    rw [expanded,Finsupp.add_apply,Nat.factorization_pow_self Nat.prime_two,cTwo,add_zero]
  have otherExponents (p : ℕ) (hp : p∈c.primeFactors) :
      (2^a*c).factorization p=c.factorization p := by
    have notTwo : p≠2 := fun eq => twoOutside (eq ▸ hp)
    have ev := Nat.Prime.factorization_pow (k := a) Nat.prime_two
    rw [expanded,Finsupp.add_apply,ev,Finsupp.single_eq_of_ne notTwo,zero_add]
  rw [Nat.primeFactors_mul twoPow nc,Nat.primeFactors_prime_pow positive.ne' Nat.prime_two,
    Finset.singleton_union,Finset.prod_insert twoOutside,exponentOfTwo]
  unfold coreProduct
  rw [Nat.add_comm 1]
  congr 1
  apply Finset.prod_congr rfl
  exact fun p hp => by rw [otherExponents p hp]

private abbrev AdmissibleSupport (c a : ℕ) (S : Finset ℕ) : Prop :=
  let b := 2^a*c
  let u := ∏ q ∈ b.primeFactors,(1+q^b.factorization q)
  4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
    (∀ p ∈ S,p.Prime ∧ ¬ p ∣ b) ∧
    u*(∏ p ∈ S,(1+p))=(2*b)*(∏ p ∈ S,p)

private abbrev OnePrimeCancellation (c : ℕ) (S F : Finset ℕ) (Q : ℕ) : Prop :=
  F ⊆ S ∧ F ⊆ Icc 3 c ∧ Q ∈ S \ F ∧
    (∏ p ∈ (S \ F).erase Q,p) ∣ (∏ p ∈ S \ F,(p+1))

private theorem residual_prime_divisibility {c a Q : ℕ} {S F : Finset ℕ}
    (oddC : Odd c) (aPos : 0 < a) (unitary : AdmissibleSupport c a S)
    (cancellation : OnePrimeCancellation c S F Q) :
    2^a+1 ∣ (c*(∏ p ∈ F,p))*Q := by
  obtain ⟨fS,_,hQ,divProd⟩ := cancellation
  obtain ⟨_,_,primes,eq⟩ := unitary
  let T := (S \ F).erase Q
  let P := ∏ p∈T,p
  let Fn := ∏ p∈F,(p+1)
  let Fd := ∏ p∈F,p
  obtain ⟨W,hW⟩ := divProd
  change (∏ p∈S \ F,(p+1))=P*W at hW
  have tPos : 0<P := prod_pos fun p hp =>
    (primes p (((erase_subset _ _).trans sdiff_subset) hp)).1.pos
  have numerator : (∏ p∈S,(p+1))=Fn*(P*W) := by
    rw [←prod_sdiff (f:=fun p => p+1) fS,hW]
    change P*W*Fn=Fn*(P*W)
    ring
  have denominator : (∏ p∈S,p)=Fd*(Q*P) := by
    rw [←prod_sdiff (f:=fun p : ℕ => p) fS,←prod_erase_mul (S \ F) (fun p : ℕ => p) hQ]
    change P*Q*Fd=Fd*(Q*P)
    ring
  change (∏ q ∈ (2^a*c).primeFactors,(1+q^(2^a*c).factorization q))*
    (∏ q∈S,(1+q))=(2*(2^a*c))*(∏ q∈S,q) at eq
  rw [core_expansion oddC aPos] at eq
  simp only [Nat.add_comm 1] at eq
  rw [numerator,denominator] at eq
  have rest : (2 : ℕ)^(a+1)*((c*Fd)*Q)=(2^a+1)*(coreProduct c*Fn*W) := by
    apply Nat.eq_of_mul_eq_mul_right tPos
    rw [pow_succ']
    linear_combination -eq
  have oddX : Odd ((2 : ℕ)^a+1) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero aPos.ne'
    exact ⟨2^k,by rw [pow_succ']⟩
  have cop := (Nat.coprime_two_right.mpr oddX).pow_right (a+1)
  change 2^a+1 ∣ (c*Fd)*Q
  apply cop.dvd_of_dvd_mul_left
  exact ⟨_,rest⟩

private abbrev constantBound (c : ℕ) : ℕ :=
  c*(∏ p∈Icc 3 c,p)

private theorem denominator_bound {c : ℕ} {F : Finset ℕ} (hF : F ⊆ Icc 3 c) :
    c*(∏ p∈F,p)≤constantBound c := by
  apply Nat.mul_le_mul_left c
  exact prod_le_prod_of_subset_of_one_le hF (fun _ _ => Nat.zero_le _)
    (fun p hp _ => by have := (mem_Icc.mp hp).1; omega)

private abbrev noCancellation (c : ℕ) (S : Finset ℕ) : Prop :=
  ∀ F Q, ¬ OnePrimeCancellation c S F Q

/-- Cases without cancellation to a single simple prime. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    {a : ℕ | 5 ≤ a ∧ ∃ S, AdmissibleSupport c a S ∧ noCancellation c S}.Finite

/-- Cases with cancellation to one prime and a power-of-two exponent. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    {a : ℕ | 5 ≤ a ∧ ∃ S F Q, AdmissibleSupport c a S ∧
      OnePrimeCancellation c S F Q ∧ ∃ e : ℕ, a=2^e ∧ Q=2^a+1}.Finite

/-- Cases with cancellation to one prime and a scaled odd prime exponent.
    The associated Fermat number divides the remaining fixed denominator. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    {a : ℕ | 5 ≤ a ∧ ∃ S F Q, AdmissibleSupport c a S ∧
      OnePrimeCancellation c S F Q ∧ ∃ e p : ℕ, p.Prime ∧ p≠2 ∧
        a=2^e*p ∧ (2^(2^e)+1 ∣ c*(∏ q∈F,q)) ∧
        2^a+1=(2^(2^e)+1)*Q}.Finite

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2.H2 := by
  classical
  intro neither powers scaled c oddC powerful
  let B := constantBound c
  let M := 2*B+2+B*B
  refine (((neither c oddC powerful).union (powers c oddC powerful)).union
    (scaled c oddC powerful)).union (Set.finite_Iic M) |>.subset ?_
  intro a h
  change 5≤a ∧ ∃ S,AdmissibleSupport c a S at h
  obtain ⟨large,S,unitary⟩ := h
  by_cases exc : a≤M
  · exact Or.inr exc
  by_cases caseOne : ∃ F Q, OnePrimeCancellation c S F Q
  · obtain ⟨F,Q,cancel⟩ := caseOne
    let D := c*(∏ p∈F,p)
    have dBound : D ≤ B := denominator_bound cancel.2.1
    have squareBound : D*D ≤ B*B := Nat.mul_le_mul dBound dBound
    have qp : Q.Prime := (unitary.2.2.1 Q (mem_sdiff.mp cancel.2.2.1).1).1
    have cPos : 0 < c := by obtain ⟨z,eq⟩ := oddC; omega
    have dPos : 0 < D := Nat.mul_pos cPos (prod_pos fun p hp => by
      have h := (mem_Icc.mp (cancel.2.1 hp)).1
      omega)
    have qd : 2^a+1 ∣ D*Q := residual_prime_divisibility oddC (by omega) unitary cancel
    have t1 : 2*D+2 < a := by dsimp [M] at exc; omega
    have t2 : D*D < a := by dsimp [M] at exc; omega
    rcases exponent_shape_with_one_prime dPos qp t1 t2 qd with ⟨e,eq⟩ |
      ⟨e,p,pPrime,pNe,eq,hD⟩
    · have dSize : D < 2^e := by omega
      rw [eq] at qd
      have qShape := fermat_equals_residual_prime dPos dSize qp qd
      exact Or.inl (Or.inl (Or.inr ⟨large,S,F,Q,unitary,cancel,e,eq,by simpa [eq] using qShape⟩))
    · have pLarge : D < p := by
        by_contra! h
        have size := Nat.le_of_dvd dPos hD
        have exp : (2 : ℕ)^e < 2^(2^e) := Nat.lt_two_pow_self
        have first : (2 : ℕ)^e ≤ D := by omega
        have aBound := Nat.mul_le_mul first h
        omega
      rw [eq] at qd
      have qShape := scaled_prime_equals_residual dPos pLarge qp pPrime pNe qd
      exact Or.inl (Or.inr ⟨large,S,F,Q,unitary,cancel,e,p,pPrime,pNe,eq,hD,by
        simpa [eq] using qShape⟩)
  · exact Or.inl (Or.inl (Or.inl ⟨large,S,unitary,fun F Q hh => caseOne ⟨F,Q,hh⟩⟩))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R23
