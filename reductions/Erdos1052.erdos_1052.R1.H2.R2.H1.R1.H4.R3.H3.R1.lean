import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1_H4_R3

open scoped Classical

/-!
Reduce the odd binary exponent to three independent bounds. A prime-power
divisor of the exponent whose base is 2 modulo 3 forces a distinct prime
of the same residue in the seed. Its exponent in the unitary perfect number
is even or its successor consumes a factor of 3. The exact 3-adic budget
bounds the multiplicities. Reconstruct the exponent using the complementary
part and a bound on the sizes of these prime divisors.

The unitary-divisor product is from @adammcarter's original reduction. The
odd geometric quotient and residue-prime lemma follow the upstream
E1052Multiplicity calculation in the exponent-eleven branch. The parent
hypotheses are due to @DPS0340. Reduction by @witeg4.
-/

/- The odd geometric quotient and residue-prime argument follow E1052Multiplicity from the exponent-eleven reduction. -/
namespace OddSeedLayer

private lemma odd_power_mod_three (x k : ℕ) (hx : x%3=2) : x^(2*k+1)%3=2 := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [show 2*(k+1)+1=(2*k+1)+2 by omega, pow_add, Nat.mul_mod, ih]
    have h2 : x^2%3=1 := by rw [Nat.pow_mod,hx]
    rw [h2]

/-- For odd r and x ≡ −1 modulo three, the odd geometric quotient
(x^r + 1)/(x+1) is congruent to r modulo three. -/
theorem odd_quotient (x r : ℕ) (hx : x%3=2) (hr : r%2=1) :
    ∃ c, x^r+1=(x+1)*c ∧ c%3=r%3 := by
  obtain ⟨k,rfl⟩ : ∃ k, r=2*k+1 := ⟨r/2,by omega⟩
  induction k with
  | zero => exact ⟨1,by simp,by decide⟩
  | succ k ih =>
    obtain ⟨c,hc,hm⟩ := ih (by omega)
    refine ⟨c+x^(2*k+1)*(x-1),?_,?_⟩
    · have hsub : x-1+1=x := by omega
      rw [show 2*(k+1)+1=(2*k+1)+2 by omega,pow_add,mul_add,←hc]
      nlinarith [congrArg (fun v => x^(2*k+1)*x*v) hsub,
        congrArg (fun v => x^(2*k+1)*v) hsub]
    · rw [Nat.add_mod, Nat.mul_mod,odd_power_mod_three x k hx,hm]
      have hx' : (x-1)%3=1 := by omega
      rw [hx']
      omega

/-- The mod-three prime witness from the existing Erdos1052 reductions. -/
private theorem exists_two (n : ℕ) : n%3=2 → ∃ p, p.Prime ∧ p∣n ∧ p%3=2 := by
  induction n using Nat.recOnMul with
  | zero => norm_num
  | one => norm_num
  | prime p hp => intro h; exact ⟨p,hp,dvd_rfl,h⟩
  | mul a b ha hb =>
    intro h
    rw [Nat.mul_mod] at h
    have am := Nat.mod_lt a (by decide : 0<3)
    have bm := Nat.mod_lt b (by decide : 0<3)
    have e : a%3=2 ∨ b%3=2 := by
      by_contra! hn
      have a01 : a%3=0 ∨ a%3=1 := by omega
      have b01 : b%3=0 ∨ b%3=1 := by omega
      rcases a01 with aa | aa <;> rcases b01 with bb | bb <;> simp [aa,bb] at h
    rcases e with ea | eb
    · obtain ⟨p,hp,dv,ep⟩ := ha ea
      exact ⟨p,hp,dv.trans (dvd_mul_right _ _),ep⟩
    · obtain ⟨p,hp,dv,ep⟩ := hb eb
      exact ⟨p,hp,dv.trans (dvd_mul_left _ _),ep⟩


private theorem frobenius {p : ℕ} [Fact p.Prime] (x : ZMod p) (k : ℕ) :
    x^(p^k)=x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,pow_mul,ih,ZMod.pow_card]

private theorem negative_root {q m : ℕ} (om : Odd m) :
    q∣2^m+1 ↔ (-2:ZMod q)^m=1 := by
  rw [←ZMod.natCast_eq_zero_iff]
  push_cast
  rw [om.neg_pow]
  constructor <;> intro h <;> linear_combination -h

/-- Each occurrence of a prime ℓ ≡ 5 modulo 6 in an odd exponent has a
prime divisor of the seed whose residue is 2 modulo 3 and whose order for
the base -2 is precisely the corresponding power of ℓ. -/
theorem layer (l k : ℕ) (prime : l.Prime) (residue : l%3=2) (ol : Odd l) :
    ∃ q, q.Prime ∧ q%3=2 ∧ q∣2^(l^(k+1))+1 ∧
      orderOf (-2 : ZMod q)=l^(k+1) := by
  let x:=2^(l^k)
  have om : Odd (l^k) := ol.pow
  have hx : x%3=2 := by
    obtain ⟨b,hb⟩:=om
    rw [show x=2^(2*b+1) by dsimp [x]; rw [hb]]
    exact odd_power_mod_three 2 _ (by decide)
  obtain ⟨c,fac,cm⟩:=odd_quotient x l hx (Nat.odd_iff.mp ol)
  obtain ⟨q,qp,qc,qr⟩:=exists_two c (cm.trans residue)
  have rootEq : 2^(l^(k+1))+1=(x+1)*c := by simpa only [pow_succ l k,pow_mul,x] using fac
  have dv : q∣2^(l^(k+1))+1 := rootEq ▸ qc.trans (dvd_mul_left c (x+1))
  let : Fact q.Prime := ⟨qp⟩
  have rq := (negative_root (q:=q) (m:=l^(k+1)) ol.pow).mp dv
  have different : q≠l := by
    rintro rfl
    rw [frobenius] at rq
    have z : ((3:ℕ):ZMod q)=0 := by push_cast; linear_combination -rq
    have q3 := (Nat.prime_dvd_prime_iff_eq qp Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff ..).mp z)
    omega
  have q2 : q≠2 := by
    rintro rfl
    have evenP : 2∣2^(l^(k+1)) := dvd_pow_self _ (pow_ne_zero _ prime.ne_zero)
    exact (by decide : ¬2∣1) ((Nat.dvd_add_iff_right evenP).mpr dv)
  have noOld : ¬q∣x+1 := by
    intro old
    have notx : ¬q∣x := fun hit => qp.not_dvd_one ((Nat.dvd_add_iff_right hit).mpr old)
    have nql : ¬q∣l := fun d => different ((Nat.prime_dvd_prime_iff_eq qp prime).mp d)
    have eq : (x^l+1).factorization q=(x+1).factorization q+l.factorization q := by
      simpa only [Nat.factorization_def _ qp,one_pow] using
        (padicValNat.pow_add_pow (x:=x) (y:=1) (qp.odd_of_ne_two q2) old notx ol)
    have c0 : c≠0 := by intro z; rw [z,mul_zero] at fac; omega
    have splitF : ((x+1)*c).factorization q=(x+1).factorization q+c.factorization q := by
      rw [Nat.factorization_mul (Nat.succ_ne_zero x) c0,Finsupp.add_apply]
    have addEq : (x+1).factorization q+c.factorization q =
        (x+1).factorization q+l.factorization q := splitF.symm.trans ((congrArg (fun v : ℕ => v.factorization q) fac.symm).trans eq)
    have cf := Nat.add_left_cancel addEq
    exact (ne_of_gt (qp.factorization_pos_of_dvd c0 qc))
      (cf.trans (Nat.factorization_eq_zero_of_not_dvd nql))
  have full := orderOf_dvd_of_pow_eq_one rq
  obtain ⟨j,hj,oj⟩ := (Nat.dvd_prime_pow prime).mp full
  refine ⟨q,qp,qr,dv,?_⟩
  by_contra bad
  have lt : j≤k := by
    by_contra! h
    have eqj : j=k+1 := by omega
    exact bad (oj.trans (congrArg (fun u : ℕ => l^u) eqj))
  have small : orderOf (-2:ZMod q)∣l^k := oj ▸ pow_dvd_pow l lt
  exact noOld ((negative_root om).mpr (orderOf_dvd_iff_pow_eq_one.mp small))

end OddSeedLayer

/-! The exact contribution of each odd component to the exponent of three. -/
namespace OddThreeBudget
open Finset

theorem hits (p e : ℕ) (he : 0<e) :
    3∣1+p^e ↔ p%3=2 ∧ Odd e := by
  have hz : 3∣1+p^e ↔ 1+(p:ZMod 3)^e=0 := by
    simpa using (ZMod.natCast_eq_zero_iff (1+p^e) 3).symm
  have hm : p%3=2 ↔ (p:ZMod 3)=-1 := by
    rw [←ZMod.val_natCast,←(ZMod.val_injective 3).eq_iff]
    rfl
  rw [hz,hm]
  have residues : ∀ x : ZMod 3, x=0 ∨ x=1 ∨ x= -1 := by decide
  rcases residues (p:ZMod 3) with h|h|h
  · simp [h,he.ne']
  · norm_num [h]
    simp [show (2 : ZMod 3) ≠ 0 by decide, show (1 : ZMod 3) ≠ -1 by decide]
  · rw [h]
    by_cases o : Odd e
    · simp [o,o.neg_one_pow]
    · have ev : Even e := Nat.not_odd_iff_even.mp o
      norm_num [ev.neg_one_pow,o]
      decide

theorem local_value (p e : ℕ) (he : 0<e) :
    (1+p^e).factorization 3 =
      if p%3=2 ∧ Odd e then padicValNat 3 (p+1)+padicValNat 3 e else 0 := by
  split
  next yes =>
    have h1 : 3∣p+1 := by omega
    have h0 : ¬3∣p := by omega
    have v := padicValNat.pow_add_pow (p:=3) (x:=p) (y:=1) (by decide : Odd 3) h1 h0 yes.2
    simpa only [Nat.factorization_def _ Nat.prime_three,one_pow,Nat.add_comm 1] using v
  next no => exact Nat.factorization_eq_zero_of_not_dvd (fun dv => no ((hits p e he).mp dv))

theorem exact_budget {n : ℕ} (hp : ((∏ p ∈ n.primeFactors, (1+p^n.factorization p))=2*n ∧ 0<n)) (odd : Odd (padicValNat 2 n)) :
    n.factorization 3 = 1+padicValNat 3 (padicValNat 2 n) +
      ∑ p ∈ ((n.primeFactors.erase 2).filter (fun q => q%3=2 ∧ Odd (n.factorization q))), (padicValNat 3 (p+1) + padicValNat 3 (n.factorization p)) := by
  classical
  have h2 : 2∣n := by
    by_contra no
    have z := padicValNat.eq_zero_of_not_dvd no
    rw [z] at odd
    simpa using odd
  have hm := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,hp.2.ne'⟩
  have v := congrArg (fun k : ℕ => k.factorization 3) (hp.1)
  rw [Nat.factorization_prod_apply (fun p _ => (by positivity : 1+p^n.factorization p ≠ 0)),
      Nat.factorization_mul (by decide : 2≠0) hp.2.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3∣2),zero_add] at v
  rw [←v,←Finset.add_sum_erase _ _ hm]
  have pos {p : ℕ} (m : p∈n.primeFactors) : 0<n.factorization p :=
    (Nat.prime_of_mem_primeFactors m).factorization_pos_of_dvd hp.2.ne' (Nat.dvd_of_mem_primeFactors m)
  rw [local_value 2 _ (pos hm),Nat.factorization_def _ Nat.prime_two, if_pos ⟨by decide,odd⟩]
  have three : padicValNat 3 (2+1) = 1 := padicValNat_self
  rw [three]
  apply congrArg
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p h
  exact local_value _ _ (pos (Finset.mem_of_mem_erase h))

theorem card_budget {n : ℕ} (hp : ((∏ p ∈ n.primeFactors, (1+p^n.factorization p))=2*n ∧ 0<n)) (odd : Odd (padicValNat 2 n)) :
    1+padicValNat 3 (padicValNat 2 n)+(((n.primeFactors.erase 2).filter (fun q => q%3=2 ∧ Odd (n.factorization q)))).card ≤ n.factorization 3 := by
  rw [exact_budget hp odd]
  apply Nat.add_le_add_left
  calc
    _ = ∑ _p ∈ ((n.primeFactors.erase 2).filter (fun q => q%3=2 ∧ Odd (n.factorization q))), 1 := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro p hu
      have h := (Finset.mem_filter.mp hu).2.1
      have div : 3∣p+1 := by omega
      have one := one_le_padicValNat_of_dvd (by omega : p+1≠0) div
      omega

theorem one_three {n : ℕ} (hp : ((∏ p ∈ n.primeFactors, (1+p^n.factorization p))=2*n ∧ 0<n)) (odd : Odd (padicValNat 2 n))
    (one : n.factorization 3=1) :
    ¬3∣padicValNat 2 n ∧
      ∀ p ∈ n.primeFactors.erase 2, p%3=2 → Even (n.factorization p) := by
  have lim := card_budget hp odd
  have empty : ((n.primeFactors.erase 2).filter (fun q => q%3=2 ∧ Odd (n.factorization q)))=∅ := Finset.card_eq_zero.mp (by omega)
  constructor
  · intro div
    have := one_le_padicValNat_of_dvd (Odd.pos odd).ne' div
    omega
  · intro p h res
    apply Nat.not_odd_iff_even.mp
    intro e
    have m : p∈((n.primeFactors.erase 2).filter (fun q => q%3=2 ∧ Odd (n.factorization q))) := Finset.mem_filter.mpr ⟨h,res,e⟩
    rw [empty] at m
    exact Finset.notMem_empty p m


theorem seed_divides {n : ℕ} (hp : ((∏ p ∈ n.primeFactors, (1+p^n.factorization p))=2*n ∧ 0<n)) (odd : Odd (padicValNat 2 n)) :
    2^padicValNat 2 n+1∣n := by
  have h2 : 2∣n := by
    by_contra h
    exact (Odd.pos odd).ne' (padicValNat.eq_zero_of_not_dvd h)
  have m := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,hp.2.ne'⟩
  have prod := Finset.dvd_prod_of_mem (fun p : ℕ => 1+p^n.factorization p) m
  rw [hp.1,Nat.factorization_def _ Nat.prime_two,Nat.add_comm 1] at prod
  have even : 2∣2^padicValNat 2 n := dvd_pow_self _ (Odd.pos odd).ne'
  have cop : Nat.Coprime (2^padicValNat 2 n+1) 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
  exact cop.dvd_of_dvd_mul_left prod

end OddThreeBudget

/-! The supply of even components and factors of three bounds the number of forced prime-power layers. -/
namespace OddThreeBudget
open Finset

theorem seed_demand {a n : ℕ} (odd : Odd a) (hn : n≠0) (seed : 2^a+1∣n) :
    ((a.divisors.filter (fun d => ∃ l k : ℕ, l.Prime ∧ Odd l ∧ l%3=2 ∧ d=l^(k+1)))).card ≤
      ((n.primeFactors.erase 2).filter (fun q => q%3=2)).card := by
  classical
  let P:=(n.primeFactors.erase 2).filter (fun q => q%3=2)
  have sub : (a.divisors.filter (fun d => ∃ l k : ℕ, l.Prime ∧ Odd l ∧ l%3=2 ∧ d=l^(k+1))) ⊆ P.image (fun q : ℕ => orderOf (-2 : ZMod q)) := by
    intro d hd
    obtain ⟨div,l,k,pl,ol,rl,eq⟩:=Finset.mem_filter.mp hd
    obtain ⟨v,av⟩:=(Nat.mem_divisors.mp div).1
    have ov : Odd v := (Nat.odd_mul.mp (av ▸ odd)).2
    obtain ⟨q,pq,mq,qd,ord⟩:=OddSeedLayer.layer l k pl rl ol
    rw [←eq] at qd ord
    have step : 2^d+1∣2^a+1 := by
      simpa only [av,pow_mul,one_pow] using ov.nat_add_dvd_pow_add_pow (2^d) 1
    have qn := qd.trans (step.trans seed)
    have q2 : q≠2 := by
      rintro rfl
      have dp : d≠0 := eq ▸ pow_ne_zero _ pl.ne_zero
      have de : 2∣2^d := dvd_pow_self _ dp
      exact (by decide : ¬2∣1) ((Nat.dvd_add_iff_right de).mpr qd)
    have mem : q∈P := Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨q2,Nat.mem_primeFactors.mpr ⟨pq,qn,hn⟩⟩,mq⟩
    exact Finset.mem_image.mpr ⟨q,mem,ord⟩
  exact (Finset.card_le_card sub).trans Finset.card_image_le

theorem aggregate {n : ℕ} (hp : ((∏ p ∈ n.primeFactors, (1+p^n.factorization p))=2*n ∧ 0<n)) (odd : Odd (padicValNat 2 n))
    :
    1 + padicValNat 3 (padicValNat 2 n) + (((padicValNat 2 n).divisors.filter (fun d => ∃ l k : ℕ, l.Prime ∧ Odd l ∧ l%3=2 ∧ d=l^(k+1)))).card ≤
      n.factorization 3+(((n.primeFactors.erase 2).filter (fun q => q%3=2 ∧ Even (n.factorization q)))).card := by
  classical
  let P := (n.primeFactors.erase 2).filter (fun q => q%3=2)
  have parts := Finset.card_filter_add_card_filter_not (s:=P) (fun q => Odd (n.factorization q))
  have odds : P.filter (fun q => Odd (n.factorization q))=((n.primeFactors.erase 2).filter (fun q => q%3=2 ∧ Odd (n.factorization q))) := by
    ext q; simp [P,and_assoc]
  have evens : P.filter (fun q => ¬Odd (n.factorization q))=((n.primeFactors.erase 2).filter (fun q => q%3=2 ∧ Even (n.factorization q))) := by
    ext q; simp [P,and_assoc]
  rw [odds,evens] at parts
  have bound := card_budget hp odd
  have demand := seed_demand odd hp.2.ne' (seed_divides hp odd)
  change _ ≤ P.card at demand
  omega

end OddThreeBudget

/-! Count the distinct prime-power indices by the multiplicities of their bases. -/
namespace OddIndexCount
open Finset
open scoped Classical

theorem count {a : ℕ} (odd : Odd a) :
    ((a.divisors.filter (fun d => ∃ l k : ℕ, l.Prime ∧ Odd l ∧ l%3=2 ∧ d=l^(k+1)))).card =
      ∑ p ∈ a.primeFactors.filter (fun p => p%3=2), a.factorization p := by
  classical
  let P:=a.primeFactors.filter (fun p => p%3=2)
  let pairs : Finset (Sigma (fun _ : ℕ => ℕ)) := P.sigma (fun p => range (a.factorization p))
  let f (s : Sigma (fun _ : ℕ => ℕ)) := s.1^(s.2+1)
  have inj : Set.InjOn f (pairs : Set _) := by
    rintro ⟨p,j⟩ hx ⟨q,k⟩ hy same
    have pp := Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_sigma.mp hx).1).1
    have qq := Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_sigma.mp hy).1).1
    change p^(j+1)=q^(k+1) at same
    have dv : p∣q^(k+1) := same ▸ dvd_pow_self p (Nat.succ_ne_zero j)
    have eq : p=q := (Nat.prime_dvd_prime_iff_eq pp qq).mp (pp.dvd_of_dvd_pow dv)
    subst q
    have jk := Nat.succ.inj (Nat.pow_right_injective pp.two_le same)
    subst k
    rfl
  have full : pairs.image f=(a.divisors.filter (fun d => ∃ l k : ℕ, l.Prime ∧ Odd l ∧ l%3=2 ∧ d=l^(k+1))) := by
    ext d
    constructor
    · intro h
      obtain ⟨⟨p,j⟩,mem,rfl⟩:=mem_image.mp h
      obtain ⟨pm,jm⟩:=mem_sigma.mp mem
      obtain ⟨inside,res⟩:=mem_filter.mp pm
      have pr:=Nat.prime_of_mem_primeFactors inside
      have p2 : p≠2 := fun eq => (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr (eq ▸ Nat.dvd_of_mem_primeFactors inside))
      have hi : j<a.factorization p:=mem_range.mp jm
      have div:= (pr.pow_dvd_iff_le_factorization odd.pos.ne').mpr (show j+1≤a.factorization p by omega)
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨div,odd.pos.ne'⟩,p,j,pr,pr.odd_of_ne_two p2,res,rfl⟩
    · intro h
      obtain ⟨dm,p,j,pr,_,res,eq⟩:=mem_filter.mp h
      have div : p^(j+1)∣a := eq ▸ (Nat.mem_divisors.mp dm).1
      have hi := (pr.pow_dvd_iff_le_factorization odd.pos.ne').mp div
      have inside := Nat.mem_primeFactors.mpr ⟨pr,(dvd_pow_self p (Nat.succ_ne_zero j)).trans div,odd.pos.ne'⟩
      exact mem_image.mpr ⟨⟨p,j⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨inside,res⟩,mem_range.mpr (show j<a.factorization p by omega)⟩,eq.symm⟩
  rw [←full,card_image_of_injOn inj]
  simp [pairs,P,Finset.card_sigma]
end OddIndexCount

/-! Reconstruct an odd exponent from its part supported on primes 1 modulo 3
and explicit size and multiplicity bounds on the complementary primes. -/
namespace OddFactorBound
open Finset

theorem reconstruct {a B K : ℕ} (odd : Odd a) (lower : 3≤B)
    (maxprime : ∀ p ∈ a.primeFactors, p%3=2 → p≤B)
    (multiplicity : padicValNat 3 a +
      (∑ p ∈ a.primeFactors.filter (fun p => p%3=2), a.factorization p) ≤ K) :
    a ≤ (∏ p ∈ a.primeFactors.filter (fun q => q%3=1), p^a.factorization p) * B^K := by
  classical
  let P:=a.primeFactors
  let T:=P.filter (fun p => p%3=2)
  let S:=P.filter (fun p => ¬p%3=1)
  have alternatives {p : ℕ} (h : p∈S) : p=3 ∨ p%3=2 := by
    obtain ⟨inside,res⟩:=mem_filter.mp h
    have pr:=Nat.prime_of_mem_primeFactors inside
    by_cases z : p%3=0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp (Nat.dvd_iff_mod_eq_zero.mpr z)).symm
    · exact Or.inr (by omega)
  have cover : S⊆insert 3 T := by
    intro p h
    rcases alternatives h with e|r
    · simp [e]
    · exact mem_insert_of_mem (mem_filter.mpr ⟨(mem_filter.mp h).1,r⟩)
  have bounded {p : ℕ} (h : p∈S) : p≤B := by
    rcases alternatives h with e|r
    · simpa [e] using lower
    · exact maxprime p (mem_filter.mp h).1 r
  have sub := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p => a.factorization p)
      cover (fun _ _ _ => Nat.zero_le _)
  have outside : 3∉T := by simp [T]
  rw [Finset.sum_insert outside,Nat.factorization_def _ Nat.prime_three] at sub
  have total : (∑ p ∈ S,a.factorization p) ≤ K := sub.trans multiplicity
  have factor : a=(∏ p ∈ a.primeFactors.filter (fun q => q%3=1), p^a.factorization p)*(∏ p ∈ S,p^a.factorization p) := by
    calc
      a = ∏ p ∈ P,p^a.factorization p := (Nat.prod_factorization_pow_eq_self odd.pos.ne').symm
      _ = _ := (Finset.prod_filter_mul_prod_filter_not P (fun p => p%3=1) (fun p => p^a.factorization p)).symm
  calc
    a = _ := factor
    _ ≤ (∏ p ∈ a.primeFactors.filter (fun q => q%3=1), p^a.factorization p)*(∏ p ∈ S,B^a.factorization p) := by
      apply Nat.mul_le_mul_left
      exact Finset.prod_le_prod' fun p h => Nat.pow_le_pow_left (bounded h) _
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ (∏ p ∈ a.primeFactors.filter (fun q => q%3=1), p^a.factorization p)*B^K := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) total)
end OddFactorBound

/-! Apply the three-adic and prime-order results to the original unitary-perfect predicate. -/
namespace OddThreeBudget
theorem from_perfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) : ((∏ p ∈ n.primeFactors, (1+p^n.factorization p))=2*n ∧ 0<n) :=
  ⟨OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h,h.2⟩

theorem odd_perfect_capacity {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (odd : Odd (padicValNat 2 n)) :
    1 + padicValNat 3 (padicValNat 2 n) + (((padicValNat 2 n).divisors.filter (fun d => ∃ l k : ℕ, l.Prime ∧ Odd l ∧ l%3=2 ∧ d=l^(k+1)))).card ≤
      n.factorization 3 + (((n.primeFactors.erase 2).filter (fun q => q%3=2 ∧ Even (n.factorization q)))).card := aggregate (from_perfect h) odd

end OddThreeBudget

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1_H4_R3_H3_R1

/-- Bound the part of the binary exponent supported on primes congruent to one modulo three. -/
def H1 : Prop :=
  ∃ U : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    Odd (padicValNat 2 n) → 3 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1 ∨ q % 8 = 3) →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    (∃ r ∈ n.primeFactors, r ≠ 2 ∧ 2 ≤ n.factorization r) →
    1 ≤ padicValNat 2 n → 3 ∈ n.primeFactors →
    S.card + R.card ≤ padicValNat 2 n + 1 →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    (∀ q ∈ R, q ^ n.factorization q ∣
      (1 + 2 ^ padicValNat 2 n) * (∏ r ∈ R.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p))) →
    ((n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).filter
        (fun q => q % 4 = 3 ∧ Odd (n.factorization q))).card +
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).card +
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card ≤
      padicValNat 2 n + 1 →
    (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), ordCompl[2] (1 + p)) ∣
      (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), q ^ n.factorization q) *
      (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p) →
    (∏ p ∈ (padicValNat 2 n).primeFactors.filter (fun q => q%3=1), p^(padicValNat 2 n).factorization p) ≤ U

/-- Bound the size of every prime congruent to two modulo three in the binary exponent. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    Odd (padicValNat 2 n) → 3 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1 ∨ q % 8 = 3) →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    (∃ r ∈ n.primeFactors, r ≠ 2 ∧ 2 ≤ n.factorization r) →
    1 ≤ padicValNat 2 n → 3 ∈ n.primeFactors →
    S.card + R.card ≤ padicValNat 2 n + 1 →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    (∀ q ∈ R, q ^ n.factorization q ∣
      (1 + 2 ^ padicValNat 2 n) * (∏ r ∈ R.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p))) →
    ((n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).filter
        (fun q => q % 4 = 3 ∧ Odd (n.factorization q))).card +
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).card +
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card ≤
      padicValNat 2 n + 1 →
    (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), ordCompl[2] (1 + p)) ∣
      (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), q ^ n.factorization q) *
      (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p) →
    ∀ p ∈ (padicValNat 2 n).primeFactors, p%3=2 → p≤B

/-- Bound the multiplicity of three plus the number of odd primes congruent to two modulo three that occur to even exponent in n. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    Odd (padicValNat 2 n) → 3 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1 ∨ q % 8 = 3) →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    (∃ r ∈ n.primeFactors, r ≠ 2 ∧ 2 ≤ n.factorization r) →
    1 ≤ padicValNat 2 n → 3 ∈ n.primeFactors →
    S.card + R.card ≤ padicValNat 2 n + 1 →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    (∀ q ∈ R, q ^ n.factorization q ∣
      (1 + 2 ^ padicValNat 2 n) * (∏ r ∈ R.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p))) →
    ((n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).filter
        (fun q => q % 4 = 3 ∧ Odd (n.factorization q))).card +
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).card +
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card ≤
      padicValNat 2 n + 1 →
    (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), ordCompl[2] (1 + p)) ∣
      (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), q ^ n.factorization q) *
      (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p) →
    n.factorization 3 + (((n.primeFactors.erase 2).filter (fun q => q%3=2 ∧ Even (n.factorization q)))).card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1_H4_R3.H3 := by
  rintro ⟨U,hU⟩ ⟨B,hB⟩ ⟨K,hK⟩
  refine ⟨U*(max 3 B)^K,?_⟩
  intro n hp ns odd hn3 roots
  dsimp only
  intro rep pos mem count seed components surplus demands
  have capacity := OddThreeBudget.odd_perfect_capacity hp odd
  have size := hK n hp ns odd hn3 roots rep pos mem count seed components surplus demands
  have counted : (((padicValNat 2 n).divisors.filter (fun d => ∃ l k : ℕ, l.Prime ∧ Odd l ∧ l%3=2 ∧ d=l^(k+1)))).card =
      ∑ p ∈ (padicValNat 2 n).primeFactors.filter (fun p => p%3=2), (padicValNat 2 n).factorization p := by
    exact OddIndexCount.count odd
  rw [counted] at capacity
  have reconstruction := OddFactorBound.reconstruct (K:=K) odd (le_max_left 3 B)
    (fun p h res => (hB n hp ns odd hn3 roots rep pos mem count seed components surplus demands p h res).trans (le_max_right 3 B)) (by omega)
  exact reconstruction.trans (Nat.mul_le_mul_right _ (hU n hp ns odd hn3 roots rep pos mem count seed components surplus demands))
end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1_H4_R3_H3_R1
