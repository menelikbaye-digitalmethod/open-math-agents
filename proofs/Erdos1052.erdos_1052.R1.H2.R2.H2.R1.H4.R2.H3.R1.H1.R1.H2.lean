import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R1_H4_R2_H3_R1_H1_R1

/-!
Signed factors and prime-factor counts for the odd half-exponent.
-/

-- Uses the product balance from merged reduction Erdos1052.erdos_1052.R1
-- and the residue lemma from its merged R1.H2.R2 reduction; Apache-2.0.

open Finset

private theorem seed_iff (q u : ℕ) (hu : Odd u) :
    q ∣ 4^u+1 ↔ (-4 : ZMod q)^u = 1 := by
  rw [← ZMod.natCast_eq_zero_iff (4^u+1) q]
  push_cast
  rw [hu.neg_pow]
  constructor <;> intro h <;> linear_combination -h

private theorem seed_mono {u v : ℕ} (hu : Odd u) (hv : Odd v) (hd : u ∣ v)
    {q : ℕ} (hq : q ∣ 4^u+1) : q ∣ 4^v+1 := by
  apply (seed_iff q v hv).mpr
  exact orderOf_dvd_iff_pow_eq_one.mp
    ((orderOf_dvd_iff_pow_eq_one.mpr ((seed_iff q u hu).mp hq)).trans hd)

private theorem seed_mod_four {q u : ℕ} (hq : q.Prime) (hu : Odd u)
    (hd : q ∣ 4^u+1) : q%4=1 := by
  apply OMA.R_Erdos1052_erdos_1052_R1_H2_R2.prime_dvd_two_pow_even_add_one_mod_four
    hq (dvd_mul_right 2 u) (by have := hu.pos; omega)
  simpa only [pow_mul, show (2:ℕ)^2=4 by decide] using hd

private theorem val_lte {q x m : ℕ} (hq : q.Prime) (ho : Odd q)
    (hd : q ∣ x+1) (hm : Odd m) :
    (x^m+1).factorization q = (x+1).factorization q + m.factorization q := by
  letI : Fact q.Prime := ⟨hq⟩
  have hx : ¬ q ∣ x := by
    intro h
    exact hq.not_dvd_one ((Nat.dvd_add_right h).mp hd)
  simpa only [Nat.factorization_def _ hq, one_pow] using
    (padicValNat.pow_add_pow (p := q) (x := x) (y := 1) ho hd hx hm)

private theorem layer_order {l q j Q : ℕ} (hl : l.Prime) (ol : Odd l)
    (hq : q.Prime) (hq5 : q ≠ 5) (hd : q ∣ Q)
    (he : (4^(l^j)+1)*Q = 4^(l^(j+1))+1) :
    orderOf (-4 : ZMod q) = l^(j+1) ∧ l < q ∧ ¬ q ∣ 4^(l^j)+1 := by
  letI : Fact q.Prime := ⟨hq⟩
  have hn : q ∣ 4^(l^(j+1))+1 := by
    rw [← he]
    exact dvd_mul_of_dvd_right hd _
  have h4 := seed_mod_four hq ol.pow hn
  have oq : Odd q := Nat.odd_iff.mpr (by omega)
  have hprev : ¬ q ∣ 4^(l^j)+1 := by
    intro hp
    have hQ : Q ≠ 0 := by
      intro h
      simp [h] at he
    have hv := val_lte hq oq hp ol
    rw [← pow_mul, ← pow_succ, ← he,
      Nat.factorization_mul (by positivity) hQ, Finsupp.add_apply] at hv
    have hvQ := hq.factorization_pos_of_dvd hQ hd
    have hvl : 0 < l.factorization q := by omega
    have hq_l := (Nat.prime_dvd_prime_iff_eq hq hl).mp
      (Nat.dvd_of_factorization_pos hvl.ne')
    subst l
    have hf : ∀ k : ℕ, (4 : ZMod q)^(q^k) = 4 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
    have hz := (ZMod.natCast_eq_zero_iff (4^(q^j)+1) q).mpr hp
    push_cast at hz
    rw [hf j] at hz
    have hz5 : (5 : ZMod q) = 0 := by linear_combination hz
    have hd5 : q ∣ 5 := (ZMod.natCast_eq_zero_iff 5 q).mp
      (by exact_mod_cast hz5)
    exact hq5 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_five).mp hd5)
  have hord : orderOf (-4 : ZMod q) = l^(j+1) := by
    apply Nat.eq_prime_pow_of_dvd_least_prime_pow hl
    · intro h
      exact hprev ((seed_iff q (l^j) ol.pow).mpr
        (orderOf_dvd_iff_pow_eq_one.mp h))
    · exact orderOf_dvd_iff_pow_eq_one.mpr
        ((seed_iff q (l^(j+1)) ol.pow).mp hn)
  have hnz : (-4 : ZMod q) ≠ 0 := by
    intro h
    have hh := (seed_iff q (l^(j+1)) ol.pow).mp hn
    rw [h, zero_pow (pow_ne_zero (j+1) hl.pos.ne')] at hh
    exact zero_ne_one hh
  have hle := Nat.le_of_dvd (by have := hq.two_le; omega : 0 < q-1)
    (ZMod.orderOf_dvd_card_sub_one hnz)
  rw [hord] at hle
  have hlle : l ≤ l^(j+1) := by
    simpa using (Nat.pow_le_pow_right hl.pos (show 1 ≤ j+1 by omega))
  exact ⟨hord, by omega, hprev⟩

private theorem val_balance {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hq2 : q ≠ 2) :
    n.factorization q =
      ∑ r ∈ n.primeFactors, (1+r^n.factorization r).factorization q := by
  have h := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hh := congrArg (fun a : ℕ => a.factorization q) h
  have hnd : ¬q ∣ 2 :=
    fun hd => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)
  rw [Nat.factorization_prod (fun r _ => by positivity),
    Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne',
    Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnd, zero_add] at hh
  exact hh.symm

private def signed (b : Bool) (u : ℕ) : ℕ :=
  if b then 2^u+1+2^((u+1)/2) else 2^u+1-2^((u+1)/2)

private theorem half_le (u : ℕ) (hu : Odd u) :
    2^((u+1)/2) ≤ (2:ℕ)^u :=
  Nat.pow_le_pow_right (by decide) (by have := hu.pos; omega)

private theorem signed_pos (b : Bool) (u : ℕ) (hu : Odd u) :
    0 < signed b u := by
  have h := half_le u hu
  cases b <;> simp [signed] <;> omega

private theorem signed_cast (R : Type*) [Ring R] (b : Bool) (u : ℕ)
    (hu : Odd u) :
    (signed b u : R) =
      if b then (2:R)^u+1+2^((u+1)/2) else 2^u+1-2^((u+1)/2) := by
  have h : 2^((u+1)/2) ≤ (2:ℕ)^u+1 :=
    (half_le u hu).trans (Nat.le_succ _)
  cases b <;> simp [signed,Nat.cast_sub h]

private theorem signed_product (u : ℕ) (hu : Odd u) :
    signed false u * signed true u = 4^u+1 := by
  have hhalf : (u+1)/2+(u+1)/2=u+1 := by
    have := Nat.odd_iff.mp hu
    omega
  have hy : (2:ℤ)^((u+1)/2)*2^((u+1)/2)=2*(2:ℤ)^u := by
    rw [← pow_add,hhalf,pow_succ]
    ring
  have hx : (2:ℤ)^u*2^u=(4:ℤ)^u := by
    rw [← mul_pow] <;> norm_num
  have he : (signed false u:ℤ)*(signed true u:ℤ)=(4:ℤ)^u+1 := by
    rw [signed_cast ℤ false u hu,signed_cast ℤ true u hu]
    simp <;> linear_combination hx-hy
  exact_mod_cast he

private theorem half_mul {u l : ℕ} (hu : Odd u) (hl : Odd l) :
    (u*l+1)/2=(u+1)/2+u*((l-1)/2) := by
  have h1 : 2*((u*l+1)/2)=u*l+1 := by
    have := Nat.odd_iff.mp (hu.mul hl)
    omega
  have h2 : 2*((u+1)/2)=u+1 := by
    have := Nat.odd_iff.mp hu
    omega
  have h3 : 2*((l-1)/2)+1=l := by
    have := Nat.odd_iff.mp hl
    omega
  have h4 : u*(2*((l-1)/2)+1)=u*l :=
    congrArg (fun a : ℕ => u*a) h3
  nlinarith only [h1,h2,h4]

private theorem signed_layer_dvd (b : Bool) {u l : ℕ} (hu : Odd u)
    (hl : l%8=5 ∨ l%8=7) :
    signed b u ∣ signed (if l%8=5 then !b else b) (u*l) := by
  have ol : Odd l := Nat.odd_iff.mpr (by omega)
  let m := signed b u
  let x : ZMod m := (2:ZMod m)^u
  let y : ZMod m := (2:ZMod m)^((u+1)/2)
  have hz : (if b then x+1+y else x+1-y)=0 := by
    have h : (signed b u : ZMod m)=0 := ZMod.natCast_self m
    rw [signed_cast (ZMod m) b u hu] at h
    exact h
  have hd : m ∣ 4^u+1 := by
    rw [← signed_product u hu]
    cases b
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
  have hseed := (ZMod.natCast_eq_zero_iff (4^u+1) m).mpr hd
  push_cast at hseed
  have hxprod : x*x=(4:ZMod m)^u := by
    dsimp [x]
    rw [← mul_pow] <;> norm_num
  have hx2 : x^2 = -1 := by linear_combination hxprod+hseed
  have hx4 : x^4=1 := by
    calc
      x^4=(x^2)^2 := by ring
      _=1 := by rw [hx2] <;> ring
  have hx8 : x^8=1 := by
    calc
      x^8=(x^4)^2 := by ring
      _=1 := by rw [hx4] <;> ring
  have hpow : (2:ZMod m)^(u*l)=x^l := by
    dsimp [x]
    rw [pow_mul]
  have hY : (2:ZMod m)^((u*l+1)/2)=y*x^((l-1)/2) := by
    rw [half_mul hu ol,pow_add,pow_mul]
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [signed_cast (ZMod m) _ _ (hu.mul ol),hpow,hY]
  rcases hl with h5 | h7
  · have hxp : x^l=x := by
      calc
        x^l=x^(8*(l/8)+5) := by rw [show 8*(l/8)+5=l by omega]
        _=x := by
          rw [pow_add,pow_mul,hx8,one_pow,one_mul]
          calc
            x^5=x^4*x := by ring
            _=x := by rw [hx4,one_mul]
    have hxq : x^((l-1)/2) = -1 := by
      rw [show (l-1)/2=4*(l/8)+2 by omega,
        pow_add,pow_mul,hx4,one_pow,one_mul,hx2]
    rw [if_pos h5,hxp,hxq]
    cases b <;> simp at hz ⊢ <;> linear_combination hz
  · have hxp : x^l = -x := by
      calc
        x^l=x^(8*(l/8)+7) := by rw [show 8*(l/8)+7=l by omega]
        _ = -x := by
          rw [pow_add,pow_mul,hx8,one_pow,one_mul]
          calc
            x^7=x^4*x^2*x := by ring
            _ = -x := by rw [hx4,hx2]; ring
    have hxq : x^((l-1)/2) = -x := by
      rw [show (l-1)/2=4*(l/8)+3 by omega,
        pow_add,pow_mul,hx4,one_pow,one_mul]
      calc
        x^3=x^2*x := by ring
        _ = -x := by rw [hx2] <;> ring
    rw [if_neg (by omega : l%8 ≠ 5),hxp,hxq]
    cases b <;> simp at hz ⊢ <;> linear_combination -x*hz+hx2

private theorem signed_mod_three (b : Bool) {u : ℕ} (hu : Odd u) :
    (signed b u : ZMod 3) =
      if b then (2:ZMod 3)^((u+1)/2)
      else -(2:ZMod 3)^((u+1)/2) := by
  have hx : (2:ZMod 3)^u = -1 := by
    rw [show (2:ZMod 3) = -1 by decide,hu.neg_one_pow]
  rw [signed_cast (ZMod 3) b u hu,hx]
  cases b <;> simp

private theorem quotient_mod_three (b : Bool) {u l Q : ℕ} (hu : Odd u)
    (hl : l%8=5 ∨ l%8=7)
    (hQ : signed b u * Q =
      signed (if l%8=5 then !b else b) (u*l)) : Q%3=2 := by
  have ol : Odd l := Nat.odd_iff.mpr (by omega)
  let y : ZMod 3 := (2:ZMod 3)^((u+1)/2)
  have hy : y ≠ 0 := pow_ne_zero _ (by decide)
  have hx : (2:ZMod 3)^u = -1 := by
    rw [show (2:ZMod 3) = -1 by decide,hu.neg_one_pow]
  have hY : (2:ZMod 3)^((u*l+1)/2)=y*(-1)^((l-1)/2) := by
    rw [half_mul hu ol,pow_add,pow_mul,hx]
  have hc := congrArg (fun a : ℕ => (a:ZMod 3)) hQ
  push_cast at hc
  rw [signed_mod_three b hu,signed_mod_three _ (hu.mul ol),hY] at hc
  change (if b then y else -y)*(Q:ZMod 3) =
    if (if l%8=5 then !b else b) then y*(-1)^((l-1)/2)
    else -(y*(-1)^((l-1)/2)) at hc
  have hp : y*((Q:ZMod 3)+1)=0 := by
    rcases hl with h5|h7
    · have he : Even ((l-1)/2) := Nat.even_iff.mpr (by omega)
      rw [if_pos h5,he.neg_one_pow] at hc
      cases b <;> simp at hc <;>
        (first | linear_combination hc | linear_combination -hc)
    · have ho : Odd ((l-1)/2) := Nat.odd_iff.mpr (by omega)
      rw [if_neg (by omega : l%8 ≠ 5),ho.neg_one_pow] at hc
      cases b <;> simp at hc <;>
        (first | linear_combination hc | linear_combination -hc)
  have hz := (mul_eq_zero.mp hp).resolve_left hy
  have he : (Q:ZMod 3) = -1 := by linear_combination hz
  have hv := congrArg ZMod.val he
  simpa using hv

private theorem mod_three_factor {Q : ℕ} (h : Q%3=2) :
    ∃ q ∈ Q.primeFactors, q%3=2 := by
  classical
  have hQ : Q ≠ 0 := by omega
  by_contra hn
  have hall : ∀ q ∈ Q.primeFactors, (q:ZMod 3)=1 := by
    intro q hq
    have hbad : q%3 ≠ 2 := fun h' => hn ⟨q,hq,h'⟩
    have hnonzero : q%3 ≠ 0 := by
      intro hz
      have hd := (Nat.dvd_of_mod_eq_zero hz).trans
        (Nat.dvd_of_mem_primeFactors hq)
      have := Nat.mod_eq_zero_of_dvd hd
      omega
    have hm : q%3=1 := by omega
    rw [← ZMod.natCast_mod q 3,hm] <;> rfl
  have hp :
      (∏ q ∈ Q.primeFactors,(q:ZMod 3)^Q.factorization q)=1 := by
    apply Finset.prod_eq_one
    intro q hq
    rw [hall q hq,one_pow]
  have hcast := congrArg (fun a : ℕ => (a:ZMod 3))
    (Nat.prod_primeFactors_pow_factorization hQ)
  push_cast at hcast
  rw [hp] at hcast
  have hmod : Q%3=1 := by
    calc
      Q%3 = (Q : ZMod 3).val := (ZMod.val_natCast 3 Q).symm
      _ = (1 : ZMod 3).val := congrArg ZMod.val hcast
      _ = 1 := by decide
  exact (by decide : (2 : ℕ) ≠ 1) (h.symm.trans hmod)

private theorem no_shared_signed {q u : ℕ} (hq : q.Prime) (hu : Odd u)
    (h0 : q ∣ signed false u) (h1 : q ∣ signed true u) : False := by
  letI : Fact q.Prime := ⟨hq⟩
  have hd : q ∣ 4^u+1 := by
    rw [← signed_product u hu]
    exact dvd_mul_of_dvd_left h0 _
  have h4 := seed_mod_four hq hu hd
  have hq2 : q ≠ 2 := by omega
  have h2 : (2:ZMod q) ≠ 0 := by
    intro hz
    have hd2 := (ZMod.natCast_eq_zero_iff 2 q).mp
      (by exact_mod_cast hz)
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd2)
  have hz0 := (ZMod.natCast_eq_zero_iff _ q).mpr h0
  have hz1 := (ZMod.natCast_eq_zero_iff _ q).mpr h1
  rw [signed_cast (ZMod q) false u hu] at hz0
  rw [signed_cast (ZMod q) true u hu] at hz1
  simp at hz0 hz1
  have hz : (2:ZMod q)*2^((u+1)/2)=0 := by
    linear_combination hz1-hz0
  exact (mul_ne_zero h2 (pow_ne_zero _ h2)) hz

private theorem five_not_quotient {l j Q : ℕ} (hl : l.Prime) (ol : Odd l)
    (hl5 : l ≠ 5) (he : (4^(l^j)+1)*Q=4^(l^(j+1))+1) :
    ¬5 ∣ Q := by
  have hprev : 5 ∣ 4^(l^j)+1 := by
    apply (seed_iff 5 (l^j) ol.pow).mpr
    rw [show (-4:ZMod 5)=1 by decide,one_pow]
  have hQ : Q ≠ 0 := by
    intro h
    simp [h] at he
  have hnd : ¬5 ∣ l :=
    fun h => hl5 ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hl).mp h).symm
  have hv := val_lte Nat.prime_five (by decide : Odd (5:ℕ)) hprev ol
  rw [← pow_mul,← pow_succ,← he,
    Nat.factorization_mul (by positivity) hQ,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnd,add_zero] at hv
  intro hd
  have := Nat.prime_five.factorization_pos_of_dvd hQ hd
  omega

private theorem signed_layer_primes {l j : ℕ} (hl : l.Prime)
    (h8 : l%8=5 ∨ l%8=7) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q≠r ∧ q%12=5 ∧ r%12=5 ∧
      (q≠5 → q ∣ 4^(l^(j+1))+1 ∧ ¬q ∣ 4^(l^j)+1) ∧
      (r≠5 → r ∣ 4^(l^(j+1))+1 ∧ ¬r ∣ 4^(l^j)+1) ∧
      (l≠5 → q≠5 ∧ r≠5) := by
  have ol : Odd l := Nat.odd_iff.mpr (by omega)
  let u := l^j
  have hu : Odd u := ol.pow
  obtain ⟨A,hA⟩ := signed_layer_dvd false hu h8
  obtain ⟨B,hB⟩ := signed_layer_dvd true hu h8
  have hA' : signed false u*A =
      signed (if l%8=5 then !false else false) (u*l) := hA.symm
  have hB' : signed true u*B =
      signed (if l%8=5 then !true else true) (u*l) := hB.symm
  have he : (4^(l^j)+1)*(A*B)=4^(l^(j+1))+1 := by
    rw [← signed_product u hu]
    calc
      signed false u * signed true u * (A*B) =
          (signed false u*A)*(signed true u*B) := by ring
      _ = 4^(l^(j+1))+1 := by
        rw [hA',hB']
        have he' : u*l=l^(j+1) := by
          dsimp [u] <;> rw [pow_succ]
        rw [← he',← signed_product (u*l) (hu.mul ol)]
        by_cases hh : l%8=5 <;> simp [hh,mul_comm]
  obtain ⟨q,hqA,hq3⟩ :=
    mod_three_factor (quotient_mod_three false hu h8 hA')
  obtain ⟨r,hrB,hr3⟩ :=
    mod_three_factor (quotient_mod_three true hu h8 hB')
  have hq := Nat.prime_of_mem_primeFactors hqA
  have hr := Nat.prime_of_mem_primeFactors hrB
  have hdq := Nat.dvd_of_mem_primeFactors hqA
  have hdr := Nat.dvd_of_mem_primeFactors hrB
  have hqAB : q ∣ A*B := dvd_mul_of_dvd_left hdq _
  have hrAB : r ∣ A*B := dvd_mul_of_dvd_right hdr _
  have hsQ : q ∣ 4^(l^(j+1))+1 := by
    rw [← he]
    exact dvd_mul_of_dvd_right hqAB _
  have hsR : r ∣ 4^(l^(j+1))+1 := by
    rw [← he]
    exact dvd_mul_of_dvd_right hrAB _
  have hq4 := seed_mod_four hq ol.pow hsQ
  have hr4 := seed_mod_four hr ol.pow hsR
  have hne : q≠r := by
    intro hqr
    subst r
    have d1 : q ∣ signed (if l%8=5 then !false else false) (u*l) := by
      rw [← hA']
      exact dvd_mul_of_dvd_right hdq _
    have d2 : q ∣ signed (if l%8=5 then !true else true) (u*l) := by
      rw [← hB']
      exact dvd_mul_of_dvd_right hdr _
    by_cases h5 : l%8=5
    · simp [h5] at d1 d2
      exact no_shared_signed hq (hu.mul ol) d2 d1
    · simp [h5] at d1 d2
      exact no_shared_signed hq (hu.mul ol) d1 d2
  refine ⟨q,r,hq,hr,hne,by omega,by omega,?_,?_,?_⟩
  · intro h5
    exact ⟨hsQ,(layer_order hl ol hq h5 hqAB he).2.2⟩
  · intro h5
    exact ⟨hsR,(layer_order hl ol hr h5 hrAB he).2.2⟩
  · intro h5
    have hnd := five_not_quotient hl ol h5 he
    exact ⟨fun h => hnd (h ▸ hqAB),fun h => hnd (h ▸ hrAB)⟩

private theorem build_witnesses (l : ℕ) (hl : l.Prime)
    (h8 : l%8=5 ∨ l%8=7) (k : ℕ) :
    ∃ S : Finset ℕ, S.card=(if l=5 then 1 else 2)*k ∧
      ∀ q∈S, q.Prime ∧ q%12=5 ∧ q≠5 ∧ q ∣ 4^(l^k)+1 := by
  classical
  have ol : Odd l := Nat.odd_iff.mpr (by omega)
  induction k with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨S,hcard,hS⟩ := ih
    obtain ⟨q,r,hq,hr,hne,hq12,hr12,hqd,hrd,h5⟩ :=
      signed_layer_primes hl h8 (j:=k)
    have hold : ∀ a∈S, a.Prime ∧ a%12=5 ∧ a≠5 ∧
        a ∣ 4^(l^(k+1))+1 := by
      intro a ha
      obtain ⟨hp,hm,hne5,hd⟩ := hS a ha
      exact ⟨hp,hm,hne5,seed_mono ol.pow ol.pow
        (by rw [pow_succ]; exact dvd_mul_right _ _) hd⟩
    have hqnew (hq5 : q≠5) : q∉S :=
      fun hm => (hqd hq5).2 (hS q hm).2.2.2
    have hrnew (hr5 : r≠5) : r∉S :=
      fun hm => (hrd hr5).2 (hS r hm).2.2.2
    by_cases hl5 : l=5
    · by_cases hq5 : q=5
      · have hr5 : r≠5 := fun h => hne (hq5.trans h.symm)
        refine ⟨insert r S,?_,?_⟩
        · rw [Finset.card_insert_of_notMem (hrnew hr5),hcard]
          simp [hl5]
        · intro a ha
          rcases Finset.mem_insert.mp ha with rfl|ha
          · exact ⟨hr,hr12,hr5,(hrd hr5).1⟩
          · exact hold a ha
      · refine ⟨insert q S,?_,?_⟩
        · rw [Finset.card_insert_of_notMem (hqnew hq5),hcard]
          simp [hl5]
        · intro a ha
          rcases Finset.mem_insert.mp ha with rfl|ha
          · exact ⟨hq,hq12,hq5,(hqd hq5).1⟩
          · exact hold a ha
    · obtain ⟨hq5,hr5⟩ := h5 hl5
      have hqins : q∉insert r S := by simp [hne,hqnew hq5]
      refine ⟨insert q (insert r S),?_,?_⟩
      · rw [Finset.card_insert_of_notMem hqins,
          Finset.card_insert_of_notMem (hrnew hr5),hcard]
        simp [hl5] <;> omega
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl|ha
        · exact ⟨hq,hq12,hq5,(hqd hq5).1⟩
        rcases Finset.mem_insert.mp ha with rfl|ha
        · exact ⟨hr,hr12,hr5,(hrd hr5).1⟩
        · exact hold a ha

private theorem three_source {q e : ℕ} (hq : q%3=2) (he : Odd e) :
    3 ∣ 1+q^e := by
  have hqz : (q:ZMod 3) = -1 := by
    rw [← ZMod.natCast_mod q 3,hq] <;> decide
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [hqz,he.neg_one_pow] <;> ring

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R1_H4_R2_H3_R1_H1_R1.H2 := by
  classical
  intro n t hn ha ht h5o l hl h8
  have hp := Nat.prime_of_mem_primeFactors hl
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization,Finsupp.mem_support_iff,ha]
    exact Nat.mul_ne_zero (by decide) ht.pos.ne'
  have h5mem : 5 ∈ n.primeFactors := by
    rw [← Nat.support_factorization,Finsupp.mem_support_iff]
    exact h5o.pos.ne'
  have ol := ht.of_dvd_nat (Nat.dvd_of_mem_primeFactors hl)
  obtain ⟨S,hcard,hS⟩ := build_witnesses l hp h8 (t.factorization l)
  have hld : l^t.factorization l ∣ t :=
    (hp.pow_dvd_iff_le_factorization ht.pos.ne').mpr le_rfl
  have hseed (q : ℕ) (hq : q∈S) : q ∣ 4^t+1 :=
    seed_mono ol.pow ht hld (hS q hq).2.2.2
  have hmem (q : ℕ) (hq : q∈S) : q∈n.primeFactors := by
    obtain ⟨hqp,hq12,_,_⟩ := hS q hq
    have hb := val_balance hn hqp (by omega)
    have hval : 0 < (4^t+1).factorization q :=
      hqp.factorization_pos_of_dvd (by positivity) (hseed q hq)
    have h2eq : (1+2^n.factorization 2).factorization q =
        (4^t+1).factorization q := by
      rw [ha,pow_mul,add_comm] <;> norm_num
    have hsle := Finset.single_le_sum
      (f:=fun r => (1+r^n.factorization r).factorization q)
      (fun _ _ => Nat.zero_le _) h2mem
    rw [← hb,h2eq] at hsle
    rw [← Nat.support_factorization,Finsupp.mem_support_iff]
    exact (hval.trans_le hsle).ne'
  let E := (4^t+1).primeFactors.filter
    (fun q => q%12=5 ∧ q≠5 ∧ Even (n.factorization q))
  let A := S.filter (fun q => Even (n.factorization q))
  let B := S.filter (fun q => ¬Even (n.factorization q))
  have hsplit : A.card+B.card=S.card :=
    Finset.card_filter_add_card_filter_not _
  have hAE : A⊆E := by
    intro q hq
    obtain ⟨hS',hEven⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqp,hm,h5,_⟩ := hS q hS'
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr
        ⟨hqp,hseed q hS',by positivity⟩,hm,h5,hEven⟩
  have hBsub : insert 5 B ⊆ n.primeFactors := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl|hq
    · exact h5mem
    · exact hmem q (Finset.mem_filter.mp hq).1
  have h5not : 5∉B := by
    intro h
    exact (hS 5 (Finset.mem_filter.mp h).1).2.2.1 rfl
  let f := fun q : ℕ => (1+q^n.factorization q).factorization 3
  have hBone : ∀ q∈B, 1 ≤ f q := by
    intro q hq
    obtain ⟨hS',hEven⟩ := Finset.mem_filter.mp hq
    have h3 : q%3=2 := by
      have := (hS q hS').2.1
      omega
    have hOdd : Odd (n.factorization q) := by
      have hno : ¬ Even (n.factorization q) := hEven
      simp only [Nat.even_iff] at hno
      exact Nat.odd_iff.mpr (by omega)
    have hd := three_source h3 hOdd
    exact Nat.prime_three.factorization_pos_of_dvd (by positivity) hd
  have hsum : B.card ≤ ∑ q∈B,f q := by
    calc
      B.card = ∑ _q∈B,(1:ℕ) := by simp
      _ ≤ ∑ q∈B,f q := Finset.sum_le_sum hBone
  have hb := val_balance hn Nat.prime_three (by decide)
  have h5val : f 5 = 1+(n.factorization 5).factorization 3 := by
    have h := val_lte Nat.prime_three
      (by decide : Odd (3:ℕ)) (by decide : 3∣5+1) h5o
    have h6 : (5+1:ℕ).factorization 3=1 := by
      rw [show (5+1:ℕ)=2*3 by decide,
        Nat.factorization_mul
          (by decide : (2:ℕ) ≠ 0)
          (by decide : (3:ℕ) ≠ 0),
        Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd
          (by decide : ¬ 3 ∣ (2:ℕ)),
        Nat.prime_three.factorization_self, zero_add]
    dsimp [f]
    rw [add_comm 1, h, h6]
  have hsum' : ∑ q∈insert 5 B,f q ≤ ∑ q∈n.primeFactors,f q :=
    Finset.sum_le_sum_of_subset_of_nonneg hBsub
      (fun _ _ _ => Nat.zero_le _)
  change n.factorization 3 = ∑ q∈n.primeFactors,f q at hb
  rw [Finset.sum_insert h5not,h5val,← hb] at hsum'
  have hAc := Finset.card_le_card hAE
  change (if l=5 then 1 else 2)*t.factorization l+1+
    (n.factorization 5).factorization 3 ≤ E.card+n.factorization 3
  omega
