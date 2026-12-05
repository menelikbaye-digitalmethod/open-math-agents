import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H2_R1

/-!
Split the binary cofactor into odd-index cyclotomic factors evaluated at
the negative binary base. Each factor indexed by the product of two
distinct odd primes lies strictly above its dyadic normalisation and at
most nine eighths of that normalisation.

The global abundance is below four thirds. Splitting the successor balance
at any such factor forces its normalised component into the open interval
from one to three halves. A dyadic component needs at least two ternary
units to lie in this interval. Three distinct prime factors of the
multiplier would supply three factors of this type whose product divides the cofactor. They
would exceed the four ternary units in the balance.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H2_R1_H1_R1

open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H2_R1
  (split_seed complementary)

private abbrev shifted (V : Finset ℕ) : ℕ := ∏ r∈V,(r+1)
private abbrev unshifted (V : Finset ℕ) : ℕ := ∏ r∈V,r

private theorem ratio_sub {U V : Finset ℕ} (hsub : U⊆V)
    (h : 3*shifted V < 4*unshifted V) : 3*shifted U < 4*unshifted U := by
  classical
  have hp := Finset.prod_le_prod' (s:=V \ U) (f:=id) (g:=fun r : ℕ => r+1)
    (fun r _ => Nat.le_succ r)
  change unshifted (V \ U) ≤ shifted (V \ U) at hp
  have hA : shifted (V \ U)*shifted U = shifted V :=
    Finset.prod_sdiff (f:=fun r : ℕ => r+1) hsub
  have hB : unshifted (V \ U)*unshifted U = unshifted V :=
    Finset.prod_sdiff (f:=fun r : ℕ => r) hsub
  apply Nat.lt_of_mul_lt_mul_left (a:=unshifted (V \ U))
  calc
    _ = 3*(unshifted (V \ U)*shifted U) := by ring
    _ ≤ 3*(shifted (V \ U)*shifted U) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp)
    _ < 4*unshifted V := hA.symm ▸ h
    _ = _ := by rw [←hB]; ring

private theorem no_small_charge {m a b : ℕ}
    (hlo : 2^m < 2^a*3^b) (hhi : 2*(2^a*3^b) < 3*2^m) : 2 ≤ b := by
  by_contra! hb
  rcases (show b=0 ∨ b=1 by omega) with rfl | rfl
  · simp only [pow_zero,mul_one] at hlo hhi
    by_cases ha : a ≤ m
    · exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ha)) hlo
    · have hpow := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show m+1 ≤ a by omega)
      rw [pow_succ] at hpow
      omega
  · simp only [pow_one] at hlo hhi
    by_cases ha : a+2 ≤ m
    · have hpow := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ha
      rw [pow_add,show (2:ℕ)^2=4 by decide] at hpow
      omega
    · have hpow := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show m ≤ a+1 by omega)
      rw [pow_succ] at hpow
      omega

private theorem local_ternary {D m a b : ℕ} {U : Finset ℕ}
    (pr : ∀ r∈U, 0<r) (hratio : 3*shifted U < 4*unshifted U)
    (hlo : 2^m<D) (hhi : 8*D ≤ 9*2^m)
    (hbal : D*shifted U = 2^a*3^b*unshifted U) : 2 ≤ b := by
  have hR : 0<unshifted U := Finset.prod_pos pr
  have hD : 0<D := Nat.zero_lt_of_lt hlo
  have hshift := Finset.prod_le_prod' (s:=U) (f:=id) (g:=fun r : ℕ => r+1)
    (fun r _ => Nat.le_succ r)
  have hval : D ≤ 2^a*3^b := by
    apply Nat.le_of_mul_le_mul_right _ hR
    rw [←hbal]
    exact Nat.mul_le_mul_left _ hshift
  have hu : 3*(2^a*3^b) < 4*D := by
    apply Nat.lt_of_mul_lt_mul_left (a:=unshifted U)
    calc
      _ = 3*((2^a*3^b)*unshifted U) := by ring
      _ = D*(3*shifted U) := by rw [←hbal]; ring
      _ < D*(4*unshifted U) := Nat.mul_lt_mul_of_pos_left hratio hD
      _ = _ := by ring
  exact no_small_charge (hlo.trans_le hval) (by omega)

/-- A product of positive-normalised seed factors costs two ternary units per factor. -/
theorem ternary_packet_budget (L : List (ℕ×ℕ))
    (hsize : ∀ d∈L, 2^d.2 < d.1 ∧ 8*d.1 ≤ 9*2^d.2)
    {Q a b : ℕ} {V : Finset ℕ} (pr : ∀r∈V,r.Prime ∧ 3<r)
    (hratio : 3*shifted V < 4*unshifted V)
    (hbal : Q*shifted V = 2^a*3^b*unshifted V)
    (hd : (L.map Prod.fst).prod ∣ Q) : 2*L.length ≤ b := by
  classical
  induction L generalizing Q a b V with
  | nil => simp
  | cons head tail ih =>
    obtain ⟨c,hc⟩ := hd
    change Q = (head.1*(tail.map Prod.fst).prod)*c at hc
    let K := (tail.map Prod.fst).prod*c
    have hseed : Q=head.1*K := hc.trans (by dsimp [K]; ring)
    rw [hseed] at hbal
    obtain ⟨U,hsub,aa,haa,j,hj,hU⟩ := split_seed V pr head.1 K a b hbal
    have hhead := hsize head (List.mem_cons_self)
    have j2 := local_ternary (fun r hr => Nat.zero_lt_of_lt (pr r (hsub hr)).2)
      (ratio_sub hsub hratio) hhead.1 hhead.2 hU
    have eq := complementary hsub (fun r hr => Nat.zero_lt_of_lt (pr r hr).2) haa hj hU hbal
    have sub : V \ U ⊆ V := Finset.sdiff_subset
    have ht := ih (fun d hd => hsize d (List.mem_cons_of_mem _ hd))
      (fun r hr => pr r (sub hr)) (ratio_sub sub hratio) eq ⟨c,rfl⟩
    simp only [List.length_cons]
    omega

private noncomputable def packet (x d : ℕ) : ℕ :=
  (((Polynomial.cyclotomic d ℤ).eval (-(x:ℤ)))).natAbs

private theorem packet_one (x : ℕ) : packet x 1=x+1 := by
  unfold packet
  rw [Polynomial.cyclotomic_one,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_one,
    show -(x:ℤ)-1=-((x:ℤ)+1) by ring,Int.natAbs_neg]
  norm_cast

private theorem packet_product (x s : ℕ) (hs : Odd s) :
    ∏ d∈s.divisors, packet x d = x^s+1 := by
  have he := congrArg (fun P : Polynomial ℤ => P.eval (-(x:ℤ)))
    (Polynomial.prod_cyclotomic_eq_X_pow_sub_one hs.pos ℤ)
  rw [Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.eval_one,hs.neg_pow] at he
  calc
    _ = (∏ d∈s.divisors,(Polynomial.cyclotomic d ℤ).eval (-(x:ℤ))).natAbs := by
      exact (map_prod Int.natAbsHom (fun d => (Polynomial.cyclotomic d ℤ).eval (-(x:ℤ)))
        s.divisors).symm
    _ = _ := by
      rw [he,show -((x:ℤ)^s)-1=-((x^s+1:ℕ):ℤ) by push_cast; ring,Int.natAbs_neg]
      exact Int.natAbs_natCast _

private theorem divisors_prime_pair {p : ℕ} (hp : p.Prime) : p.divisors = {1,p} := by
  ext d
  rw [Nat.mem_divisors,Finset.mem_insert,Finset.mem_singleton]
  exact ⟨fun h => (Nat.dvd_prime hp).mp h.1,fun h => ⟨(Nat.dvd_prime hp).mpr h,hp.ne_zero⟩⟩

private theorem divisors_two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (p*q).divisors={1,p,q,p*q} := by
  ext d
  simp only [Nat.mem_divisors,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨h,_⟩
    obtain ⟨u,v,hu,hv,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul h
    rcases (Nat.dvd_prime hp).mp hu with rfl|rfl <;>
      rcases (Nat.dvd_prime hq).mp hv with rfl|rfl <;> simp
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨one_dvd _,mul_ne_zero hp.ne_zero hq.ne_zero⟩
    · exact ⟨dvd_mul_right _ _,mul_ne_zero hp.ne_zero hq.ne_zero⟩
    · exact ⟨dvd_mul_left _ _,mul_ne_zero hp.ne_zero hq.ne_zero⟩
    · exact ⟨dvd_rfl,mul_ne_zero hp.ne_zero hq.ne_zero⟩

private theorem one_prime_packet (x : ℕ) {p : ℕ} (hp : p.Prime) (hp2 : p≠2) :
    (x+1)*packet x p=x^p+1 := by
  have he := packet_product x p (hp.odd_of_ne_two hp2)
  rw [divisors_prime_pair hp,Finset.prod_pair hp.one_lt.ne,packet_one] at he
  exact he

theorem pair_packet_identity (x : ℕ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p≠2) (hq2 : q≠2) (hne : p≠q) :
    packet x (p*q)*((x^p+1)*(x^q+1))=(x+1)*(x^(p*q)+1) := by
  have hltp : p < p*q := by
    simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hp.pos
  have hltq : q < p*q := by
    simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hq.pos
  have h1 : 1 ∉ ({p,q,p*q}:Finset ℕ) := by simp [hp.one_lt.ne,hq.one_lt.ne,(hp.one_lt.trans hltp).ne]
  have hpq : p ∉ ({q,p*q}:Finset ℕ) := by simp [hne,hltp.ne]
  have he := packet_product x (p*q) ((hp.odd_of_ne_two hp2).mul (hq.odd_of_ne_two hq2))
  rw [divisors_two_primes hp hq,Finset.prod_insert h1,Finset.prod_insert hpq,
    Finset.prod_pair hltq.ne,packet_one] at he
  rw [←one_prime_packet x hp hp2,←one_prime_packet x hq hq2,←he]
  ring

private theorem bounds_of_packet_identity {x A B Z Y D : ℕ}
    (hx : 32 ≤ x) (hA : 4*x ≤ A) (hB : 4*x ≤ B) (hZ : x ≤ Z)
    (hcore : x*Z=Y*A*B)
    (hidentity : D*((A+1)*(B+1))=(x+1)*(Z+1)) :
    Y<D ∧ 8*D ≤ 9*Y := by
  have hx0 : 0<x := by omega
  have hA4 : (4*x)*A ≤ A*B := by
    rw [mul_comm (4*x)]
    exact Nat.mul_le_mul_left _ hB
  have hB4 : (4*x)*B ≤ A*B := Nat.mul_le_mul_right _ hA
  have hone : 4*x ≤ A*B := hA.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hsmall : x*(A+B+1) ≤ A*B := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<(4:ℕ))
    calc
      4*(x*(A+B+1)) = (4*x)*A+(4*x)*B+4*x := by ring
      _ ≤ A*B+A*B+A*B := Nat.add_le_add (Nat.add_le_add hA4 hB4) hone
      _ ≤ 4*(A*B) := by omega
  have htail : Y*(A+B+1) ≤ Z := by
    apply Nat.le_of_mul_le_mul_left _ hx0
    calc
      x*(Y*(A+B+1)) = Y*(x*(A+B+1)) := by ring
      _ ≤ Y*(A*B) := Nat.mul_le_mul_left _ hsmall
      _ = x*Z := by rw [hcore]; ring
  have hlo : Y<D := by
    apply Nat.lt_of_mul_lt_mul_right (a:=(A+1)*(B+1))
    calc
      Y*((A+1)*(B+1)) = x*Z+Y*(A+B+1) := by rw [hcore]; ring
      _ ≤ x*Z+Z := Nat.add_le_add_left htail _
      _ < (x+1)*(Z+1) := by nlinarith
      _ = _ := hidentity.symm
  have hx' : 32*(x+1) ≤ 33*x := by omega
  have hz' : 32*(Z+1) ≤ 33*Z := by omega
  have hs : 8*((x+1)*(Z+1)) ≤ 9*(x*Z) := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<(1024:ℕ))
    calc
      1024*(8*((x+1)*(Z+1))) = 8*((32*(x+1))*(32*(Z+1))) := by ring
      _ ≤ 8*((33*x)*(33*Z)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hx' hz')
      _ = (8*1089)*(x*Z) := by ring
      _ ≤ (1024*9)*(x*Z) := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by ring
  refine ⟨hlo,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (show 0<(A+1)*(B+1) by positivity)
  calc
    (8*D)*((A+1)*(B+1)) = 8*((x+1)*(Z+1)) := by rw [mul_assoc,hidentity]
    _ ≤ 9*(x*Z) := hs
    _ = (9*Y)*(A*B) := by rw [hcore]; ring
    _ ≤ (9*Y)*((A+1)*(B+1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))

theorem pair_packet_bounds {x p q : ℕ} (hx : 32 ≤ x) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p≠2) (hq2 : q≠2) (hne : p≠q) :
    x^((p-1)*(q-1)) < packet x (p*q) ∧ 8*packet x (p*q) ≤ 9*x^((p-1)*(q-1)) := by
  have hx0 : 0<x := by omega
  have hpow : 4*x ≤ x^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  have hA := hpow.trans (Nat.pow_le_pow_right hx0 hp.two_le)
  have hB := hpow.trans (Nat.pow_le_pow_right hx0 hq.two_le)
  have hZ : x ≤ x^(p*q) := Nat.le_pow (Nat.mul_pos hp.pos hq.pos)
  have he : 1+p*q=(p-1)*(q-1)+p+q := by
    have hap : 1 ≤ p := hp.one_lt.le
    have haq : 1 ≤ q := hq.one_lt.le
    zify [hap,haq]
    ring
  have he' : x*x^(p*q)=x^((p-1)*(q-1))*x^p*x^q := by
    calc
      _ = x^(1+p*q) := by rw [pow_add,pow_one]
      _ = x^((p-1)*(q-1)+p+q) := by rw [he]
      _ = _ := by rw [pow_add,pow_add]
  exact bounds_of_packet_identity hx hA hB hZ he' (pair_packet_identity x hp hq hp2 hq2 hne)

private theorem ratio_of_binary_balance {k s Q : ℕ} {V : Finset ℕ}
    (hk : 6 ≤ k) (hs : 1<s) (pr : ∀r∈V,0<r)
    (hQ : 2^(k*s)+1=(2^k+1)*Q)
    (hbal : Q*shifted V=2^(k*(s-1)-6)*3^4*unshifted V) :
    3*shifted V < 4*unshifted V := by
  let x := 2^k
  let m := k*(s-1)
  let w := 2^(m-6)
  have hx : 32 ≤ x := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 5 ≤ k)
  have hm : 6 ≤ m := calc
    6 ≤ k := hk
    _ ≤ k*(s-1) := by
      simpa only [mul_one] using Nat.mul_le_mul_left k (by omega : 1 ≤ s-1)
  have hmPower : 2^m=64*w := by
    calc
      _ = 2^(m-6+6) := by rw [Nat.sub_add_cancel hm]
      _ = _ := by rw [pow_add]; change w*64=64*w; rw [mul_comm]
  have hIndex : k+m=k*s := by
    calc
      _ = k*((s-1)+1) := by simp [m,Nat.mul_add,add_comm]
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ s)]
  have hSeed : x*2^m+1=(x+1)*Q := by
    change (2:ℕ)^k*2^m+1=(2^k+1)*Q
    rw [←pow_add,hIndex]
    exact hQ
  have hcomp : 243*w < 4*Q := by
    apply Nat.lt_of_mul_lt_mul_right (a:=x+1)
    calc
      (243*w)*(x+1) = (243*(x+1))*w := by ring
      _ ≤ (256*x)*w := Nat.mul_le_mul_right _ (by omega)
      _ = 4*(x*2^m) := by rw [hmPower]; ring
      _ < 4*(x*2^m+1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (by decide)
      _ = (4*Q)*(x+1) := by rw [hSeed]; ring
  have hR : 0<unshifted V := Finset.prod_pos pr
  apply Nat.lt_of_mul_lt_mul_left (a:=Q)
  calc
    _ = 3*(Q*shifted V) := by ring
    _ = (243*w)*unshifted V := by rw [hbal]; change 3*(w*81*unshifted V)=_; ring
    _ < (4*Q)*unshifted V := Nat.mul_lt_mul_of_pos_right hcomp hR
    _ = _ := by ring

private theorem packet_product_without_one {x s Q : ℕ} (hs : Odd s)
    (hQ : x^s+1=(x+1)*Q) :
    ∏ d∈s.divisors.erase 1, packet x d = Q := by
  have h := packet_product x s hs
  rw [←Finset.mul_prod_erase _ _ (Nat.one_mem_divisors.mpr hs.pos.ne'),packet_one,
    hQ] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos x) h

private theorem three_pair_packets_divide {x s Q p q r : ℕ}
    (hs : Odd s) (hQ : x^s+1=(x+1)*Q)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p≠q) (hpr : p≠r) (hqr : q≠r)
    (hpd : p∣s) (hqd : q∣s) (hrd : r∣s) :
    packet x (p*q)*packet x (p*r)*packet x (q*r) ∣ Q := by
  have mem {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hne : a≠b)
      (hda : a∣s) (hdb : b∣s) : a*b ∈ s.divisors.erase 1 := by
    have ho : 1<a*b := by
      exact ha.one_lt.trans_le (Nat.le_mul_of_pos_right _ hb.pos)
    exact Finset.mem_erase.mpr ⟨ho.ne',Nat.mem_divisors.mpr
      ⟨((Nat.coprime_primes ha hb).mpr hne).mul_dvd_of_dvd_of_dvd hda hdb,hs.pos.ne'⟩⟩
  have hsub : ({p*q,p*r,q*r}:Finset ℕ) ⊆ s.divisors.erase 1 := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨mem hp hq hpq hpd hqd,mem hp hr hpr hpd hrd,mem hq hr hqr hqd hrd⟩
  have hD := Finset.prod_dvd_prod_of_subset _ _ (packet x) hsub
  have d1 : p*q ≠ p*r := fun h => hqr (Nat.eq_of_mul_eq_mul_left hp.pos h)
  have d2 : p*q ≠ q*r := by
    intro h
    rw [mul_comm q r] at h
    exact hpr (Nat.eq_of_mul_eq_mul_right hq.pos h)
  have d3 : p*r ≠ q*r := fun h => hpq (Nat.eq_of_mul_eq_mul_right hr.pos h)
  have dn : p*q ∉ ({p*r,q*r}:Finset ℕ) := by simp [d1,d2]
  rw [Finset.prod_insert dn,Finset.prod_pair d3,packet_product_without_one hs hQ,
    ←mul_assoc] at hD
  exact hD

theorem exponent_prime_support {k s Q : ℕ} {V : Finset ℕ}
    (hk : 6 ≤ k) (hs : 1<s) (ho : Odd s)
    (hQ : 2^(k*s)+1=(2^k+1)*Q)
    (pr : ∀r∈V,r.Prime ∧ 3<r)
    (hbal : Q*shifted V=2^(k*(s-1)-6)*3^4*unshifted V) :
    s.primeFactors.card ≤ 2 := by
  classical
  by_contra! h
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (by omega : 0<s.primeFactors.card)
  have hEraseP := Finset.card_erase_of_mem hp
  obtain ⟨q,hq⟩ := Finset.card_pos.mp (by omega : 0<(s.primeFactors.erase p).card)
  have hEraseQ := Finset.card_erase_of_mem hq
  obtain ⟨r,hr⟩ := Finset.card_pos.mp
    (by omega : 0<((s.primeFactors.erase p).erase q).card)
  have hpq : p≠q := (Finset.mem_erase.mp hq).1.symm
  have hpr : p≠r := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hr)).1.symm
  have hqr : q≠r := (Finset.mem_erase.mp hr).1.symm
  have noTwo {v : ℕ} (hv : v ∈ s.primeFactors) : v≠2 := by
    intro he
    exact (Nat.prime_two.coprime_iff_not_dvd.mp ho.coprime_two_left)
      (he ▸ Nat.dvd_of_mem_primeFactors hv)
  have hq' := Finset.mem_of_mem_erase hq
  have hr' := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr)
  have pp := Nat.prime_of_mem_primeFactors hp
  have pq := Nat.prime_of_mem_primeFactors hq'
  have pr' := Nat.prime_of_mem_primeFactors hr'
  have hQ' : (2^k)^s+1=(2^k+1)*Q := by rw [←pow_mul]; exact hQ
  have hdiv := three_pair_packets_divide ho hQ' pp pq pr' hpq hpr hqr
    (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hq') (Nat.dvd_of_mem_primeFactors hr')
  have hx : 32 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 5 ≤ k)
  let L : List (ℕ×ℕ) := [
    (packet (2^k) (p*q),k*((p-1)*(q-1))),
    (packet (2^k) (p*r),k*((p-1)*(r-1))),
    (packet (2^k) (q*r),k*((q-1)*(r-1)))]
  have hsize : ∀ d∈L,2^d.2<d.1 ∧ 8*d.1 ≤ 9*2^d.2 := by
    intro d hd
    simp only [L,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl
    · simpa only [pow_mul] using pair_packet_bounds hx pp pq (noTwo hp) (noTwo hq') hpq
    · simpa only [pow_mul] using pair_packet_bounds hx pp pr' (noTwo hp) (noTwo hr') hpr
    · simpa only [pow_mul] using pair_packet_bounds hx pq pr' (noTwo hq') (noTwo hr') hqr
  have hratio := ratio_of_binary_balance hk hs (fun r hr => Nat.zero_lt_of_lt (pr r hr).2) hQ hbal
  have impossible : 2*L.length ≤ 4 :=
    ternary_packet_budget L hsize pr hratio hbal (by simpa [L,mul_assoc] using hdiv)
  simp [L] at impossible

/-- The odd exponent multiplier is a prime power. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ k s Q : ℕ, k=2^20 → 1 < s → Odd s → s.primeFactorsList.length ≤ 89 →
    s.primeFactors.card = 1 →
    2^(k*s)+1=(2^k+1)*Q → (2^k+1).Coprime Q → Q ≡ 1 [MOD 2^k] → Q%3=1 →
    (∀q : ℕ, q.Prime → q∣Q → 2*k∣q-1) →
    ∀ V : Finset ℕ, (∀r∈V, r.Prime ∧ 3 < r ∧ r∉({547,137,23}:Finset ℕ)) →
    Q*(∏r∈V,(r+1))=2^(k*(s-1)-6)*3^4*(∏r∈V,r) →
    (V.filter (fun r => r%24=7)).card ≤ A

/-- The odd exponent multiplier has two distinct prime factors. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ k s Q : ℕ, k=2^20 → 1 < s → Odd s → s.primeFactorsList.length ≤ 89 →
    s.primeFactors.card = 2 →
    2^(k*s)+1=(2^k+1)*Q → (2^k+1).Coprime Q → Q ≡ 1 [MOD 2^k] → Q%3=1 →
    (∀q : ℕ, q.Prime → q∣Q → 2*k∣q-1) →
    ∀ V : Finset ℕ, (∀r∈V, r.Prime ∧ 3 < r ∧ r∉({547,137,23}:Finset ℕ)) →
    Q*(∏r∈V,(r+1))=2^(k*(s-1)-6)*3^4*(∏r∈V,r) →
    (V.filter (fun r => r%24=7)).card ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H2_R1.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B,?_⟩
  intro k s Q hk hs ho hlength hQ hcop hmod hthree hroot V hV hbal
  have hk6 : 6 ≤ k := hk.symm ▸ (by decide : 6 ≤ (2:ℕ)^20)
  have hcard := exponent_prime_support hk6 hs ho hQ
    (fun r hr => ⟨(hV r hr).1,(hV r hr).2.1⟩) hbal
  have hpos := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hs)
  by_cases hone : s.primeFactors.card=1
  · exact (hA k s Q hk hs ho hlength hone hQ hcop hmod hthree hroot V hV hbal).trans
      (le_max_left _ _)
  · have htwo : s.primeFactors.card=2 := by omega
    exact (hB k s Q hk hs ho hlength htwo hQ hcop hmod hthree hroot V hV hbal).trans
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H2_R1_H1_R1
