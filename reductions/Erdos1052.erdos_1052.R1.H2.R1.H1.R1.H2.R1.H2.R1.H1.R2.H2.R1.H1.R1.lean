import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

/-!
# Primitive prime factors in the binary-exponent obstruction

For a prime q > 5, a divisor congruent to two modulo three occurs in
(4^(q^k)+1)/5 precisely when a prime in this class has order 4*q^j at base
two, for some positive j ≤ k. Such a prime is at least 4*q+1, so a fixed
finite list of witness primes can cover only finitely many q. The quotient between consecutive levels is
greater than one and coprime to all earlier factors. Every prime in it
has order exactly 4*q^(k+1), so primitivity alone is guaranteed.

Euler's criterion supplies a witness whenever 4*q^j+1 is prime and
q^j is one modulo three. The finite certificates cover all 117 eligible
primes in (1200,5000]. Above 5000, the two remaining cases have distinct
multiplier congruences according as q is one or seventeen modulo 24.
The reverse implication shows that the new hypotheses are necessary.
An alternative criterion asks whether z^2+z+1 has a root modulo the cofactor.

The parent reduction and its extraction of a prime two modulo three from
a divisor in that class are due to @Pixelstorm44.
-/

-- Credit: @Denyven
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1

private theorem order_descent {u n : ℕ} (hd : u ∣ 2*n) (hn : ¬ u∣n) :
    ∃ v : ℕ, u=2*v ∧ v∣n := by
  have he : 2 ∣ u := by
    by_contra! h
    exact hn ((Nat.prime_two.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left hd)
  obtain ⟨v,rfl⟩ := he
  exact ⟨v,rfl,(Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) hd)⟩

theorem full_two_part {q u k : ℕ} (hq : q.Prime) (hd : u ∣ 4*q^k) (hn : ¬ u ∣ 2*q^k) :
    ∃ j ≤ k, u=4*q^j := by
  have dbl : u ∣ 2*(2*q^k) := by rwa [show 2*(2*q^k)=4*q^k by ring]
  obtain ⟨v,he,vd⟩ := order_descent dbl hn
  have vh : ¬ v ∣ q^k := fun h => hn (he ▸ Nat.mul_dvd_mul_left 2 h)
  obtain ⟨w,fw,wd⟩ := order_descent vd vh
  obtain ⟨j,hj,hv⟩ := (Nat.dvd_prime_pow hq).mp wd
  exact ⟨j,hj,by rw [he,fw,hv]; ring⟩

private theorem seed_five {d : ℕ} (hodd : Odd d) (hfive : ¬5∣d) :
    5 ∣ 2^(2*d)+1 ∧ ¬5 ∣ (2^(2*d)+1)/5 := by
  let r := d%10
  have he : d=10*(d/10)+r := by dsimp [r]; omega
  have hdr : r=1 ∨ r=3 ∨ r=7 ∨ r=9 := by
    rw [Nat.odd_iff] at hodd
    rw [Nat.dvd_iff_mod_eq_zero] at hfive
    dsimp [r]
    omega
  have hmod : 4^d ≡ 4^r [MOD 25] := by
    calc
      4^d = 4^(10*(d/10)+r) := congrArg (4^·) he
      _ = (4^10)^(d/10)*4^r := by rw [pow_add,pow_mul]
      _ ≡ 1^(d/10)*4^r [MOD 25] :=
        ((show 4^10 ≡ 1 [MOD 25] by decide).pow _).mul_right _
      _ = 4^r := by simp
  have hh : (4^d+1)%25=(4^r+1)%25 := hmod.add_right 1
  have base : 2^(2*d) = 4^d := by rw [pow_mul]; norm_num
  rw [base]
  rcases hdr with h|h|h|h <;> rw [h] at hh <;> norm_num at hh <;>
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero] <;> omega

private theorem residue_prime {x : ℕ} (hx : x%3=2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ p%3=2 := by
  have aux (l : List ℕ) : l.prod%3=2 → ∃ p∈l, p%3=2 := by
    induction l with
    | nil => decide
    | cons a l ih =>
      simp only [List.prod_cons]
      intro h
      by_cases ha : a%3=2
      · exact ⟨a,List.mem_cons_self,ha⟩
      have hb : l.prod%3=2 := by
        by_contra hd
        rw [Nat.mul_mod] at h
        have ha0 : a%3=0 ∨ a%3=1 := by omega
        have hb0 : l.prod%3=0 ∨ l.prod%3=1 := by omega
        rcases ha0 with ha0|ha0 <;> rcases hb0 with hb0|hb0 <;> simp [ha0,hb0] at h
      obtain ⟨p,hin,hr⟩ := ih hb
      exact ⟨p,List.mem_cons_of_mem _ hin,hr⟩
  have hx0 : x≠0 := by omega
  obtain ⟨p,hp,hr⟩ := aux x.primeFactorsList (by rwa [Nat.prod_primeFactorsList hx0])
  exact ⟨p, Nat.prime_of_mem_primeFactorsList hp,
    (Nat.mem_primeFactorsList_iff_dvd hx0 (Nat.prime_of_mem_primeFactorsList hp)).mp hp,hr⟩

private theorem neg_one_of_divisor {r d : ℕ} (hd : r ∣ 2^(2*d)+1) :
    (2:ZMod r)^(2*d) = -1 := by
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at z
  exact eq_neg_of_add_eq_zero_left z

private theorem divisor_of_neg_one {r d : ℕ} (h : (2:ZMod r)^(2*d) = -1) :
    r ∣ 2^(2*d)+1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [h,neg_add_cancel]

theorem primitive_order_of_witness {q k x : ℕ} (hq : q.Prime) (q5 : 5<q)
    (hx : x%3=2) (hd : x ∣ (2^(2*q^k)+1)/5) :
    ∃ r j : ℕ, r.Prime ∧ 5<r ∧ r%3=2 ∧ 0<j ∧ j ≤ k ∧
       orderOf (2:ZMod r)=4*q^j ∧ 4*q^j ∣ r-1 := by
  have qodd : Odd q := hq.odd_of_ne_two (by omega)
  have qnf : ¬5∣q^k := fun h => (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hq).mp
    ((by decide : Nat.Prime 5).dvd_of_dvd_pow h) |> fun e => by omega
  obtain ⟨five,nofive⟩ := seed_five (qodd.pow) qnf
  obtain ⟨r,hr,rx,rmod⟩ := residue_prime hx
  have rshort := rx.trans hd
  have rdiv := rshort.trans (Nat.div_dvd_of_dvd five)
  have r5 : r≠5 := by rintro rfl; exact nofive rshort
  have rodd : r≠2 := by
    rintro rfl
    have h := Nat.dvd_add_iff_right (n:=1) (dvd_pow_self 2 (by positivity : 2*q^k≠0))
    exact (by decide : ¬2∣1) (h.mpr rdiv)
  have rlarge : 5<r := by have h2 := hr.two_le; omega
  let : Fact r.Prime := ⟨hr⟩
  have nonzero : (2:ZMod r) ≠ 0 := by
    have h : ¬r∣2 := fun z => by have := Nat.le_of_dvd (by decide : 0<2) z; omega
    change (↑(2:ℕ):ZMod r) ≠ 0
    exact fun z => h ((ZMod.natCast_eq_zero_iff _ _).mp z)
  have ne11 : (-1:ZMod r)≠1 := by
    intro h
    apply nonzero
    linear_combination -h
  have neg := neg_one_of_divisor rdiv
  have odp : orderOf (2:ZMod r) ∣ 4*q^k := orderOf_dvd_iff_pow_eq_one.mpr (by
    rw [show 4*q^k=(2*q^k)*2 by ring,pow_mul,neg]
    norm_num)
  have no : ¬orderOf (2:ZMod r) ∣ 2*q^k := fun h => ne11 (neg.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
  obtain ⟨j,hj,eq⟩ := full_two_part hq odp no
  have oj : 0<j := by
    by_contra! hj0
    have ej : j=0 := by omega
    have ofour : orderOf (2:ZMod r)=4 := by simpa [ej] using eq
    have fourth : (2:ZMod r)^4=1 := by rw [← ofour, pow_orderOf_eq_one]
    have h15 : r∣15 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      norm_num at fourth ⊢
      linear_combination fourth
    have d35 : r∣3*5 := h15
    rcases hr.dvd_mul.mp d35 with a|a <;>
      have := Nat.le_of_dvd (by decide) a <;> omega
  exact ⟨r,j,hr,rlarge,rmod,oj,hj,eq,eq ▸ ZMod.orderOf_dvd_card_sub_one nonzero⟩

theorem witness_of_primitive_order {r q j : ℕ} (hr : r.Prime) (hr5 : 5<r) (hr3 : r%3=2)
    (hq : q.Prime) (hq5 : 5<q) (horder : orderOf (2:ZMod r)=4*q^j) :
    r ∣ (2^(2*q^j)+1)/5 := by
  let : Fact r.Prime := ⟨hr⟩
  have epos : 0<q^j := Nat.pow_pos hq.pos
  have on : ((2:ZMod r)^(2*q^j))^2=1 := by
    rw [← pow_mul, show 2*q^j*2=4*q^j by ring, ← horder, pow_orderOf_eq_one]
  have no : (2:ZMod r)^(2*q^j)≠1 := by
    intro h
    have d := orderOf_dvd_iff_pow_eq_one.mpr h
    rw [horder] at d
    have ub := Nat.le_of_dvd (by omega : 0<2*q^j) d
    omega
  have neg : (2:ZMod r)^(2*q^j) = -1 := (sq_eq_one_iff.mp on).resolve_left no
  have rd := divisor_of_neg_one neg
  have qnf : ¬5∣q^j := fun h => (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hq).mp
    ((by decide : Nat.Prime 5).dvd_of_dvd_pow h) |> fun e => by omega
  obtain ⟨h5,_⟩ := seed_five ((hq.odd_of_ne_two (by omega)).pow) qnf
  obtain ⟨v,eq⟩ := h5
  rw [eq] at rd ⊢
  rw [Nat.mul_div_cancel_left v (by decide : 0<5)]
  exact (hr.dvd_mul.mp rd).resolve_left (fun d => by have := Nat.le_of_dvd (by decide : 0<5) d; omega)

/-- The least admissible height is the first level having a prime of order exactly four times
a positive power of the base prime in the indicated residue class. -/
theorem witness_iff_primitive_order {q k : ℕ} (hq : q.Prime) (h5 : 5<q) :
    (∃ x : ℕ, x%3=2 ∧ x∣(2^(2*q^k)+1)/5) ↔
    ∃ r j : ℕ, r.Prime ∧ 5<r ∧ r%3=2 ∧ 0<j ∧ j≤k ∧ orderOf (2:ZMod r)=4*q^j := by
  constructor
  · rintro ⟨x,hx,hd⟩
    obtain ⟨r,j,hr,h5,h3,hj,hjk,ho,_⟩ := primitive_order_of_witness hq h5 hx hd
    exact ⟨r,j,hr,h5,h3,hj,hjk,ho⟩
  · rintro ⟨r,j,hr,r5,r3,_,hjk,ho⟩
    have qodd := hq.odd_of_ne_two (by omega)
    have small := witness_of_primitive_order hr r5 r3 hq h5 ho
    have divides : 2^(2*q^j)+1 ∣ 2^(2*q^k)+1 := by
      have odd := qodd.pow (n:=k-j)
      have d := odd.nat_add_dvd_pow_add_pow (2^(2*q^j)) 1
      rw [one_pow, ← pow_mul, Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le hjk] at d
      exact d
    have hjo : ¬5∣q^j := fun h => (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hq).mp
      ((by decide : Nat.Prime 5).dvd_of_dvd_pow h) |> fun e => by omega
    have hko : ¬5∣q^k := fun h => (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hq).mp
      ((by decide : Nat.Prime 5).dvd_of_dvd_pow h) |> fun e => by omega
    obtain ⟨ds,_⟩ := seed_five (qodd.pow) hjo
    obtain ⟨dl,_⟩ := seed_five (qodd.pow) hko
    obtain ⟨a,ea⟩ := ds
    obtain ⟨b,eb⟩ := dl
    rw [ea,eb] at divides
    rw [ea,Nat.mul_div_cancel_left _ (by decide : 0<5)] at small
    refine ⟨r,r3,?_⟩
    rw [eb,Nat.mul_div_cancel_left _ (by decide : 0<5)]
    exact small.trans (Nat.dvd_of_mul_dvd_mul_left (by decide) divides)

theorem exponent_prime_avoids {q : ℕ} (hp : q.Prime) (hq : 5<q) (k : ℕ) :
    ¬ q ∣ 4^(q^k)+1 := by
  let : Fact q.Prime := ⟨hp⟩
  have frob (j : ℕ) : (4:ZMod q)^(q^j)=4 := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ,pow_mul,ih,ZMod.pow_card]
  intro d
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr d
  push_cast at z
  rw [frob] at z
  have q5 : q ∣ 5 := (ZMod.natCast_eq_zero_iff _ _).mp (by norm_num at z ⊢; exact z)
  exact (Nat.not_le_of_gt hq) (Nat.le_of_dvd (by decide) q5)

theorem primitive_layer {q : ℕ} (hp : q.Prime) (hq : 5<q) (k : ℕ) :
    let a := 4^(q^k)
    let c := (a^q+1)/(a+1)
    1<c ∧ (a+1).Coprime c ∧ c%3=1 := by
  intro a c
  have qodd := hp.odd_of_ne_two (by omega : q≠2)
  have apos : 2 ≤ a := by
    have h:=Nat.pow_le_pow_right (by decide : 0<4) (Nat.pow_pos hp.pos : 1 ≤ q^k)
    simpa [a] using (show 2 ≤ 4^1 from by decide).trans h
  have div : a+1∣a^q+1 := by simpa using qodd.nat_add_dvd_pow_add_pow a 1
  have eq : (a+1)*c=a^q+1 := Nat.mul_div_cancel' div
  have large : 1<c := by
    have h2 := Nat.pow_le_pow_right (show 0<a by omega) (show 2≤q by omega)
    have hw : a+1 < a^q+1 := by nlinarith
    by_contra! small
    have back := Nat.mul_le_mul_left (a+1) small
    rw [eq,Nat.mul_one] at back
    omega
  refine ⟨large,?_,?_⟩
  · apply Nat.coprime_of_dvd
    intro r hr ra rc
    have nr : ¬r ∣ a := fun h => hr.not_dvd_one ((Nat.dvd_add_iff_right h).mpr ra)
    have re : r≠2 := by
      rintro rfl
      exact nr ((by decide : 2∣4).trans (dvd_pow_self 4 (Nat.pow_pos hp.pos).ne'))
    let : Fact r.Prime := ⟨hr⟩
    have rq : r≠q := by rintro rfl; exact exponent_prime_avoids hr hq k ra
    have no : ¬r ∣ q := fun h => rq ((Nat.prime_dvd_prime_iff_eq hr hp).mp h)
    have lte := padicValNat.pow_add_pow (hr.odd_of_ne_two re) (y:=1) ra nr qodd
    rw [one_pow,padicValNat.eq_zero_of_not_dvd no,Nat.add_zero,←eq,
      padicValNat.mul (by omega : a+1≠0) (by omega : c≠0)] at lte
    have val := (padicValNat_dvd_iff_le (by omega : c≠0)).mp
      (show r^1∣c by simpa using rc)
    omega
  · have a3 : a≡1 [MOD 3] := by simpa only [one_pow] using
      (show 4≡1 [MOD 3] by decide).pow (q^k)
    have ap3 : a^q≡1 [MOD 3] := by simpa only [one_pow] using a3.pow q
    have s3 : (a+1)%3=2 := a3.add_right 1
    have t3 : (a^q+1)%3=2 := ap3.add_right 1
    have em := congrArg (fun x : ℕ => x%3) eq
    change ((a+1)*c)%3=(a^q+1)%3 at em
    rw [Nat.mul_mod,s3,t3] at em
    have : c%3=0 ∨ c%3=1 ∨ c%3=2 := by omega
    rcases this with h|h|h <;> simp_all

/-- Every prime of this layer first occurs at this height, and has exactly the indicated order. -/
theorem prime_in_layer {q r : ℕ} (hp : q.Prime) (hq : 5<q) (k : ℕ)
    (hr : r.Prime) (rc : r∣((4^(q^k))^q+1)/(4^(q^k)+1)) :
    orderOf (2:ZMod r)=4*q^(k+1) := by
  let a := 4^(q^k)
  let c := (a^q+1)/(a+1)
  have cp := (primitive_layer hp hq k).2.1
  have qodd := hp.odd_of_ne_two (by omega : q≠2)
  have old : ¬r∣a+1 := by
    intro d
    exact hr.not_dvd_one (cp.gcd_eq_one ▸ Nat.dvd_gcd d rc)
  have sum : a+1∣a^q+1 := by simpa using qodd.nat_add_dvd_pow_add_pow a 1
  have rd : r∣a^q+1 := rc.trans (Nat.div_dvd_of_dvd sum)
  have r2 : 2<r := by
    have h := hr.two_le
    by_contra! e
    obtain rfl : r=2 := by omega
    have two : 2∣a^q := ((by decide : 2∣4).trans (dvd_pow_self 4 (Nat.pow_pos hp.pos).ne')).trans
      (dvd_pow_self a hp.ne_zero)
    exact (by decide : ¬2∣1) ((Nat.dvd_add_iff_right two).mpr rd)
  let : Fact r.Prime := ⟨hr⟩
  have z2 : (2:ZMod r)≠0 := by
    change (↑(2:ℕ):ZMod r) ≠ 0
    intro z
    have d := (ZMod.natCast_eq_zero_iff _ _).mp z
    have := Nat.le_of_dvd (by decide : 0<2) d
    omega
  have neg1 : (-1:ZMod r)≠1 := by intro e; apply z2; linear_combination -e
  have eold : 2^(2*q^k)=a := by dsimp [a]; rw [pow_mul]; norm_num
  have enew : 2^(2*q^(k+1))=a^q := by rw [pow_succ,←Nat.mul_assoc,pow_mul,eold]
  have neg : (2:ZMod r)^(2*q^(k+1)) = -1 := by
    have d : r∣2^(2*q^(k+1))+1 := enew ▸ rd
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr d
    push_cast at z
    exact eq_neg_of_add_eq_zero_left z
  have hd : orderOf (2:ZMod r)∣4*q^(k+1) := orderOf_dvd_iff_pow_eq_one.mpr (by
    rw [show 4*q^(k+1)=(2*q^(k+1))*2 by ring,pow_mul,neg]; norm_num)
  have hn : ¬orderOf (2:ZMod r)∣2*q^(k+1) := fun e =>
    neg1 (neg.symm.trans (orderOf_dvd_iff_pow_eq_one.mp e))
  obtain ⟨j,hj,ej⟩ := full_two_part hp hd hn
  by_contra! no
  have je : j≠k+1 := by rintro rfl; exact no ej
  have part : 4*q^j∣4*q^k := Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (by omega))
  have powold := orderOf_dvd_iff_pow_eq_one.mp (ej ▸ part : orderOf (2:ZMod r)∣4*q^k)
  have sq : ((2:ZMod r)^(2*q^k))^2=1 := by rw [←pow_mul, show 2*q^k*2=4*q^k by ring,powold]
  have fail : (2:ZMod r)^(2*q^k)≠1 := by
    intro e
    rw [pow_succ,←Nat.mul_assoc,pow_mul,e,one_pow] at neg
    exact neg1 neg.symm
  have oldneg := (sq_eq_one_iff.mp sq).resolve_left fail
  apply old
  rw [←eold]
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [oldneg,neg_add_cancel]

theorem prime_at_every_height {q : ℕ} (hp : q.Prime) (hq : 5<q) (k : ℕ) :
    ∃ r : ℕ, r.Prime ∧ orderOf (2:ZMod r)=4*q^(k+1) := by
  obtain ⟨r,hr,rd⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt (primitive_layer hp hq k).1)
  exact ⟨r,hr,prime_in_layer hp hq k hr rd⟩

/-- Primality of the first possible multiplier gives a witness without a discrete-log calculation. -/
theorem unit_multiplier {q j : ℕ} (hp : q.Prime) (hq : 5<q) (hj : 0<j)
    (hmod : q^j%3=1) (hr : (4*q^j+1).Prime) :
    (4*q^j+1)%3=2 ∧ (4*q^j+1)∣(2^(2*q^j)+1)/5 := by
  let r := 4*q^j+1
  let : Fact r.Prime := ⟨hr⟩
  have qj : q≤q^j := by simpa using Nat.pow_le_pow_right hp.pos hj
  have r5 : 5<r := by dsimp [r]; omega
  have d2 : ¬r∣2 := fun h => by have := Nat.le_of_dvd (by decide : 0<2) h; omega
  have z2 : (2:ZMod r)≠0 := by
    change (↑(2:ℕ):ZMod r)≠0
    exact fun h => d2 ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have odd := (hp.odd_of_ne_two (by omega : q≠2)).pow (n:=j)
  rw [Nat.odd_iff] at odd
  have r8 : r%8=5 := by dsimp [r]; omega
  have ns : ¬IsSquare (2:ZMod r) := fun h => by
    have := (ZMod.exists_sq_eq_two_iff (by omega : r≠2)).mp h
    omega
  have euler := (ZMod.pow_div_two_eq_neg_one_or_one r z2).resolve_left
    (fun h => ns ((ZMod.euler_criterion r z2).mpr h))
  have half : r/2=2*q^j := by dsimp [r]; omega
  rw [half] at euler
  have d : r∣2^(2*q^j)+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [euler,neg_add_cancel]
  have eodd := (hp.odd_of_ne_two (by omega : q≠2)).pow (n:=j)
  have five : 5∣2^(2*q^j)+1 := by
    have h := eodd.nat_add_dvd_pow_add_pow 4 1
    simpa [pow_mul] using h
  obtain ⟨t,et⟩ := five
  rw [et] at d ⊢
  rw [Nat.mul_div_cancel_left _ (by decide : 0<5)]
  refine ⟨by omega,?_⟩
  exact (hr.dvd_mul.mp d).resolve_left (fun d => by have := Nat.le_of_dvd (by decide : 0<5) d; omega)

theorem prime_residue_of_root {p a : ℕ} (hp : p.Prime) (p3 : p≠3)
    (ha : p∣a^2+a+1) : p%3=1 := by
  let : Fact p.Prime := ⟨hp⟩
  let b : ZMod p := a
  have zero : b^2+b+1=0 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr ha
    push_cast at h
    exact h
  have b3 : b^3=1 := by linear_combination (b-1)*zero
  have b1 : b≠1 := by
    intro e
    rw [e] at zero
    have d : p∣3 := (ZMod.natCast_eq_zero_iff _ _).mp (by norm_num at zero ⊢; exact zero)
    exact p3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp d)
  have b0 : b≠0 := by rintro e; simp [e] at b3
  have h := (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_iff_pow_eq_one.mpr b3)
  have ord : orderOf b=3 := h.resolve_left (fun e => b1 (orderOf_eq_one_iff.mp e))
  have d := ZMod.orderOf_dvd_card_sub_one b0
  rw [ord,Nat.dvd_iff_mod_eq_zero] at d
  have := hp.pos
  omega

theorem prime_power_root {p : ℕ} (hp : p.Prime) (h3 : p%3=1) (k : ℕ) :
    ∃ a : ℕ, p^(k+1)∣a^2+a+1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨g,hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (ZMod.isCyclic_units_prime hp)
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at hg
  let b := (g : ZMod p).val
  have cb : b.Coprime p := ZMod.val_coe_unit_coprime g
  have bp : 0<b := by
    by_contra! hn
    have hz : b=0 := by omega
    have bz : (b:ZMod p)=0 := by simp [hz]
    change ((g:ZMod p).val:ZMod p)=0 at bz
    simp at bz
  let d := (p-1)/3
  have pp := hp.two_le
  have fd : p-1=3*d := by dsimp [d]; omega
  have div : 3 ∣ orderOf g := by rw [hg,fd]; exact dvd_mul_right ..
  have op : orderOf (g^d)=3 := by
    simpa only [hg] using (orderOf_pow_orderOf_div (orderOf_pos g).ne' div)
  let a := b^(d*p^k)
  have a0 : 0<a := Nat.pow_pos bp
  have exp : d*p^k*3=(p^(k+1)).totient := by rw [Nat.totient_prime_pow_succ hp,fd]; ring
  have root3 : a^3 ≡ 1 [MOD p^(k+1)] := by
    dsimp only [a]
    rw [← pow_mul,exp]
    exact Nat.ModEq.pow_totient (cb.pow_right _)
  have rd := (Nat.modEq_iff_dvd' (Nat.pow_pos a0 : 1≤a^3)).mp root3.symm
  have cop : p.Coprime (a-1) := hp.coprime_iff_not_dvd.mpr (by
    intro cut
    have m := (Nat.modEq_iff_dvd' (by omega : 1≤a)).mpr cut
    have am : (a:ZMod p)=1 := by
      simpa using (ZMod.natCast_eq_natCast_iff a 1 p).mpr m.symm
    have z : ((g^d)^(p^k) : (ZMod p)ˣ)=1 := by
      apply Units.ext
      dsimp [a,b] at am
      push_cast at am
      simpa [←pow_mul] using am
    have dz := orderOf_dvd_iff_pow_eq_one.mpr z
    rw [op] at dz
    have pd := Nat.prime_three.dvd_of_dvd_pow dz
    rw [Nat.dvd_iff_mod_eq_zero] at pd
    omega)
  have eq : (a-1)*(a^2+a+1)=a^3-1 := by
    have ea : a-1+1=a := by omega
    rw [←ea]
    simp only [Nat.add_sub_cancel]
    have hh : (a-1)*( (a-1+1)^2+(a-1+1)+1)+1=(a-1+1)^3 := by ring
    omega
  exact ⟨a,(cop.pow_left _).dvd_of_dvd_mul_left (eq ▸ rd)⟩

theorem root_iff_prime_residues {m : ℕ} (m0 : m≠0) (h3 : ¬3∣m) :
    (∃ a : ℕ, m∣a^2+a+1) ↔ ∀ p : ℕ, p.Prime → p∣m → p%3=1 := by
  constructor
  · rintro ⟨a,ha⟩ p hp pd
    exact prime_residue_of_root hp (by rintro rfl; exact h3 pd) (pd.trans ha)
  · have build (n : ℕ) : n≠0 → (∀ p : ℕ, p.Prime → p∣n → p%3=1) →
        ∃ a : ℕ, n∣a^2+a+1 := by
      induction n using Nat.recOnPosPrimePosCoprime with
      | zero => simp
      | one => exact fun _ _ => ⟨0,one_dvd _⟩
      | prime_pow p k hp hk =>
        intro _ all
        obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
        exact prime_power_root hp (all p hp (dvd_pow_self _ (by omega))) j
      | coprime x y _ _ co ihx ihy =>
        intro nz all
        obtain ⟨u,hu⟩ := ihx (left_ne_zero_of_mul nz) (fun p h d => all p h (d.trans (dvd_mul_right ..)))
        obtain ⟨v,hv⟩ := ihy (right_ne_zero_of_mul nz) (fun p h d => all p h (d.trans (dvd_mul_left ..)))
        obtain ⟨a,ax,ay⟩ := Nat.chineseRemainder co u v
        have modx := (((ax.pow 2).add ax).add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr hu)
        have mody := (((ay.pow 2).add ay).add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr hv)
        exact ⟨a,co.mul_dvd_of_dvd_of_dvd (Nat.modEq_zero_iff_dvd.mp modx) (Nat.modEq_zero_iff_dvd.mp mody)⟩
    exact build m m0

/-- A missing cubic root detects a bad prime even at nonsquarefree moduli. -/
theorem bad_prime_iff_no_root {m : ℕ} (m0 : m≠0) (h3 : ¬3∣m) :
    (∃ p : ℕ, p.Prime ∧ p%3=2 ∧ p∣m) ↔ ¬∃ a : ℕ, m∣a^2+a+1 := by
  rw [root_iff_prime_residues m0 h3]
  constructor
  · rintro ⟨p,hp,hmod,hd⟩ hall
    have e := hall p hp hd
    omega
  · intro none
    push Not at none
    obtain ⟨p,hp,hd,hmod⟩ := none
    refine ⟨p,hp,?_,hd⟩
    have nz : p%3≠0 := fun h => h3 ((Nat.dvd_iff_mod_eq_zero.mpr h).trans hd)
    omega

theorem witness_iff_no_cubic
    {q : ℕ} (hp : q.Prime) (hq : 5<q) (k : ℕ) :
    (∃ x : ℕ, x%3=2 ∧ x∣(2^(2*q^k)+1)/5) ↔
    ¬∃ z : ℕ, (2^(2*q^k)+1)/5∣z^2+z+1 := by
  let a := 2^(2*q^k)+1
  have odd := (hp.odd_of_ne_two (by omega : q≠2)).pow (n:=k)
  have five : 5∣a := by
    have h := odd.nat_add_dvd_pow_add_pow 4 1
    simpa [a,pow_mul] using h
  have a0 : 0<a := Nat.succ_pos _
  have co0 := (Nat.div_pos (Nat.le_of_dvd a0 five) (by decide : 0<5)).ne'
  have amod : a%3=2 := by
    have mod := (show 4≡1 [MOD 3] by decide).pow (q^k)
    rw [one_pow] at mod
    dsimp [a]
    rw [pow_mul,show 2^2=4 by decide]
    exact mod.add_right 1
  have co3 : ¬3∣a/5 := by
    intro d
    have dm := Nat.dvd_iff_mod_eq_zero.mp (d.trans (Nat.div_dvd_of_dvd five))
    omega
  rw [←bad_prime_iff_no_root co0 co3]
  constructor
  · rintro ⟨x,hx,xd⟩
    obtain ⟨r,hr,rd,r3⟩ := residue_prime hx
    exact ⟨r,hr,r3,rd.trans xd⟩
  · rintro ⟨r,_,r3,rd⟩
    exact ⟨r,r3,rd⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem coverage {q : ℕ} (lo : 1200<q) (hi : q≤5000) (hp : q.Prime) (hc : q%8=1) :
    q∈([1201,1217,1249,1289,1297,1321,1361,1409,1433,1481,1489,1553,1601,1609,1657,1697,1721,1753,1777,1801,1873,1889,1913,1993,2017,2081,2089,2113,2129,2137,2153,2161,2273,2281,2297,2377,2393,2417,2441,2473,2521,2593,2609,2617,2633,2657,2689,2713,2729,2753,2777,2801,2833,2857,2897,2953,2969,3001,3041,3049,3089,3121,3137,3169,3209,3217,3257,3313,3329,3361,3433,3449,3457,3529,3593,3617,3673,3697,3761,3769,3793,3833,3881,3889,3929,4001,4049,4057,4073,4129,4153,4177,4201,4217,4241,4273,4289,4297,4337,4409,4441,4457,4481,4513,4561,4649,4657,4673,4721,4729,4793,4801,4817,4889,4937,4969,4993] : List ℕ) := by
  let qs : List ℕ := [1201,1217,1249,1289,1297,1321,1361,1409,1433,1481,1489,1553,1601,1609,1657,1697,1721,1753,1777,1801,1873,1889,1913,1993,2017,2081,2089,2113,2129,2137,2153,2161,2273,2281,2297,2377,2393,2417,2441,2473,2521,2593,2609,2617,2633,2657,2689,2713,2729,2753,2777,2801,2833,2857,2897,2953,2969,3001,3041,3049,3089,3121,3137,3169,3209,3217,3257,3313,3329,3361,3433,3449,3457,3529,3593,3617,3673,3697,3761,3769,3793,3833,3881,3889,3929,4001,4049,4057,4073,4129,4153,4177,4201,4217,4241,4273,4289,4297,4337,4409,4441,4457,4481,4513,4561,4649,4657,4673,4721,4729,4793,4801,4817,4889,4937,4969,4993]
  have tab : (List.range 475).all (fun i =>
      let u := 1201+8*i
      decide (u∈qs) || ([3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67] : List ℕ).any
        (fun v => decide (1<v ∧ v<u ∧ v∣u))) = true := by
    dsimp only [qs]
    decide +kernel
  let i := (q-1201)/8
  have hi' : i<475 := by dsimp [i]; omega
  have eq : 1201+8*i=q := by dsimp [i]; omega
  have row := List.all_eq_true.mp tab i (List.mem_range.mpr hi')
  change (decide ((1201+8*i)∈qs) || ([3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67] : List ℕ).any
    (fun v => decide (1<v ∧ v<1201+8*i ∧ v∣1201+8*i)))=true at row
  rw [eq,Bool.or_eq_true] at row
  rcases row with good|bad
  · exact of_decide_eq_true good
  · obtain ⟨v,_,test⟩ := List.any_eq_true.mp bad
    simp only [decide_eq_true_eq] at test
    have alt := (Nat.dvd_prime hp).mp test.2.2
    omega

private theorem checked_row (q j x : ℕ) (hrem : x%3=2)
    (test : (2:ZMod (5*x))^(2*q^j)+1=0) :
    ∃ j x : ℕ, x%3=2 ∧ x∣(2^(2*q^j)+1)/5 := by
  have d : 5*x∣2^(2*q^j)+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by
    push_cast
    exact test)
  obtain ⟨u,hu⟩ := d
  refine ⟨j,x,hrem,u,?_⟩
  rw [hu,Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0<5)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem through_five_thousand {q : ℕ} (hp : q.Prime) (lo : 1200<q) (hi : q≤5000)
    (rem : q%8=1) : ∃ j x : ℕ, x%3=2 ∧ x∣(2^(2*q^j)+1)/5 := by
  have mem := coverage lo hi hp rem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked_row 1201 1 2786321 (by decide) (by
      change (2:ZMod 13931605)^2402+1=0
      reduce_mod_char)
  · exact checked_row 1217 8 3657111639579755860674663161 (by decide) (by
      change (2:ZMod 18285558197898779303373315805)^9623977998894094370196482+1=0
      reduce_mod_char)
  · exact checked_row 1249 1 529577 (by decide) (by
      change (2:ZMod 2647885)^2498+1=0
      reduce_mod_char)
  · exact checked_row 1289 1 10313 (by decide) (by
      change (2:ZMod 51565)^2578+1=0
      reduce_mod_char)
  · exact checked_row 1297 1 5189 (by decide) (by
      change (2:ZMod 25945)^2594+1=0
      reduce_mod_char)
  · exact checked_row 1321 2 153563609 (by decide) (by
      change (2:ZMod 767818045)^3490082+1=0
      reduce_mod_char)
  · exact checked_row 1361 1 157877 (by decide) (by
      change (2:ZMod 789385)^2722+1=0
      reduce_mod_char)
  · exact checked_row 1409 1 11273 (by decide) (by
      change (2:ZMod 56365)^2818+1=0
      reduce_mod_char)
  · exact checked_row 1433 15 11980106867138664878526322256734923709112120152205273 (by decide) (by
      change (2:ZMod 59900534335693324392631611283674618545560600761026365)^441288745658562873085543032884003378116698104914+1=0
      reduce_mod_char)
  · exact checked_row 1481 1 3424073 (by decide) (by
      change (2:ZMod 17120365)^2962+1=0
      reduce_mod_char)
  · exact checked_row 1489 1 59561 (by decide) (by
      change (2:ZMod 297805)^2978+1=0
      reduce_mod_char)
  · exact checked_row 1553 2 9647237 (by decide) (by
      change (2:ZMod 48236185)^4823618+1=0
      reduce_mod_char)
  · exact checked_row 1601 1 12809 (by decide) (by
      change (2:ZMod 64045)^3202+1=0
      reduce_mod_char)
  · exact checked_row 1609 1 5702297 (by decide) (by
      change (2:ZMod 28511485)^3218+1=0
      reduce_mod_char)
  · exact checked_row 1657 1 26513 (by decide) (by
      change (2:ZMod 132565)^3314+1=0
      reduce_mod_char)
  · exact checked_row 1697 1 13577 (by decide) (by
      change (2:ZMod 67885)^3394+1=0
      reduce_mod_char)
  · exact checked_row 1721 1 96377 (by decide) (by
      change (2:ZMod 481885)^3442+1=0
      reduce_mod_char)
  · exact checked_row 1753 1 7013 (by decide) (by
      change (2:ZMod 35065)^3506+1=0
      reduce_mod_char)
  · exact checked_row 1777 1 7109 (by decide) (by
      change (2:ZMod 35545)^3554+1=0
      reduce_mod_char)
  · exact checked_row 1801 3 233669016041 (by decide) (by
      change (2:ZMod 1168345080205)^11683450802+1=0
      reduce_mod_char)
  · exact checked_row 1873 2 14032517 (by decide) (by
      change (2:ZMod 70162585)^7016258+1=0
      reduce_mod_char)
  · exact checked_row 1889 2 3097302629 (by decide) (by
      change (2:ZMod 15486513145)^7136642+1=0
      reduce_mod_char)
  · exact checked_row 1913 2 14638277 (by decide) (by
      change (2:ZMod 73191385)^7319138+1=0
      reduce_mod_char)
  · exact checked_row 1993 1 1299437 (by decide) (by
      change (2:ZMod 6497185)^3986+1=0
      reduce_mod_char)
  · exact checked_row 2017 1 8069 (by decide) (by
      change (2:ZMod 40345)^4034+1=0
      reduce_mod_char)
  · exact checked_row 2081 1 41621 (by decide) (by
      change (2:ZMod 208105)^4162+1=0
      reduce_mod_char)
  · exact checked_row 2089 1 83561 (by decide) (by
      change (2:ZMod 417805)^4178+1=0
      reduce_mod_char)
  · exact checked_row 2113 2 17859077 (by decide) (by
      change (2:ZMod 89295385)^8929538+1=0
      reduce_mod_char)
  · exact checked_row 2129 5 349919620094893193 (by decide) (by
      change (2:ZMod 1749598100474465965)^87479905023723298+1=0
      reduce_mod_char)
  · exact checked_row 2137 1 1162529 (by decide) (by
      change (2:ZMod 5812645)^4274+1=0
      reduce_mod_char)
  · exact checked_row 2153 6 2788831083309200242013 (by decide) (by
      change (2:ZMod 13944155416546001210065)^199202220236371445858+1=0
      reduce_mod_char)
  · exact checked_row 2161 2 5006155313 (by decide) (by
      change (2:ZMod 25030776565)^9339842+1=0
      reduce_mod_char)
  · exact checked_row 2273 2 7872446898461 (by decide) (by
      change (2:ZMod 39362234492305)^10333058+1=0
      reduce_mod_char)
  · exact checked_row 2281 2 1019780357 (by decide) (by
      change (2:ZMod 5098901785)^10405922+1=0
      reduce_mod_char)
  · exact checked_row 2297 58 46061816933227693313095814717483764230801396774852025820766963206552429554760774048344217647379874206333978915986700517903526767796976386267258449377967423634426153534399570259442158894499350813429 (by decide) (by
      change (2:ZMod 230309084666138466565479073587418821154006983874260129103834816032762147773803870241721088236899371031669894579933502589517633838984881931336292246889837118172130767671997851297210794472496754067145)^1771608343585680512042146719903221701184669106725077916183344738713554982875414386474777601822302854089768419845642327611674106453729861010279171129921823985939467443630752702286236880557667338978+1=0
      reduce_mod_char)
  · exact checked_row 2377 1 237701 (by decide) (by
      change (2:ZMod 1188505)^4754+1=0
      reduce_mod_char)
  · exact checked_row 2393 2 22905797 (by decide) (by
      change (2:ZMod 114528985)^11452898+1=0
      reduce_mod_char)
  · exact checked_row 2417 1 48341 (by decide) (by
      change (2:ZMod 241705)^4834+1=0
      reduce_mod_char)
  · exact checked_row 2441 3 290893042421 (by decide) (by
      change (2:ZMod 1454465212105)^29089304242+1=0
      reduce_mod_char)
  · exact checked_row 2473 2 8244002693 (by decide) (by
      change (2:ZMod 41220013465)^12231458+1=0
      reduce_mod_char)
  · exact checked_row 2521 4 4039163030448101 (by decide) (by
      change (2:ZMod 20195815152240505)^80783260608962+1=0
      reduce_mod_char)
  · exact checked_row 2593 2 2205356873 (by decide) (by
      change (2:ZMod 11026784365)^13447298+1=0
      reduce_mod_char)
  · exact checked_row 2609 1 52181 (by decide) (by
      change (2:ZMod 260905)^5218+1=0
      reduce_mod_char)
  · exact checked_row 2617 1 73277 (by decide) (by
      change (2:ZMod 366385)^5234+1=0
      reduce_mod_char)
  · exact checked_row 2633 11 70669735272858624921391920360067809131693 (by decide) (by
      change (2:ZMod 353348676364293124606959601800339045658465)^84331426339926760049393699713684736434+1=0
      reduce_mod_char)
  · exact checked_row 2657 2 28238597 (by decide) (by
      change (2:ZMod 141192985)^14119298+1=0
      reduce_mod_char)
  · exact checked_row 2689 6 1571159776784818852320317 (by decide) (by
      change (2:ZMod 7855798883924094261601585)^756092289116852190722+1=0
      reduce_mod_char)
  · exact checked_row 2713 1 10853 (by decide) (by
      change (2:ZMod 54265)^5426+1=0
      reduce_mod_char)
  · exact checked_row 2729 1 54581 (by decide) (by
      change (2:ZMod 272905)^5458+1=0
      reduce_mod_char)
  · exact checked_row 2753 2 30316037 (by decide) (by
      change (2:ZMod 151580185)^15158018+1=0
      reduce_mod_char)
  · exact checked_row 2777 1 2288249 (by decide) (by
      change (2:ZMod 11441245)^5554+1=0
      reduce_mod_char)
  · exact checked_row 2801 1 22409 (by decide) (by
      change (2:ZMod 112045)^5602+1=0
      reduce_mod_char)
  · exact checked_row 2833 1 45329 (by decide) (by
      change (2:ZMod 226645)^5666+1=0
      reduce_mod_char)
  · exact checked_row 2857 1 1279937 (by decide) (by
      change (2:ZMod 6399685)^5714+1=0
      reduce_mod_char)
  · exact checked_row 2897 5 48156451652751924653 (by decide) (by
      change (2:ZMod 240782258263759623265)^408105522480948514+1=0
      reduce_mod_char)
  · exact checked_row 2953 1 11813 (by decide) (by
      change (2:ZMod 59065)^5906+1=0
      reduce_mod_char)
  · exact checked_row 2969 1 23753 (by decide) (by
      change (2:ZMod 118765)^5938+1=0
      reduce_mod_char)
  · exact checked_row 3001 1 48017 (by decide) (by
      change (2:ZMod 240085)^6002+1=0
      reduce_mod_char)
  · exact checked_row 3041 4 142988777683616393 (by decide) (by
      change (2:ZMod 714943888418081965)^171039207755522+1=0
      reduce_mod_char)
  · exact checked_row 3049 1 12197 (by decide) (by
      change (2:ZMod 60985)^6098+1=0
      reduce_mod_char)
  · exact checked_row 3089 11 15354411221222354438776623661734242262048761 (by decide) (by
      change (2:ZMod 76772056106111772193883118308671211310243805)^488682725054817136816569817369008346978+1=0
      reduce_mod_char)
  · exact checked_row 3121 1 162293 (by decide) (by
      change (2:ZMod 811465)^6242+1=0
      reduce_mod_char)
  · exact checked_row 3137 1 25097 (by decide) (by
      change (2:ZMod 125485)^6274+1=0
      reduce_mod_char)
  · exact checked_row 3169 1 126761 (by decide) (by
      change (2:ZMod 633805)^6338+1=0
      reduce_mod_char)
  · exact checked_row 3209 2 18206300009 (by decide) (by
      change (2:ZMod 91031500045)^20595362+1=0
      reduce_mod_char)
  · exact checked_row 3217 2 41396357 (by decide) (by
      change (2:ZMod 206981785)^20698178+1=0
      reduce_mod_char)
  · exact checked_row 3257 2 42432197 (by decide) (by
      change (2:ZMod 212160985)^21216098+1=0
      reduce_mod_char)
  · exact checked_row 3313 1 6692261 (by decide) (by
      change (2:ZMod 33461305)^6626+1=0
      reduce_mod_char)
  · exact checked_row 3329 2 6294712889 (by decide) (by
      change (2:ZMod 31473564445)^22164482+1=0
      reduce_mod_char)
  · exact checked_row 3361 52 466249865751550044398947543561619383822971855826172671352909803698365353140116968554843190483200694695958327708381614140792302817070399029896347971483449339703220478216878745583397726917 (by decide) (by
      change (2:ZMod 2331249328757750221994737717808096919114859279130863356764549018491826765700584842774215952416003473479791638541908070703961514085351995149481739857417246698516102391084393727916988634585)^4757651691342347391825995342465503916560937304348700728090916364269034215715479270967787657991843823428146201105934838171350028745616316631595387464116829996971637532825293322279568642+1=0
      reduce_mod_char)
  · exact checked_row 3433 2 47141957 (by decide) (by
      change (2:ZMod 235709785)^23570978+1=0
      reduce_mod_char)
  · exact checked_row 3449 4 10754404559491277 (by decide) (by
      change (2:ZMod 53772022797456385)^283010646302402+1=0
      reduce_mod_char)
  · exact checked_row 3457 1 13829 (by decide) (by
      change (2:ZMod 69145)^6914+1=0
      reduce_mod_char)
  · exact checked_row 3529 1 183509 (by decide) (by
      change (2:ZMod 917545)^7058+1=0
      reduce_mod_char)
  · exact checked_row 3593 1 71861 (by decide) (by
      change (2:ZMod 359305)^7186+1=0
      reduce_mod_char)
  · exact checked_row 3617 2 2250222509 (by decide) (by
      change (2:ZMod 11251112545)^26165378+1=0
      reduce_mod_char)
  · exact checked_row 3673 5 2674019888338438373 (by decide) (by
      change (2:ZMod 13370099441692191865)^1337009944169219186+1=0
      reduce_mod_char)
  · exact checked_row 3697 10 362500072705298946294745401610436917241 (by decide) (by
      change (2:ZMod 1812500363526494731473727008052184586205)^953947559750786700775645793711676098+1=0
      reduce_mod_char)
  · exact checked_row 3761 22 11775463847006185462704845590179539312515085215631174963858466070276515239778801317 (by decide) (by
      change (2:ZMod 58877319235030927313524227950897696562575426078155874819292330351382576198894006585)^9072006045459310834133163012464976357869865343321398277240728867701475531416642+1=0
      reduce_mod_char)
  · exact checked_row 3769 1 15077 (by decide) (by
      change (2:ZMod 75385)^7538+1=0
      reduce_mod_char)
  · exact checked_row 3793 1 15173 (by decide) (by
      change (2:ZMod 75865)^7586+1=0
      reduce_mod_char)
  · exact checked_row 3833 1 20360897 (by decide) (by
      change (2:ZMod 101804485)^7666+1=0
      reduce_mod_char)
  · exact checked_row 3881 1 124193 (by decide) (by
      change (2:ZMod 620965)^7762+1=0
      reduce_mod_char)
  · exact checked_row 3889 1 108893 (by decide) (by
      change (2:ZMod 544465)^7778+1=0
      reduce_mod_char)
  · exact checked_row 3929 1 181079753 (by decide) (by
      change (2:ZMod 905398765)^7858+1=0
      reduce_mod_char)
  · exact checked_row 4001 1 4113029 (by decide) (by
      change (2:ZMod 20565145)^8002+1=0
      reduce_mod_char)
  · exact checked_row 4049 6 123379978989833643369629 (by decide) (by
      change (2:ZMod 616899894949168216848145)^8812855642130974526402+1=0
      reduce_mod_char)
  · exact checked_row 4057 1 16229 (by decide) (by
      change (2:ZMod 81145)^8114+1=0
      reduce_mod_char)
  · exact checked_row 4073 3 194326537260893 (by decide) (by
      change (2:ZMod 971632686304465)^135136674034+1=0
      reduce_mod_char)
  · exact checked_row 4129 7 81841611349059695690716037 (by decide) (by
      change (2:ZMod 409208056745298478453580185)^40920805674529847845358018+1=0
      reduce_mod_char)
  · exact checked_row 4153 3 2865139583081 (by decide) (by
      change (2:ZMod 14325697915405)^143256979154+1=0
      reduce_mod_char)
  · exact checked_row 4177 6 594846450231707608736369 (by decide) (by
      change (2:ZMod 2974232251158538043681845)^10622258039851921584578+1=0
      reduce_mod_char)
  · exact checked_row 4201 1 4100177 (by decide) (by
      change (2:ZMod 20500885)^8402+1=0
      reduce_mod_char)
  · exact checked_row 4217 1 2563937 (by decide) (by
      change (2:ZMod 12819685)^8434+1=0
      reduce_mod_char)
  · exact checked_row 4241 2 503610269 (by decide) (by
      change (2:ZMod 2518051345)^35972162+1=0
      reduce_mod_char)
  · exact checked_row 4273 1 17093 (by decide) (by
      change (2:ZMod 85465)^8546+1=0
      reduce_mod_char)
  · exact checked_row 4289 1 3997349 (by decide) (by
      change (2:ZMod 19986745)^8578+1=0
      reduce_mod_char)
  · exact checked_row 4297 1 17189 (by decide) (by
      change (2:ZMod 85945)^8594+1=0
      reduce_mod_char)
  · exact checked_row 4337 1 242873 (by decide) (by
      change (2:ZMod 1214365)^8674+1=0
      reduce_mod_char)
  · exact checked_row 4409 1 2151593 (by decide) (by
      change (2:ZMod 10757965)^8818+1=0
      reduce_mod_char)
  · exact checked_row 4441 1 2071371221 (by decide) (by
      change (2:ZMod 10356856105)^8882+1=0
      reduce_mod_char)
  · exact checked_row 4457 11 7224374681526748129532279565845392414863533 (by decide) (by
      change (2:ZMod 36121873407633740647661397829226962074317665)^27573949166132626448596486892539665705586+1=0
      reduce_mod_char)
  · exact checked_row 4481 9 661394141559952810930655073092150669 (by decide) (by
      change (2:ZMod 3306970707799764054653275365460753345)^1456815289779631742138006768925442+1=0
      reduce_mod_char)
  · exact checked_row 4513 3 367668134789 (by decide) (by
      change (2:ZMod 1838340673945)^183834067394+1=0
      reduce_mod_char)
  · exact checked_row 4561 11 483456511069285224966884510466514317104684489 (by decide) (by
      change (2:ZMod 2417282555346426124834422552332571585523422445)^35537820572573156789685718205418576676322+1=0
      reduce_mod_char)
  · exact checked_row 4649 42 6330276010863725933144471341092905934637926109324461352875739901535298532638584458660175620278753748288273294199382733511085262787231677106784839563492102993 (by decide) (by
      change (2:ZMod 31651380054318629665722356705464529673189630546622306764378699507676492663192922293300878101393768741441366470996913667555426313936158385533924197817460514965)^21386067604269344368731322098286844373776777396366423489445067234916549096751974522500593311752546446919842210133049775375288049956863774009408241768554402+1=0
      reduce_mod_char)
  · exact checked_row 4657 2 86750597 (by decide) (by
      change (2:ZMod 433752985)^43375298+1=0
      reduce_mod_char)
  · exact checked_row 4673 4 13351841108229149 (by decide) (by
      change (2:ZMod 66759205541145745)^953702936302082+1=0
      reduce_mod_char)
  · exact checked_row 4721 4 1206103795439430269 (by decide) (by
      change (2:ZMod 6030518977197151345)^993495712882562+1=0
      reduce_mod_char)
  · exact checked_row 4729 1 18917 (by decide) (by
      change (2:ZMod 94585)^9458+1=0
      reduce_mod_char)
  · exact checked_row 4793 7 3254168448374299835304959993 (by decide) (by
      change (2:ZMod 16270842241871499176524799965)^116220301727653565546605714+1=0
      reduce_mod_char)
  · exact checked_row 4801 1 5377121 (by decide) (by
      change (2:ZMod 26885605)^9602+1=0
      reduce_mod_char)
  · exact checked_row 4817 1 1483637 (by decide) (by
      change (2:ZMod 7418185)^9634+1=0
      reduce_mod_char)
  · exact checked_row 4889 1 1799153 (by decide) (by
      change (2:ZMod 8995765)^9778+1=0
      reduce_mod_char)
  · exact checked_row 4937 1 631937 (by decide) (by
      change (2:ZMod 3159685)^9874+1=0
      reduce_mod_char)
  · exact checked_row 4969 1 496901 (by decide) (by
      change (2:ZMod 2484505)^9938+1=0
      reduce_mod_char)
  · exact checked_row 4993 1 19973 (by decide) (by
      change (2:ZMod 99865)^9986+1=0
      reduce_mod_char)

private theorem parity_pow {q : ℕ} (hq : q%3=2) (j : ℕ) :
    q^j%3=if j%2=0 then 1 else 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,Nat.mul_mod,ih,hq]
    by_cases h : j%2=0
    · have : (j+1)%2≠0 := by omega
      simp [h,this]
    · have : (j+1)%2=0 := by omega
      simp [h,this]

private theorem one_pow_mod {q : ℕ} (hq : q%3=1) (j : ℕ) : q^j%3=1 := by
  have h : q≡1 [MOD 3] := hq
  change q^j ≡ 1 [MOD 3]
  simpa only [one_pow] using h.pow j

/-- The exponent has constant residue one modulo three in the first class. -/
def H1 : Prop := ∀ q : ℕ, q.Prime → 5000 < q → q%24=1 →
  (∀ j : ℕ, 0 < j → ¬(4*q^j+1).Prime) →
  ∃ j t : ℕ, 0 < j ∧ 0 < t ∧
    let r := 4*(3*t+1)*q^j+1
    r.Prime ∧ orderOf (2:ZMod r)=4*q^j

/-- In the second class an odd height requires a multiplier two modulo three,
while an even height requires one modulo three. -/
def H2 : Prop := ∀ q : ℕ, q.Prime → 5000 < q → q%24=17 →
  (∀ j : ℕ, 0 < j → ¬(4*q^(2*j)+1).Prime) →
  ∃ j t : ℕ, 0 < j ∧
    let m := 3*t+(if j%2=0 then 1 else 2)
    let r := 4*m*q^j+1
    1 < m ∧ r.Prime ∧ orderOf (2:ZMod r)=4*q^j

/-- Reduction to the least nontrivial multipliers after the Euler candidates have been removed. -/
theorem cases_to_target
    (small : ∀ q : ℕ, q.Prime → 1200 < q → q≤5000 → q%8=1 →
      ∃ j x : ℕ, x%3=2 ∧ x∣(2^(2*q^j)+1)/5)
    (h1 : H1) (h2 : H2) :
    ∀ q : ℕ, q.Prime → 1200 < q → q%8=1 → ∃ j x : ℕ, x%3=2 ∧ x∣(2^(2*q^j)+1)/5 := by
  intro q hp lo rem
  by_cases hi : q≤5000
  · exact small q hp lo hi rem
  have q5 : 5 < q := by omega
  have nv : q%3≠0 := by
    intro e
    have h := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_iff_mod_eq_zero.mpr e)
    omega
  by_cases c : q%24=1
  · have qm : q%3=1 := by omega
    by_cases all : ∀ j : ℕ, 0 < j → ¬(4*q^j+1).Prime
    · obtain ⟨j,t,hj,ht,hr,ho⟩ := h1 q hp (by omega) c all
      let r := 4*(3*t+1)*q^j+1
      have r5 : 5 < r := by
        have qj : q≤q^j := by simpa using Nat.pow_le_pow_right hp.pos hj
        dsimp [r]
        have ab := Nat.mul_le_mul_right (q^j) (by omega : 4≤4*(3*t+1))
        omega
      have r3 : r%3=2 := by
        dsimp [r]
        rw [Nat.add_mod,Nat.mul_mod,one_pow_mod qm j,Nat.mul_mod]
        omega
      exact ⟨j,r,r3,witness_of_primitive_order hr r5 r3 hp q5 ho⟩
    · push Not at all
      obtain ⟨j,hj,hr⟩ := all
      exact ⟨j,4*q^j+1,unit_multiplier hp q5 hj (one_pow_mod qm j) hr⟩
  · have cr : q%24=17 := by omega
    have qm : q%3=2 := by omega
    by_cases all : ∀ j : ℕ, 0 < j → ¬(4*q^(2*j)+1).Prime
    · obtain ⟨j,t,hj,hw,hr,ho⟩ := h2 q hp (by omega) cr all
      let m := 3*t+(if j%2=0 then 1 else 2)
      let r := 4*m*q^j+1
      have mw : 1 < m := hw
      have r5 : 5 < r := by
        have qj : q≤q^j := by simpa using Nat.pow_le_pow_right hp.pos hj
        have ab := Nat.mul_le_mul_right (q^j) (by omega : 4≤4*m)
        dsimp [r]
        omega
      have r3 : r%3=2 := by
        dsimp [r,m]
        rw [Nat.add_mod,Nat.mul_mod,parity_pow qm j,Nat.mul_mod]
        by_cases parity : j%2=0 <;> simp [parity,Nat.add_mod,Nat.mul_mod]
      exact ⟨j,r,r3,witness_of_primitive_order hr r5 r3 hp q5 ho⟩
    · push Not at all
      obtain ⟨j,hj,hr⟩ := all
      have hqj : q^(2*j)%3=1 := by simp [parity_pow qm]
      exact ⟨2*j,4*q^(2*j)+1,unit_multiplier hp q5 (by omega) hqj hr⟩

/-- Both residual cases are necessary as well as jointly sufficient. -/
theorem target_to_cases
    (target : ∀ q : ℕ, q.Prime → 1200 < q → q%8=1 →
      ∃ j x : ℕ, x%3=2 ∧ x∣(2^(2*q^j)+1)/5) : H1 ∧ H2 := by
  have shape {q : ℕ} (hp : q.Prime) (lo : 5000 < q) (h8 : q%8=1) :
      ∃ j m r : ℕ, 0 < j ∧ r.Prime ∧ 5 < r ∧ r%3=2 ∧ orderOf (2:ZMod r)=4*q^j ∧ r=4*m*q^j+1 := by
    obtain ⟨k,x,hx,xd⟩ := target q hp (by omega) h8
    obtain ⟨r,j,hr,r5,r3,hj,_,ho,hd⟩ := primitive_order_of_witness hp (by omega) hx xd
    obtain ⟨m,em⟩ := hd
    have e : 4*q^j*m=4*m*q^j := by ring
    exact ⟨j,m,r,hj,hr,r5,r3,ho,by omega⟩
  constructor
  · intro q hp lo hc nobase
    obtain ⟨j,m,r,hj,hr,r5,r3,ho,rm⟩ := shape hp lo (by omega)
    have qm : q%3=1 := by omega
    have dm : m%3=1 := by
      rw [rm,Nat.add_mod,Nat.mul_mod,one_pow_mod qm j,Nat.mul_mod] at r3
      omega
    have pos : 0 < m/3 := by
      by_contra! e
      have m1 : m=1 := by omega
      apply nobase j hj
      simpa [rm,m1] using hr
    have mb : 3*(m/3)+1=m := by omega
    refine ⟨j,m/3,hj,pos,?_⟩
    rw [mb,←rm]
    exact ⟨hr,ho⟩
  · intro q hp lo hc nobase
    obtain ⟨j,m,r,hj,hr,r5,r3,ho,rm⟩ := shape hp lo (by omega)
    have qm : q%3=2 := by omega
    have dm : m%3=if j%2=0 then 1 else 2 := by
      rw [rm,Nat.add_mod,Nat.mul_mod,parity_pow qm j,Nat.mul_mod] at r3
      by_cases e : j%2=0 <;> simp only [e,if_true,if_false] at * <;> omega
    have pos : 1 < m := by
      by_contra! sm
      by_cases parity : j%2=0
      · have one : m=1 := by rw [if_pos parity] at dm; omega
        have je : 2*(j/2)=j := by omega
        apply nobase (j/2) (by omega)
        rw [je]
        simpa [rm,one] using hr
      · rw [if_neg parity] at dm
        omega
    have mb : 3*(m/3)+(if j%2=0 then 1 else 2)=m := by omega
    refine ⟨j,m/3,hj,?_⟩
    rw [mb]
    change 1 < m ∧ (4*m*q^j+1).Prime ∧ orderOf (2:ZMod (4*m*q^j+1))=4*q^j
    rw [←rm]
    exact ⟨pos,hr,ho⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H1 :=
  cases_to_target (fun _ hp lo hi rem => through_five_thousand hp lo hi rem)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1
