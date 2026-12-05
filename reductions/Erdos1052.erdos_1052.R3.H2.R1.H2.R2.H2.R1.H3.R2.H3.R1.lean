import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1_H3_R2

-- Credit: @UlteriorAI

/-!
Write the binary exponent as 2b with b odd. For every prime power d ≥ 7
dividing b, each of the two coprime factors of 4^d + 1 supplies a prime
of exact base-two order 4d. This holds with arbitrary prime multiplicities.
For d = p*u, u a power of p, lifting the exponent shows that the part of
either factor supported on 4^u + 1 divides p*(4^u + 1). Each factor exceeds
that bound. The component sums of the two new primes then give a joint
divisibility condition in the odd cofactor of the unitary perfect number.

For an odd prime p, let D(p,k) be the product of q−1 over the distinct
prime divisors q of 4^(p^k)+1. The pairs at levels j = 2 through k give
16^(k−1) * p^(k(k+1)−2) ∣ D(p,k). H1 asks for a uniform bound on prime
indices with paired divisors in n. H2 asks for an upper bound C(p)*k
on the p-adic valuation of D(p,k) at towers occurring in n. Comparing
the two estimates bounds k. Both hypotheses remain open.

The Aurifeuillean product and coprimality proofs are from @IBaklanov and
@yuka30240. The exact-order argument adapts AurifPrimitive.layer_order from
@AlfredMelson’s PR 47102, which credits @Progren for the factor argument.
See also A. Schinzel, “On primitive prime factors of aⁿ − bⁿ” (1962), for the
classical primitive-divisor setting (DOI 10.1017/S0305004100040561).
The valuation argument uses mathlib's padicValNat.pow_add_pow.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1_H3_R2_H3_R1

private theorem halves_prod {d : ℕ} (hd : Odd d) :
    (2^d+1-2^((d+1)/2))*(2^d+1+2^((d+1)/2)) = 2^(2*d)+1 := by
  let x := (2:ℕ)^d
  let w := (2:ℕ)^((d+1)/2)
  have pos := hd.pos
  have od := Nat.odd_iff.mp hd
  have le : w ≤ x+1 := (Nat.pow_le_pow_right (by decide) (by omega : (d+1)/2 ≤ d)).trans (Nat.le_succ _)
  have sq : w^2=2*x := by
    change ((2:ℕ)^((d+1)/2))^2=2*2^d
    rw [←pow_mul,show ((d+1)/2)*2=d+1 by omega,pow_succ,Nat.mul_comm]
  have eq := congrArg (fun v : ℕ => v*(x+1+w)) (Nat.sub_add_cancel le)
  have h : (x+1-w)*(x+1+w)=x^2+1 := by nlinarith only [eq,sq]
  change (x+1-w)*(x+1+w)=2^(2*d)+1
  simpa only [x,←pow_mul,Nat.mul_comm d 2] using h

/-- The two Aurifeuillean factors for an odd exponent are coprime. -/
private theorem coprime_halves {m : ℕ} (hm : Odd m) :
    Nat.Coprime (2^m+1-2^((m+1)/2)) (2^m+1+2^((m+1)/2)) := by
  let w := 2^((m+1)/2)
  have mp := hm.pos
  have hle : w ≤ 2^m+1 :=
    (Nat.pow_le_pow_right (by decide) (by omega : (m+1)/2 ≤ m)).trans (Nat.le_succ _)
  have evenX : 2 ∣ 2^m := dvd_pow_self 2 (by omega)
  have evenW : 2 ∣ w := dvd_pow_self 2 (by omega)
  apply Nat.coprime_of_dvd
  intro r hr hleft hright
  have sum : (2^m+1-w) + (w+w) = 2^m+1+w := by omega
  have rd : r ∣ w+w := (Nat.dvd_add_iff_right hleft).mpr (sum ▸ hright)
  have two : r = 2 := by
    rw [← two_mul] at rd
    rcases hr.dvd_mul.mp rd with h | h
    · exact (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h
    · exact (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h)
  subst r
  change 2 ∣ 2^m+1+w at hright
  omega

private theorem layer_order {p j r : ℕ} (hp : p.Prime) (hr : r.Prime) (hr2 : r ≠ 2)
    (hnew : r ∣ 2^(2*(p^j*p))+1) (hold : ¬r ∣ 2^(2*(p^j))+1) :
    orderOf (2 : ZMod r) = 4*p^(j+1) := by
  let : Fact r.Prime := ⟨hr⟩
  have htwo : (2 : ZMod r) ≠ 0 := by
    change ((2 : ℕ) : ZMod r) ≠ 0
    intro h
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 r).mp h))
  have hneg_ne : (-1 : ZMod r) ≠ 1 := fun h => htwo (by linear_combination -h)
  have hnewZ : (2 : ZMod r)^(2*(p^j*p)) = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ r).mpr hnew
    push_cast at h
    exact eq_neg_of_add_eq_zero_left h
  have holdZ : (2 : ZMod r)^(2*p^j) ≠ -1 := by
    intro h
    apply hold
    apply (ZMod.natCast_eq_zero_iff _ r).mp
    push_cast
    rw [h]; simp
  let d := p^(j+1)
  have hneg : ((2 : ZMod r)^d)^2 = -1 := by rw [←pow_mul,mul_comm d,show d=p^j*p from pow_succ ..]; exact hnewZ
  have hpow : ((2 : ZMod r)^d)^4 = 1 := by rw [show 4=2*2 by decide,pow_mul,hneg]; norm_num
  have h4 : orderOf ((2 : ZMod r)^d)=4 := by
    apply orderOf_eq_prime_pow (p:=2) (n:=1)
    · change ¬ ((2 : ZMod r)^d)^2=1
      rw [hneg]; exact hneg_ne
    · exact hpow
  have hd4 : 4 ∣ orderOf (2 : ZMod r) := h4 ▸ orderOf_pow_dvd (x:=(2 : ZMod r)) d
  obtain ⟨t,ht⟩ := hd4
  have ht' : t ∣ d := by
    apply (mul_dvd_mul_iff_left (by decide : (4 : ℕ) ≠ 0)).mp
    rw [←ht,orderOf_dvd_iff_pow_eq_one,mul_comm 4,pow_mul]
    exact hpow
  have htold : ¬ t ∣ p^j := by
    intro hdiv
    have ho : orderOf (2 : ZMod r) ∣ 4*p^j := ht ▸ Nat.mul_dvd_mul_left 4 hdiv
    have hsq : ((2 : ZMod r)^(2*p^j))^2=1 := by
      rw [←pow_mul,show 2*p^j*2=4*p^j by ring]
      exact orderOf_dvd_iff_pow_eq_one.mp ho
    rcases sq_eq_one_iff.mp hsq with h1 | hm
    · rw [←mul_assoc,pow_mul,h1,one_pow] at hnewZ
      exact hneg_ne hnewZ.symm
    · exact holdZ hm
  rw [ht,Nat.eq_prime_pow_of_dvd_least_prime_pow hp htold ht']

/-- The strict inequality propagates upwards in both the base prime and the preceding index. -/
private theorem grow_layer {p₀ u₀ p u : ℕ} (hp₀ : 2 ≤ p₀) (hu₀ : 1 ≤ u₀)
    (initial : 2*p₀*(4^u₀+1) < 2^(p₀*u₀)) (hp : p₀ ≤ p) (hu : u₀ ≤ u) :
    2*p*(4^u+1) < 2^(p*u) := by
  have atBase : 2*p*(4^u₀+1) < 2^(p*u₀) := by
    induction p, hp using Nat.le_induction with
    | base => exact initial
    | succ p hp ih =>
      have htwo : 2 ≤ 2^u₀ := by simpa using Nat.pow_le_pow_right (n := 2) (by decide) hu₀
      rw [show (p+1)*u₀ = p*u₀+u₀ by ring, pow_add]
      calc
        2*(p+1)*(4^u₀+1) ≤ 2*(2*p*(4^u₀+1)) := by
          calc
            _ ≤ (2*(2*p))*(4^u₀+1) := Nat.mul_le_mul_right _ (by omega)
            _ = _ := by ring
        _ < 2 * 2^(p*u₀) := by omega
        _ ≤ 2^(p*u₀) * 2^u₀ := by simpa [mul_comm] using Nat.mul_le_mul_left (2^(p*u₀)) htwo
  induction u, hu using Nat.le_induction with
  | base => exact atBase
  | succ u _ ih =>
    have hfour : 4 ≤ 2^p := by
      simpa using Nat.pow_le_pow_right (n := 2) (by decide) (hp₀.trans hp)
    rw [show p*(u+1) = p*u+p by ring, pow_add (2:ℕ) (p*u) p, pow_succ (4:ℕ) u]
    calc
      2*p*(4^u*4+1) ≤ 4*(2*p*(4^u+1)) := by nlinarith
      _ < 4*2^(p*u) := by omega
      _ ≤ 2^(p*u)*2^p := by simpa [mul_comm] using Nat.mul_le_mul_left (2^(p*u)) hfour

/-- A factor supported on the preceding level cannot grow by more than p at a p-fold lift. -/
private theorem fresh_prime {p u D : ℕ} (podd : Odd p) (upos : 0 < u)
    (divisor : D ∣ (4^u)^p + 1) (large : p*(4^u+1) < D) :
    ∃ q : ℕ, q.Prime ∧ q ∣ D ∧ ¬q ∣ 4^u+1 := by
  by_contra! old
  have ppos := podd.pos
  have dpos : 0 < D := by omega
  have bound : D ∣ (4^u+1)*p := by
    apply (Nat.factorization_prime_le_iff_dvd dpos.ne' (by positivity)).mp
    intro q qp
    by_cases hq : q ∣ D
    · have prior := old q qp hq
      have notBase : ¬ q ∣ 4^u := fun h => qp.not_dvd_one ((Nat.dvd_add_iff_right h).mpr prior)
      have q2 : q ≠ 2 := by
        rintro rfl
        exact notBase ((by decide : 2 ∣ 4).trans (dvd_pow_self 4 upos.ne'))
      let : Fact q.Prime := ⟨qp⟩
      have lte := padicValNat.pow_add_pow (qp.odd_of_ne_two q2) (y:=1) prior notBase podd
      rw [one_pow] at lte
      have le := (Nat.factorization_le_iff_dvd dpos.ne' (by positivity)).mpr divisor q
      rw [Nat.factorization_mul (by positivity) ppos.ne', Finsupp.add_apply,
        Nat.factorization_def (4^u+1) qp, Nat.factorization_def p qp]
      rwa [Nat.factorization_def ((4^u)^p+1) qp, lte] at le
    · simp [Nat.factorization_eq_zero_of_not_dvd hq]
  have := Nat.le_of_dvd (by positivity) bound
  exact (Nat.not_le_of_gt large) (by simpa only [Nat.mul_comm p] using this)

/-- Each sign supplies a different prime of order 4d at every odd prime-power index d ≥ 7. -/
theorem primitive_pair {p k : ℕ} (prime : p.Prime) (odd : Odd p) (large : 7 ≤ p^(k+1)) :
    let d := p^(k+1)
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧
      r ∣ 2^d + 1 - 2^((d+1)/2) ∧ s ∣ 2^d + 1 + 2^((d+1)/2) ∧
      orderOf (2 : ZMod r) = 4*d ∧ orderOf (2 : ZMod s) = 4*d := by
  let u := p^k
  let d := p^(k+1)
  let L := 2^d+1-2^((d+1)/2)
  let U := 2^d+1+2^((d+1)/2)
  change ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r ∣ L ∧ s ∣ U ∧ _ ∧ _
  have p3 : 3 ≤ p := by have := prime.two_le; have := Nat.odd_iff.mp odd; omega
  have du : d = p*u := by dsimp [d,u]; rw [pow_succ']
  have u1 : 1 ≤ u := Nat.pow_pos prime.pos
  have uOdd : Odd u := odd.pow
  have scaled : 2*p*(4^u+1) < 2^d := by
    rw [du]
    by_cases p7 : 7 ≤ p
    · exact grow_layer (p₀:=7) (u₀:=1) (by decide) (by decide) (by decide) p7 u1
    · have u3 : 3 ≤ u := by
        have hz := Nat.odd_iff.mp uOdd
        change 7 ≤ d at large
        by_contra! small
        have : u = 1 := by omega
        rw [du,this,mul_one] at large
        omega
      exact grow_layer (p₀:=3) (u₀:=3) (by decide) (by decide) (by decide) p3 u3
  have dlarge : 7 ≤ d := large
  have mid : 2^((d+1)/2) * 2 ≤ 2^d := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.mul_assoc 2 p] at scaled
  have low : p*(4^u+1) < L := by dsimp only [L]; omega
  have upper : p*(4^u+1) < U := low.trans_le (by dsimp [L,U]; omega)
  have fact : L*U = 2^(2*d)+1 := halves_prod odd.pow
  have convertPow : 2^(2*d) = (4^u)^p := by
    rw [du, show 2*(p*u) = (2*u)*p by ring, pow_mul, pow_mul]
    rfl
  have fact' : L*U = (4^u)^p+1 := fact.trans (by rw [convertPow])
  obtain ⟨r,rp,rl,rnew⟩ := fresh_prime odd u1 (fact' ▸ dvd_mul_right L U) low
  obtain ⟨s,sp,su,snew⟩ := fresh_prime odd u1 (fact' ▸ dvd_mul_left U L) upper
  have distinct : r ≠ s := by
    rintro rfl
    exact rp.not_dvd_one ((coprime_halves (m:=d) odd.pow).gcd_eq_one ▸ Nat.dvd_gcd rl su)
  have order (q : ℕ) (qp : q.Prime) (qt : q ∣ 2^(2*d)+1) (qo : ¬ q ∣ 4^u+1) :
      orderOf (2 : ZMod q) = 4*d := by
    have q2 : q ≠ 2 := by
      rintro rfl
      have ev := dvd_pow_self 2 (show 2*d≠0 by omega)
      exact (by decide : ¬2 ∣ 1) ((Nat.dvd_add_iff_right ev).mpr qt)
    apply layer_order prime qp q2
    · simpa only [d, pow_succ p k] using qt
    · simpa only [pow_mul, show (2:ℕ)^2=4 by decide, u] using qo
  exact ⟨r, s, rp, sp, distinct, rl, su, order r rp (fact ▸ rl.trans (dvd_mul_right L U)) rnew,
    order s sp (fact ▸ su.trans (dvd_mul_left U L)) snew⟩

private theorem order_dvd_predecessor {q : ℕ} (qp : q.Prime) (q2 : q ≠ 2) :
    orderOf (2 : ZMod q) ∣ q-1 := by
  let : Fact q.Prime := ⟨qp⟩
  have unit : (2 : ZMod q) ≠ 0 := by
    intro h
    apply q2
    apply (Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp
    exact (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
  exact ZMod.orderOf_dvd_card_sub_one unit

private theorem component_shape {q e d : ℕ} (qp : q.Prime) (q2 : q ≠ 2) (ep : 0 < e)
    (order : orderOf (2 : ZMod q) = 4*d) :
    ∃ i : ℕ, 0 < i ∧ 1+q^e = 2*(1+2*d*i) := by
  have base : 1 ≡ q [MOD 4*d] :=
    (Nat.modEq_iff_dvd' qp.one_le).mpr (order ▸ order_dvd_predecessor qp q2)
  have large : 1 < q^e := one_lt_pow₀ qp.one_lt ep.ne'
  have power : 1 ≡ q^e [MOD 4*d] := by simpa only [one_pow] using base.pow e
  obtain ⟨i, hi⟩ := (Nat.modEq_iff_dvd' large.le).mp power
  have pos : 0 < i := by
    by_contra! h
    have : i = 0 := by omega
    rw [this, mul_zero] at hi
    omega
  exact ⟨i, pos, by
    have h : q^e = 4*d*i+1 := by omega
    rw [h]
    ring⟩

/-- The full dyadic component and both normalized odd contributions divide n simultaneously. -/
theorem paired_divisors_of_level {n b p k : ℕ} (hn : 0 < n) (two : 2 ∣ n)
    (balance : ∏ q ∈ n.primeFactors, (1+q^n.factorization q) = 2*n)
    (ab : padicValNat 2 n = 2*b) (bodd : Odd b)
    (prime : p.Prime) (podd : Odd p) (level : p^(k+1) ∣ b) (large : 7 ≤ p^(k+1)) :
    let d := p^(k+1)
    let a := padicValNat 2 n
    ∃ r ∈ n.primeFactors, ∃ s ∈ n.primeFactors, r ≠ s ∧
      r ∣ 2^d + 1 - 2^((d+1)/2) ∧ s ∣ 2^d + 1 + 2^((d+1)/2) ∧
      orderOf (2 : ZMod r) = 4*d ∧ orderOf (2 : ZMod s) = 4*d ∧
      r ∣ 2^a+1 ∧ s ∣ 2^a+1 ∧
      ∃ u v : ℕ, 0 < u ∧ 0 < v ∧
        1 + r ^ n.factorization r = 2*(1+2*d*u) ∧
        1 + s ^ n.factorization s = 2*(1+2*d*v) ∧
        2^a * ((2^a+1)*(1+2*d*u)*(1+2*d*v)) ∣ n := by
  let d := p^(k+1)
  let a := padicValNat 2 n
  let F := fun q : ℕ => 1+q^n.factorization q
  have af : n.factorization 2 = a := Nat.factorization_def _ Nat.prime_two
  have apos : 0 < a := by have := bodd.pos; dsimp [a]; omega
  have seedOdd : Odd (2^a+1) := (even_two.pow_of_ne_zero apos.ne').add_odd odd_one
  have mem2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two,hn.ne'⟩
  have F2 : F 2 = 2^a+1 := by simp only [F, af, Nat.add_comm 1]
  have seedn : 2^a+1 ∣ n := by
    apply seedOdd.coprime_two_right.dvd_of_dvd_mul_left
    rw [←balance, ←F2]
    exact Finset.dvd_prod_of_mem F mem2
  have lift : 2^(2*d)+1 ∣ 2^a+1 := by
    obtain ⟨t,eq⟩ := level
    have odt := (Nat.odd_mul.mp (eq ▸ bodd)).2
    change 2^(2*d)+1 ∣ 2^(padicValNat 2 n)+1
    rw [ab,eq]
    simpa only [d, one_pow, ←pow_mul, Nat.mul_assoc] using
      odt.nat_add_dvd_pow_add_pow (2^(2*d)) 1
  obtain ⟨r,s,rp,sp,rs,rl,su,ro,so⟩ := primitive_pair prime podd large
  let L := 2^d+1-2^((d+1)/2)
  let U := 2^d+1+2^((d+1)/2)
  have eq : L*U = 2^(2*d)+1 := halves_prod podd.pow
  have rseed := (rl.trans (dvd_mul_right L U)).trans ((dvd_of_eq eq).trans lift)
  have sseed := (su.trans (dvd_mul_left U L)).trans ((dvd_of_eq eq).trans lift)
  have r2 : r ≠ 2 := fun e => seedOdd.not_two_dvd_nat (e ▸ rseed)
  have s2 : s ≠ 2 := fun e => seedOdd.not_two_dvd_nat (e ▸ sseed)
  have rmem := Nat.mem_primeFactors.mpr ⟨rp, rseed.trans seedn, hn.ne'⟩
  have smem := Nat.mem_primeFactors.mpr ⟨sp, sseed.trans seedn, hn.ne'⟩
  obtain ⟨i,ipos,hi⟩ := component_shape rp r2 (rp.factorization_pos_of_dvd hn.ne' (rseed.trans seedn)) ro
  obtain ⟨j,jpos,hj⟩ := component_shape sp s2 (sp.factorization_pos_of_dvd hn.ne' (sseed.trans seedn)) so
  let X := 1+2*d*i
  let Y := 1+2*d*j
  have ox : Odd X := ⟨d*i, by dsimp only [X]; ring⟩
  have oy : Odd Y := ⟨d*j, by dsimp only [Y]; ring⟩
  have odd : Odd ((2^a+1)*X*Y) := (seedOdd.mul ox).mul oy
  have subset : ({2,r,s} : Finset ℕ) ⊆ n.primeFactors :=
    Finset.insert_subset_iff.mpr ⟨mem2,Finset.insert_subset_iff.mpr
      ⟨rmem, Finset.singleton_subset_iff.mpr smem⟩⟩
  have three : F 2 * (F r * F s) ∣ 2*n := by
    rw [←balance]
    simpa [r2.symm,s2.symm,rs] using Finset.prod_dvd_prod_of_subset _ _ F subset
  have oddPart : (2^a+1)*X*Y ∣ n := by
    apply odd.coprime_two_right.dvd_of_dvd_mul_left
    apply dvd_trans _ three
    rw [F2, show F r=2*X from hi, show F s=2*Y from hj]
    exact ⟨4, by ring⟩
  have dyadic : 2^a ∣ n := by rw [←af]; exact Nat.ordProj_dvd n 2
  exact ⟨r,rmem,s,smem,rs,rl,su,ro,so,rseed,sseed,i,j,ipos,jpos,hi,hj,
    (odd.coprime_two_left.pow_left a).mul_dvd_of_dvd_of_dvd dyadic oddPart⟩

private theorem level_product (p k : ℕ) (hk : 1 ≤ k) :
    (∏ j ∈ Finset.Icc 2 k, (4*p^j)^2) = 16^(k-1)*p^(k*(k+1)-2) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 2 ≤ k+1), ih]
    have lo : 2 ≤ k*(k+1) := by nlinarith only [hk, Nat.mul_self_le_mul_self hk]
    have ex : (k+1)*(k+1+1)-2 = (k*(k+1)-2) + ((k+1)+(k+1)) := by
      have h : (k+1)*(k+1+1) = k*(k+1) + ((k+1)+(k+1)) := by ring
      omega
    rw [ex, show k+1-1 = (k-1)+1 by omega, pow_succ 16, pow_add, pow_add]
    ring

/-- Distinct levels have disjoint prime supports, so all squared orders divide the
predecessor product together. The exponent k(k+1)−2 omits only the first level. -/
theorem tower_divisibility {p k : ℕ} (pp : p.Prime) (podd : Odd p) (hk : 1 ≤ k) :
    16^(k-1)*p^(k*(k+1)-2) ∣ ∏ q ∈ (4^(p^k)+1).primeFactors, (q-1) := by
  classical
  let m := 4^(p^k)+1
  let J := Finset.Icc 2 k
  let C (j : ℕ) := m.primeFactors.filter fun q => orderOf (2 : ZMod q) = 4*p^j
  have odd : Odd m := ((by decide : Even 4).pow_of_ne_zero (pow_pos pp.pos k).ne').add_odd odd_one
  have oneLevel (j : ℕ) (hj : j ∈ J) : (4*p^j)^2 ∣ ∏ q ∈ C j, (q-1) := by
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hj
    have p3 : 3 ≤ p := by have := pp.two_le; have := Nat.odd_iff.mp podd; omega
    have big : 7 ≤ p^j := (show 7 ≤ p^2 by nlinarith [Nat.mul_self_le_mul_self p3, sq p]).trans
      (Nat.pow_le_pow_right pp.pos lo)
    obtain ⟨t,rfl⟩ : ∃ t : ℕ, j=t+1 := ⟨j-1, by omega⟩
    let d := p^(t+1)
    obtain ⟨r,s,rp,sp,rs,rl,su,ro,so⟩ := primitive_pair pp podd big
    have factor := halves_prod (d:=d) podd.pow
    have lift : 2^(2*d)+1 ∣ m := by
      obtain ⟨v,hv⟩ := (pow_dvd_pow p hi : d ∣ p^k)
      have vo := (Nat.odd_mul.mp (hv ▸ (podd.pow : Odd (p^k)))).2
      change 2^(2*d)+1 ∣ 4^(p^k)+1
      rw [hv, pow_mul 4 d v, pow_mul 2 2 d]
      simpa using vo.nat_add_dvd_pow_add_pow (4^d) 1
    have rd : r ∣ m := rl.trans ((dvd_mul_right _ _).trans ((dvd_of_eq factor).trans lift))
    have sd : s ∣ m := su.trans ((dvd_mul_left _ _).trans ((dvd_of_eq factor).trans lift))
    have mem (q : ℕ) (qp : q.Prime) (qd : q ∣ m)
        (ord : orderOf (2 : ZMod q) = 4*d) : q ∈ C (t+1) :=
      Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨qp,qd,odd.pos.ne'⟩,ord⟩
    have pre (q : ℕ) (qp : q.Prime) (qd : q ∣ m)
        (ord : orderOf (2 : ZMod q) = 4*d) : 4*d ∣ q-1 :=
      ord ▸ order_dvd_predecessor qp (fun eq => odd.not_two_dvd_nat (eq ▸ qd))
    have sub : ({r,s} : Finset ℕ) ⊆ C (t+1) := Finset.insert_subset_iff.mpr
      ⟨mem r rp rd ro,Finset.singleton_subset_iff.mpr (mem s sp sd so)⟩
    have dv := Finset.prod_dvd_prod_of_subset _ _ (fun q : ℕ => q-1) sub
    simp only [Finset.prod_insert (by simpa using rs : r ∉ ({s} : Finset ℕ)),
      Finset.prod_singleton] at dv
    rw [pow_two]
    exact (mul_dvd_mul (pre r rp rd ro) (pre s sp sd so)).trans dv
  have disjoint : Set.PairwiseDisjoint (J : Set ℕ) C := by
    intro j _ l _ jl
    refine Finset.disjoint_left.mpr fun q hq hq' => jl ?_
    have h := (Finset.mem_filter.mp hq).2.symm.trans (Finset.mem_filter.mp hq').2
    exact (pow_right_injective₀ pp.pos pp.ne_one) (by omega : p^j = p^l)
  have allSub : J.biUnion C ⊆ m.primeFactors := by
    intro q hq
    obtain ⟨j,_,hm⟩ := Finset.mem_biUnion.mp hq
    exact (Finset.mem_filter.mp hm).1
  rw [←level_product p k hk]
  have entire := Finset.prod_dvd_prod_of_dvd _ _ oneLevel
  rw [← Finset.prod_biUnion disjoint] at entire
  exact entire.trans (Finset.prod_dvd_prod_of_subset _ _ (fun q : ℕ => q-1) allSub)

/-- Bound prime indices admitting two primitive seed primes with the joint cofactor condition. -/
def H1 : Prop :=
  ∃ P : ℕ, ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → 7 ≤ n.primeFactors.card →
    padicValNat 2 n % 4 = 2 → p.Prime → 7 ≤ p →
    (let a := padicValNat 2 n
     ∃ r ∈ n.primeFactors, ∃ s ∈ n.primeFactors, r ≠ s ∧
       r ∣ 2^p + 1 - 2^((p+1)/2) ∧ s ∣ 2^p + 1 + 2^((p+1)/2) ∧
       orderOf (2 : ZMod r) = 4*p ∧ orderOf (2 : ZMod s) = 4*p ∧
       r ∣ 2^a+1 ∧ s ∣ 2^a+1 ∧
       ∃ u v : ℕ, 0 < u ∧ 0 < v ∧
         1 + r ^ n.factorization r = 2*(1+2*p*u) ∧
         1 + s ^ n.factorization s = 2*(1+2*p*v) ∧
         2^a * ((2^a+1)*(1+2*p*u)*(1+2*p*v)) ∣ n) → p ≤ P

/-- At a fixed odd prime p, bound the p-adic valuation of the predecessor product
linearly in the height, for towers whose prime pairs occur in one unitary perfect number. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 2 < p → ∃ K : ℕ, ∀ n k : ℕ, Erdos1052.IsUnitaryPerfect n →
    7 ≤ n.primeFactors.card → padicValNat 2 n % 4 = 2 → 2 ≤ k →
    (∀ j ∈ Finset.Icc 2 k,
      let d := p^j
      let a := padicValNat 2 n
      ∃ r ∈ n.primeFactors, ∃ s ∈ n.primeFactors, r ≠ s ∧
        r ∣ 2^d + 1 - 2^((d+1)/2) ∧ s ∣ 2^d + 1 + 2^((d+1)/2) ∧
        orderOf (2 : ZMod r) = 4*d ∧ orderOf (2 : ZMod s) = 4*d ∧
        r ∣ 2^a+1 ∧ s ∣ 2^a+1 ∧
        ∃ u v : ℕ, 0 < u ∧ 0 < v ∧
          1 + r ^ n.factorization r = 2*(1+2*d*u) ∧
          1 + s ^ n.factorization s = 2*(1+2*d*v) ∧
          2^a * ((2^a+1)*(1+2*d*u)*(1+2*d*v)) ∣ n) →
    (∏ q ∈ (4^(p^k)+1).primeFactors, (q-1)).factorization p ≤ K*k

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1_H3_R2.H3 := by
  classical
  rintro ⟨P, primes⟩ heights euler _
  let height (p : ℕ) := if h : p.Prime ∧ 2 < p then (heights p h.1 h.2).choose else 0
  let T := (Finset.range (max 5 P + 1)).filter Nat.Prime
  let M := ∏ p ∈ T, p^(max 1 (height p))
  refine ⟨2*M, ?_⟩
  intro n hn hn7 phase
  let paired (d : ℕ) : Prop :=
    let a := padicValNat 2 n
    ∃ r ∈ n.primeFactors, ∃ s ∈ n.primeFactors, r ≠ s ∧
      r ∣ 2^d + 1 - 2^((d+1)/2) ∧ s ∣ 2^d + 1 + 2^((d+1)/2) ∧
      orderOf (2 : ZMod r) = 4*d ∧ orderOf (2 : ZMod s) = 4*d ∧
      r ∣ 2^a+1 ∧ s ∣ 2^a+1 ∧
      ∃ u v : ℕ, 0 < u ∧ 0 < v ∧
        1 + r ^ n.factorization r = 2*(1+2*d*u) ∧
        1 + s ^ n.factorization s = 2*(1+2*d*v) ∧
        2^a * ((2^a+1)*(1+2*d*u)*(1+2*d*v)) ∣ n
  let b := padicValNat 2 n / 2
  have bin : padicValNat 2 n = 2*b := by dsimp [b]; omega
  have odd : Odd b := Nat.odd_iff.mpr (by dsimp [b]; omega)
  obtain ⟨pos,two,bal⟩ := euler n hn
  have layer (p j : ℕ) (pp : p.Prime) (jp : 1 ≤ j) (pd : p^j ∣ b) (big : 7 ≤ p^j) :
      paired (p^j) := by
    obtain ⟨t,rfl⟩ : ∃ t : ℕ, j=t+1 := ⟨j-1, by omega⟩
    exact paired_divisors_of_level pos two bal bin odd pp
      (odd.of_dvd_nat ((dvd_pow_self p (by omega : t+1≠0)).trans pd)) pd big
  have support : b.primeFactors ⊆ T := by
    intro p hm
    have pp := Nat.prime_of_mem_primeFactors hm
    have pd := Nat.dvd_of_mem_primeFactors hm
    have bound : p ≤ max 5 P := by
      by_cases h : 7 ≤ p
      · have pair : paired p := by
          simpa using layer p 1 pp (by decide) (by simpa using pd) (by simpa using h)
        exact (primes n p hn hn7 phase pp h pair).trans (le_max_right _ _)
      · have ne6 : p ≠ 6 := by rintro rfl; exact (by decide : ¬ Nat.Prime 6) pp
        exact (show p ≤ 5 by omega).trans (le_max_left _ _)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), pp⟩
  have expBound (p : ℕ) (hm : p ∈ b.primeFactors) : b.factorization p ≤ max 1 (height p) := by
    by_cases hk : 2 ≤ b.factorization p
    · have pp := Nat.prime_of_mem_primeFactors hm
      have podd := odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hm)
      have p3 : 2 < p := by have := pp.two_le; have := Nat.odd_iff.mp podd; omega
      have pairs (j : ℕ) (hj : j ∈ Finset.Icc 2 (b.factorization p)) : paired (p^j) := by
        obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hj
        apply layer p j pp (by omega) ((pow_dvd_pow p hi).trans (Nat.ordProj_dvd b p))
        have l : 9 ≤ p^2 := by nlinarith only [p3, Nat.mul_self_le_mul_self (show 3 ≤ p by omega), sq p]
        exact (show 7 ≤ p^2 by omega).trans (Nat.pow_le_pow_right pp.pos lo)
      let k := b.factorization p
      have kpos : 0 < k := by dsimp [k]; omega
      let D := ∏ q ∈ (4^(p^k)+1).primeFactors, (q-1)
      have predPos : 0 < D := Finset.prod_pos fun q hq =>
        Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hq).one_lt
      have sqexp : k*k ≤ k*(k+1)-2 := by
        have : 2 ≤ k := hk
        rw [Nat.mul_succ]
        omega
      have power : p^(k*k) ∣ D :=
        ((pow_dvd_pow p sqexp).trans (dvd_mul_left _ _)).trans
          (tower_divisibility pp podd (by omega : 1 ≤ k))
      have lower := (pp.pow_dvd_iff_le_factorization predPos.ne').mp power
      have upper := (heights p pp p3).choose_spec n k hn hn7 phase hk pairs
      have h := (Nat.mul_le_mul_right_iff kpos).mp (lower.trans upper)
      have valid : p.Prime ∧ 2 < p := ⟨pp,p3⟩
      have h' : b.factorization p ≤ height p := by simpa only [height, dif_pos valid] using h
      exact h'.trans (le_max_right _ _)
    · exact (show b.factorization p ≤ 1 by omega).trans (le_max_left _ _)
  have divides : b ∣ M := by
    calc
      b = ∏ p ∈ b.primeFactors, p^b.factorization p := Nat.prod_primeFactors_pow_factorization odd.pos.ne'
      _ ∣ ∏ p ∈ b.primeFactors, p^(max 1 (height p)) :=
        Finset.prod_dvd_prod_of_dvd _ _ (fun p hm => pow_dvd_pow p (expBound p hm))
      _ ∣ M := Finset.prod_dvd_prod_of_subset _ _ _ support
  have mp : 0 < M := Finset.prod_pos fun p hp =>
    pow_pos (Finset.mem_filter.mp hp).2.pos _
  exact bin.le.trans (Nat.mul_le_mul_left 2 (Nat.le_of_dvd mp divides))

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1_H3_R2_H3_R1
