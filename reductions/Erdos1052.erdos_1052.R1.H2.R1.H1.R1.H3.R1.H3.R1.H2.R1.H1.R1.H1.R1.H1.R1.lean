import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1

/-! Reduce the binary square-divisor cutoff for unitary perfect numbers to bounds on
the odd order index in the ordinary and base-two Wieferich cases. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1 (binary_order source_valuation dvd_pow_add_one_iff)
open Finset

private theorem pow_one_iff (r m : ℕ) :
    (2 : ZMod r)^m = 1 ↔ r ∣ 2^m-1 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ (by decide)),
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero]

/-- The order at every prime power is determined by the first-period valuation. -/
theorem binary_order_prime_pow {p D : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hD : 0 < D)
    (ord : orderOf (2 : ZMod p) = D) (j : ℕ) (hj : 0 < j) :
    orderOf (2 : ZMod (p^j)) = D*p^(j-(2^D-1).factorization p) := by
  let t := (2^D-1).factorization p
  have : Fact p.Prime := ⟨hp⟩
  have base : p ∣ 2^D-1 := (pow_one_iff p D).mp (ord ▸ pow_orderOf_eq_one _)
  have notBase : ¬ p ∣ 2^D := fun h => (Nat.not_le_of_gt hp2)
    (Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h))
  have lift (k : ℕ) : p^j ∣ 2^(D*k)-1 ↔ p^(j-t) ∣ k := by
    by_cases hk : k = 0
    · simp [hk]
    have xgt := one_lt_pow' (by decide : 1 < (2 : ℕ)) hD.ne'
    have positive := Nat.sub_ne_zero_of_lt (one_lt_pow' xgt hk)
    have val : ((2^D)^k-1).factorization p = t + k.factorization p := by
      simpa only [t, one_pow, Nat.factorization_def _ hp] using
        padicValNat.pow_sub_pow (hp.odd_of_ne_two (by omega)) xgt base notBase hk
    rw [pow_mul, hp.pow_dvd_iff_le_factorization positive,
      hp.pow_dvd_iff_le_factorization hk, val]
    omega
  have criterion (m : ℕ) : (2 : ZMod (p^j))^m=1 ↔ D*p^(j-t) ∣ m := by
    rw [pow_one_iff]
    constructor
    · intro hm
      have divis := (dvd_pow_self p hj.ne').trans hm
      obtain ⟨k, rfl⟩ := ord ▸ orderOf_dvd_of_pow_eq_one ((pow_one_iff p m).mpr divis)
      exact Nat.mul_dvd_mul_left D ((lift k).mp hm)
    · rintro ⟨k, rfl⟩
      rw [Nat.mul_assoc]
      exact (lift _).mpr (dvd_mul_right ..)
  exact Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ((criterion _).mpr dvd_rfl))
    ((criterion _).mp (pow_orderOf_eq_one _))

/-- The first-period valuation is attained at the minimal minus-one power. -/
theorem binary_seed_valuation {p d : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hd : 0 < d) (period : 4*d ∣ p-1) (seed : p ∣ 2^(2*d)+1) :
    (2^(4*d)-1).factorization p = (2^(2*d)+1).factorization p ∧
    (2^(2*d)+1).factorization p = (2^(p-1)-1).factorization p := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (2 < p) := ⟨hp2⟩
  have positive : 1 < (2:ℕ)^(2*d) := one_lt_pow' (by decide) (by omega)
  have noMinus : ¬ p ∣ 2^(2*d)-1 := by
    intro h
    have one := (pow_one_iff p _).mpr h
    have neg := (dvd_pow_add_one_iff.mp seed)
    push_cast at neg
    exact ZMod.neg_one_ne_one (neg.symm.trans one)
  have noExp : ¬ p ∣ 2*d := by
    intro h
    have := Nat.le_of_dvd (by omega : 0 < p-1) period
    have := Nat.le_of_dvd (by omega : 0 < 2*d) h
    omega
  constructor
  · rw [show 4*d=(2*d)*2 by omega, pow_mul, ←one_pow 2, Nat.pow_two_sub_pow_two,
      Nat.factorization_mul (by omega) (Nat.sub_ne_zero_of_lt positive),
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd noMinus, add_zero, one_pow]
  · simpa only [Nat.factorization_eq_zero_of_not_dvd noExp, add_zero] using
      source_valuation hp hp2 (by decide) (by omega) seed

/- The Aurifeuillean product proof is due to @IBaklanov and the coprimality proof is due to @yuka30240. -/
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

/-- The complete prime power in the least minus-one power is present in just one of its two factors. -/
theorem binary_seed_halves {p d : ℕ} (hp : p.Prime) (hd : Odd d) (seed : p ∣ 2^(2*d)+1) :
    let L := 2^d+1-2^((d+1)/2)
    let U := 2^d+1+2^((d+1)/2)
    let t := (2^(2*d)+1).factorization p
    (p^t ∣ L ∧ ¬ p ∣ U ∨ p^t ∣ U ∧ ¬ p ∣ L) ∧ p^t ≤ U := by
  intro L U t
  have prod : L*U=2^(2*d)+1 := halves_prod hd
  have cp : L.Coprime U := coprime_halves hd
  have pp : p^t ∣ L*U := prod ▸ Nat.ordProj_dvd _ _
  have pLU : p∣L*U := prod ▸ seed
  have pos := hd.pos
  have wle := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : (d+1)/2 ≤ d)
  have lpos : 0 < L := by dsimp [L]; omega
  have upos : 0 < U := by dsimp [U]; positivity
  have small : L ≤ U := (Nat.sub_le _ _).trans (Nat.le_add_right ..)
  rcases hp.dvd_mul.mp pLU with hL | hU
  · have no : ¬ p∣U := fun h => hp.not_dvd_one (cp.gcd_eq_one ▸ Nat.dvd_gcd hL h)
    have dvd := ((hp.coprime_iff_not_dvd.mpr no).pow_left t).dvd_of_dvd_mul_right pp
    exact ⟨Or.inl ⟨dvd,no⟩,(Nat.le_of_dvd lpos dvd).trans small⟩
  · have no : ¬ p∣L := fun h => hp.not_dvd_one (cp.gcd_eq_one ▸ Nat.dvd_gcd h hU)
    have dvd := ((hp.coprime_iff_not_dvd.mpr no).pow_left t).dvd_of_dvd_mul_left pp
    exact ⟨Or.inr ⟨dvd,no⟩,Nat.le_of_dvd upos dvd⟩

private theorem odd_seed_dvd {d m : ℕ} (hm : Odd m) (hd : d ∣ m) :
    2^(2*d)+1 ∣ 2^(2*m)+1 := by
  obtain ⟨k,rfl⟩ := hd
  simpa only [one_pow, ←pow_mul, Nat.mul_assoc] using
    (Nat.odd_mul.mp hm).2.nat_add_dvd_pow_add_pow (2^(2*d)) 1

/- The prime-power quotient argument is adapted from @Denyven's primitive_layer.
   Here the parent's binary_order identifies the order without additional cyclotomic estimates. -/
private theorem exponent_prime_avoids {q : ℕ} (hp : q.Prime) (hq : 5<q) (k : ℕ) :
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

private theorem primitive_layer {q : ℕ} (hp : q.Prime) (hq : 5<q) (k : ℕ) :
    let a := 4^(q^k)
    let c := (a^q+1)/(a+1)
    1<c ∧ (a+1).Coprime c := by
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
  refine ⟨large,?_⟩
  apply Nat.coprime_of_dvd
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

private theorem primitive_prime {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) (k : ℕ) :
    ∃ r : ℕ, r.Prime ∧ r ∣ 2^(2*p^(k+1))+1 ∧ orderOf (2 : ZMod r)=4*p^(k+1) ∧
      4*p^(k+1) ∣ r-1 := by
  let x := 4^(p^k)
  let c := (x^p+1)/(x+1)
  have h := primitive_layer hp hp5 k
  obtain ⟨r,hr,rc⟩ := Nat.exists_prime_and_dvd h.1.ne'
  have op := hp.odd_of_ne_two (by omega)
  have old : ¬r∣x+1 := fun dv => hr.not_dvd_one (h.2.gcd_eq_one ▸ Nat.dvd_gcd dv rc)
  have div : x+1 ∣ x^p+1 := by simpa using op.nat_add_dvd_pow_add_pow x 1
  have rd : r ∣ x^p+1 := rc.trans (Nat.div_dvd_of_dvd div)
  have ex : 2^(2*p^k)=x := by dsimp [x]; rw [pow_mul]; norm_num
  have bin : r ∣ 2^(2*p^(k+1))+1 := by rwa [pow_succ,←Nat.mul_assoc,pow_mul,ex]
  have r2 : 2 < r := by
    have := hr.two_le
    by_contra! hz
    obtain rfl : r=2 := by omega
    have dv := dvd_pow_self 2 (by positivity : 2*p^(k+1)≠0)
    exact (by decide : ¬ 2∣1) ((Nat.dvd_add_right dv).mp bin)
  obtain ⟨d,od,dd,ord,per,seed⟩ := binary_order hr r2 op.pow bin
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow hp).mp dd
  obtain rfl : j=k+1 := by
    by_contra! he
    exact old (ex ▸ seed.trans (odd_seed_dvd op.pow (pow_dvd_pow p (by omega))))
  exact ⟨r,hr,bin,ord,per⟩

private theorem binary_prime_mem {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < padicValNat 2 n) (hr : r.Prime) (r2 : 2 < r) (rd : r ∣ 2^(padicValNat 2 n)+1) :
    r ∈ n.primeFactors := by
  have factor := Nat.factorization_def n Nat.prime_two
  have two : 2 ∈ n.primeFactors := Nat.prime_two.mem_primeFactors
    ((Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne').mpr (by omega)) hn.2.ne'
  have all := Finset.dvd_prod_of_mem (fun q : ℕ => 1+q^(n.factorization q)) two
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, factor, Nat.add_comm 1] at all
  exact hr.mem_primeFactors ((hr.dvd_mul.mp (rd.trans all)).resolve_left
    (fun h => (Nat.not_le_of_gt r2) (Nat.le_of_dvd (by decide) h))) hn.2.ne'

/-- A different prime in n is forced at each positive p-adic height of the binary exponent. -/
theorem binary_primitive_suppliers {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hp5 : 5 < p) (res : padicValNat 2 n % 4 = 2)
    (j : ℕ) (hj : 0 < j) (power : p^j ∣ padicValNat 2 n) :
    ∃ r ∈ n.primeFactors, r ∣ 2^(padicValNat 2 n)+1 ∧
      orderOf (2 : ZMod r)=4*p^j ∧ 4*p^j ∣ r-1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  obtain ⟨r,hr,bin,ord,per⟩ := primitive_prime hp hp5 k
  have uodd : Odd (padicValNat 2 n / 2) := Nat.odd_iff.mpr (by omega)
  have eqn : padicValNat 2 n = 2*(padicValNat 2 n/2) := by omega
  have cp : (p^(k+1)).Coprime 2 := ((hp.coprime_iff_not_dvd.mpr
    (fun h => (Nat.not_le_of_gt (by omega : 2<p)) (Nat.le_of_dvd (by decide) h))).pow_left _)
  have half : p^(k+1) ∣ padicValNat 2 n/2 := cp.dvd_of_dvd_mul_left (eqn ▸ power)
  have large := Nat.le_of_dvd (show 0 < r-1 by have := hr.two_le; omega) per
  have r2 : 2 < r := by have := Nat.pow_pos hp.pos (n:=k+1); omega
  have full : r ∣ 2^(padicValNat 2 n)+1 := by
    conv_rhs => rw [eqn]
    exact bin.trans (odd_seed_dvd uodd half)
  exact ⟨r,binary_prime_mem hn (by omega) hr r2 full,full,ord,per⟩

/-- The non-Wieferich case. Every positive power of p dividing the exponent forces a distinct
    prime divisor of n of a prescribed order. The cutoff is for the smaller index d. -/
def H1 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → a % 4 = 2 → 2 ≤ a →
    5 ∈ S → 5 ≤ n.factorization 5 → n.factorization 5 % 2 = 1 → n.factorization 5 % 3 ≠ 0 →
    (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = 5) →
    (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ a + 1 → c = 5 ∨ c ∈ S) →
    (a % 12 = 6 → 13 ∣ n) → (a % 20 = 10 → 41 ∈ S) →
    (a % 28 = 14 → 29 ∈ S ∧ 113 ∈ S) →
    (n.primeFactors.card % 2 = 0 ↔ (1 + 5 ^ n.factorization 5) % 9 = 3) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    ∀ p ∈ S, 5 < p → p ∣ 2^a+1 → ∀ d : ℕ, Odd d → 2*d*p ∣ a →
      orderOf (2 : ZMod p)=4*d → 4*d ∣ p-1 → (2^(2*d)+1).factorization p=1 →
      (∀ j : ℕ, 0 < j → orderOf (2 : ZMod (p^j))=4*d*p^(j-1)) →
      (∀ j : ℕ, 0 < j → p^j ∣ a → ∃ r ∈ n.primeFactors, r ∣ 2^a+1 ∧
        orderOf (2 : ZMod r)=4*p^j ∧ 4*p^j ∣ r-1) → d ≤ D

/-- The Wieferich case. The whole initial p-power already lies in exactly one explicit
    Aurifeuillean factor at the least minus-one exponent. Its valuation determines later orders. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → a % 4 = 2 → 2 ≤ a →
    5 ∈ S → 5 ≤ n.factorization 5 → n.factorization 5 % 2 = 1 → n.factorization 5 % 3 ≠ 0 →
    (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = 5) →
    (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ a + 1 → c = 5 ∨ c ∈ S) →
    (a % 12 = 6 → 13 ∣ n) → (a % 20 = 10 → 41 ∈ S) →
    (a % 28 = 14 → 29 ∈ S ∧ 113 ∈ S) →
    (n.primeFactors.card % 2 = 0 ↔ (1 + 5 ^ n.factorization 5) % 9 = 3) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    ∀ p ∈ S, 5 < p → p ∣ 2^a+1 → ∀ d : ℕ, Odd d → 2*d ∣ a →
      orderOf (2 : ZMod p)=4*d → 4*d ∣ p-1 →
      let t := (2^(2*d)+1).factorization p
      let L := 2^d+1-2^((d+1)/2)
      let U := 2^d+1+2^((d+1)/2)
      2 ≤ t → (2^a+1).factorization p=t+a.factorization p →
      (p^t ∣ L ∧ ¬ p ∣ U ∨ p^t ∣ U ∧ ¬ p ∣ L) → p^t ≤ U →
      (∀ j : ℕ, 0 < j → orderOf (2 : ZMod (p^j))=4*d*p^(j-t)) → d ≤ D

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨D₁,h₁⟩ ⟨D₂,h₂⟩
  refine ⟨max 5 (3*2^max D₁ D₂),?_⟩
  intro n hn S hS size small three res two five ge5 odd5 mod5 unique support thirteen
    fortyone pair parity external p pm bin special
  by_cases hsmall : p ≤ 5
  · exact hsmall.trans (le_max_left ..)
  have p5 : 5 < p := by omega
  obtain ⟨hp,_,_⟩ := (hS p).mp pm
  let a := padicValNat 2 n
  have hodd : Odd (a/2) := Nat.odd_iff.mpr (by dsimp [a]; omega)
  have eqn : a=2*(a/2) := by dsimp [a]; omega
  have half : p ∣ 2^(2*(a/2))+1 := by rwa [←eqn]
  obtain ⟨d,od,dv,ord,per,seed⟩ := binary_order hp (by omega) hodd half
  have pos := od.pos
  have a0 : a ≠ 0 := by dsimp [a]; omega
  have full : 2*d ∣ a := eqn ▸ Nat.mul_dvd_mul_left 2 dv
  have ⟨sval,fval⟩ := binary_seed_valuation hp (by omega) pos per seed
  let t := (2^(2*d)+1).factorization p
  have tpos : 0 < t := hp.factorization_pos_of_dvd (Nat.succ_ne_zero _) seed
  have orders (j : ℕ) (hj : 0 < j) : orderOf (2 : ZMod (p^j))=4*d*p^(j-t) := by
    rw [binary_order_prime_pow hp (by omega) (by omega) ord j hj, sval]
  obtain ⟨oneSide,ub⟩ := binary_seed_halves hp od seed
  have bounded : d ≤ max D₁ D₂ := by
    by_cases wie : p^2 ∣ 2^(p-1)-1
    · have fermatPos : 2^(p-1)-1 ≠ 0 := Nat.sub_ne_zero_of_lt (one_lt_pow' (by decide) (by omega))
      have tt : 2 ≤ t := by
        dsimp only [t]
        rw [fval]
        exact (hp.pow_dvd_iff_le_factorization fermatPos).mp wie
      have bal : (2^a+1).factorization p=t+a.factorization p := by
        rw [source_valuation hp (by omega) (by decide) a0 bin, ←fval]
      exact (h₂ n hn S hS size small three res two five ge5 odd5 mod5 unique support thirteen
        fortyone pair parity external p pm p5 bin d od full ord per tt bal oneSide ub orders).trans
        (le_max_right ..)
    · have fermatPos : 2^(p-1)-1 ≠ 0 := Nat.sub_ne_zero_of_lt (one_lt_pow' (by decide) (by omega))
      have low := mt (hp.pow_dvd_iff_le_factorization fermatPos).mpr wie
      have t1 : t=1 := by change (2^(2*d)+1).factorization p=1; dsimp [t] at tpos; omega
      have pa : p ∣ a := special.resolve_right wie
      obtain ⟨k,ak⟩ := full
      have pnot : ¬p∣2*d := by
        intro h
        have := Nat.le_of_dvd (by omega : 0<p-1) per
        have := Nat.le_of_dvd (by omega : 0<2*d) h
        omega
      have pk := (hp.dvd_mul.mp (ak ▸ pa)).resolve_left pnot
      have prod : 2*d*p ∣ a := ak ▸ Nat.mul_dvd_mul_left (2*d) pk
      have ord1 (j : ℕ) (hj : 0 < j) := t1 ▸ orders j hj
      exact (h₁ n hn S hS size small three res two five ge5 odd5 mod5 unique support thirteen
        fortyone pair parity external p pm p5 bin d od prod ord per t1 ord1
        (binary_primitive_suppliers hn hp p5 res)).trans (le_max_left ..)
  have primeSmall : p ≤ p^t := Nat.le_of_dvd (Nat.pow_pos hp.pos) (dvd_pow_self p tpos.ne')
  have wle := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : (d+1)/2 ≤ d)
  have power := Nat.pow_le_pow_right (by decide : 0 < 2) bounded
  have nonzero := Nat.pow_pos (by decide : 0 < 2) (n:=d)
  apply le_trans _ (le_max_right ..)
  dsimp only [t] at primeSmall
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
