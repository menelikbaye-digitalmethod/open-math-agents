import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1

/-!
For a seed prime p put d = ord_p(-2). The two odd indices in this branch
are distinct divisors of the odd exponent a. Bounding the smaller index
suffices, since the corresponding prime divides 2^d+1.

For arbitrary fixed odd core c, we show that the total multiplicity of
prime factors of a congruent to 0 or 2 modulo 3 is at most the analogous
total for c. In addition every odd prime q dividing the seed satisfies
v_q(a) ≤ v_q(c), even when q is a simple denominator. This eliminates
all those multiplicities from the smaller-index problem. The remaining
steps bound its largest base, then the multiplicities of nonseed bases
1 modulo 3 whose squares divide the index. Prime exponents are settled
by the index-one case (bound 3).

The geometric quotient calculation is adapted from UnitaryMultiplicity in
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R2. The simple-prime
accounting and the seed divisibility use the parent reduction by @Mapika.
-/
-- Credit: @sarrazola
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1

open Finset
private theorem oddPowModThree {x n : ℕ} (hx : x % 3 = 2) (hn : Odd n) :
    x ^ n % 3 = 2 := by
  obtain ⟨t, rfl⟩ := hn
  induction t with
  | zero => simpa using hx
  | succ t ih =>
      have he : 2 * (t + 1) + 1 = (2*t + 1) + 2 := by omega
      have hs : x^2 % 3 = 1 := by rw [pow_two, Nat.mul_mod, hx]
      rw [he, pow_add, Nat.mul_mod, ih, hs]

theorem twoPowOddModThree {b : ℕ} (hb : Odd b) : 2 ^ b % 3 = 2 :=
  oddPowModThree (by decide) hb

/-- Appending an odd multiplier to an exponent gives an integral quotient.
For a base congruent to minus one modulo three, the quotient has the same
residue as the multiplier. -/
theorem oddPowerPlusOneFactor {x k : ℕ} (hx : x % 3 = 2) (hk : Odd k) :
    ∃ q : ℕ, x ^ k + 1 = (x + 1) * q ∧ q % 3 = k % 3 := by
  obtain ⟨t, rfl⟩ := hk
  induction t with
  | zero =>
      exact ⟨1, by simp, by decide⟩
  | succ t ih =>
      obtain ⟨q, hq, hm⟩ := ih
      have hxpos : 1 ≤ x := by omega
      have hxm : (x-1) % 3 = 1 := by omega
      have ho : Odd (2*t+1) := ⟨t, rfl⟩
      have hp := oddPowModThree hx ho
      have he : 2 * (t + 1) + 1 = (2*t + 1) + 2 := by omega
      refine ⟨q+(x-1)*x^(2*t+1), ?_, ?_⟩
      · rw [he, pow_add, mul_add, ← hq]
        have hd := Nat.sub_add_cancel hxpos
        nlinarith only [congrArg (fun z : ℕ => z * ((x+1)*x^(2*t+1))) hd]
      · rw [Nat.add_mod, Nat.mul_mod, hxm, hp, hm, he, Nat.add_mod (2*t+1) 2]


/-- Count odd primes that are not one modulo three, with multiplicity.
The budget allows arbitrary odd cores, including several repeated primes:
each simple prime marked two modulo three pays for itself through its
successor. The seed already spends one unit at three. -/
theorem exponent_budget {a c u : ℕ} {S : Finset ℕ} (ha : Odd a) (hc : Odd c)
    (primes : ∀ p ∈ S, p.Prime ∧ 3 ≤ p) (seed : 2^a+1 ∣ u)
    (balance : u*(∏ p ∈ S, (1+p)) = (2*(2^a*c))*∏ p ∈ S, p) :
    (a.primeFactorsList.filter (fun p => decide (p ≠ 2 ∧ p%3 ≠ 1))).length ≤
    (c.primeFactorsList.filter (fun p => decide (p ≠ 2 ∧ p%3 ≠ 1))).length := by
  classical
  let mark := fun p : ℕ => decide (p ≠ 2 ∧ p%3 ≠ 1)
  let w := fun n : ℕ => (n.primeFactorsList.filter mark).length
  have wmul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) : w (x*y) = w x + w y := by
    simpa [w,List.filter_append] using ((Nat.perm_primeFactorsList_mul hx hy).filter mark).length_eq
  have wprod (T : Finset ℕ) (f : ℕ → ℕ) (hn : ∀ p ∈ T, f p ≠ 0) :
      w (∏ p ∈ T, f p) = ∑ p ∈ T, w (f p) := by
    induction T using Finset.induction_on with
    | empty => simp [w]
    | @insert p T hp ih =>
      have sub : ∀ q ∈ T, f q ≠ 0 := fun q hq => hn q (by simp [hq])
      rw [Finset.prod_insert hp,Finset.sum_insert hp,wmul (hn p (by simp)) (Finset.prod_ne_zero_iff.mpr sub),ih sub]
  have wdiv {x y : ℕ} (h : x ∣ y) (nz : y ≠ 0) : w x ≤ w y := by
    obtain ⟨k,rfl⟩ := h
    rw [wmul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz)]
    omega
  have wprime {p : ℕ} (hp : p.Prime) : w p = if mark p then 1 else 0 := by
    simp [w,Nat.primeFactorsList_prime hp]
    split <;> simp_all
  have w2 : w 2 = 0 := by rw [wprime Nat.prime_two]; decide
  have w3 : w 3 = 1 := by rw [wprime Nat.prime_three]; decide
  have wpow (n : ℕ) : w (2^n) = 0 := by
    induction n with
    | zero => simp [w]
    | succ n ih => rw [pow_succ,wmul (by positivity) (by decide),ih,w2,zero_add]
  have cost {n : ℕ} (odd : Odd n) (res : n%3 ≠ 1) : 0 < w n := by
    by_contra! none
    have empty : n.primeFactorsList.filter mark = [] := List.length_eq_zero_iff.mp (by simpa [w] using none)
    have clean (p : ℕ) (h : p ∈ n.primeFactorsList) : p%3 = 1 := by
      by_contra bad
      have off : p ≠ 2 := fun e => odd.not_two_dvd_nat (e ▸ Nat.dvd_of_mem_primeFactorsList h)
      have mem : p ∈ n.primeFactorsList.filter mark := List.mem_filter.mpr ⟨h,by simp [mark,off,bad]⟩
      simp [empty] at mem
    have mulOne (L : List ℕ) (hs : ∀ p ∈ L, p%3=1) : L.prod%3=1 := by
      induction L with
      | nil => decide
      | cons p L ih =>
        rw [List.prod_cons,Nat.mul_mod,hs p (by simp),ih (fun q hq => hs q (by simp [hq]))]
    exact res (Nat.prod_primeFactorsList odd.pos.ne' ▸ mulOne _ clean)
  have lower (b : ℕ) (odd : Odd b) : 1+w b ≤ w (2^b+1) := by
    induction b using Nat.strong_induction_on with
    | h b ih =>
      by_cases one : b=1
      · subst b
        simp [w,mark]
      obtain ⟨p,hp,k,rfl⟩ := Nat.exists_prime_and_dvd one
      obtain ⟨po,ko⟩ := Nat.odd_mul.mp odd
      have prev := ih k (by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt ko.pos) ko
      obtain ⟨v,factor,res⟩ := oddPowerPlusOneFactor (twoPowOddModThree ko) po
      rw [← pow_mul,mul_comm k p] at factor
      have nz : v ≠ 0 := by intro e; simp [e] at factor
      have vo : Odd v := Odd.of_dvd_nat ((even_two.pow_of_ne_zero odd.pos.ne').add_one)
        (factor ▸ dvd_mul_left v (2^k+1))
      rw [factor,wmul (by positivity) nz,wmul hp.ne_zero ko.pos.ne',wprime hp]
      split_ifs with marked
      · have bad := (of_decide_eq_true marked : p ≠ 2 ∧ p%3 ≠ 1).2
        have := cost vo (res ▸ bad)
        omega
      · omega
  have oneStep (p : ℕ) (hp : p.Prime) (lo : 3 ≤ p) :
      w p ≤ (if p=3 then 1 else 0)+w (1+p) := by
    by_cases ex : p=3
    · subst p; simp [w3]
    rw [if_neg ex,zero_add,wprime hp]
    split_ifs with markp
    · have bad := (of_decide_eq_true markp : p ≠ 2 ∧ p%3 ≠ 1).2
      have ne0 : p%3 ≠ 0 := fun e => ex ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
        (Nat.dvd_of_mod_eq_zero e)).symm
      have pay := wdiv (show 3 ∣ 1+p by omega) (by omega)
      rwa [w3] at pay
    · omega
  have nums (p : ℕ) (hp : p ∈ S) := (primes p hp).1.ne_zero
  have shifts (p : ℕ) (_ : p ∈ S) : 1+p ≠ 0 := by omega
  have hu : u ≠ 0 := by intro e; simp [e,Finset.prod_ne_zero_iff.mpr nums,hc.pos.ne'] at balance
  have hc0 := hc.pos.ne'
  have eq := congrArg w balance
  rw [wmul hu (Finset.prod_ne_zero_iff.mpr shifts),wprod _ _ shifts,
    wmul (by positivity : 2*(2^a*c) ≠ 0) (Finset.prod_ne_zero_iff.mpr nums),wprod _ _ nums,
    wmul (by decide) (by positivity),w2,wmul (by positivity) hc.pos.ne',wpow,zero_add,zero_add] at eq
  have payments := Finset.sum_le_sum (fun p hp => oneStep p (primes p hp).1 (primes p hp).2)
  rw [Finset.sum_add_distrib] at payments
  have once : (∑ p ∈ S, if p=3 then 1 else 0 : ℕ) ≤ 1 := by simp; split <;> omega
  have charge := lower a ha
  have seedBound := wdiv seed hu
  change w a ≤ w c
  omega

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ t ∈ c.primeFactors, 2 ≤ c.factorization t) →
    ∀ m : ℕ, ∃ L : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
    let b := 2^a*c
    let u := ∏ t ∈ b.primeFactors, (1+t^b.factorization t)
    5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
    (∀ t ∈ S, t.Prime ∧ ¬ t ∣ b) →
    u*(∏ t ∈ S, (1+t)) = (2*b)*(∏ t ∈ S, t) →
    a%2 = 1 → a.primeFactors.card = m → ¬ a.Prime →
    ∀ p r : ℕ, p ∈ S → r ∈ S → p*r ∣ 2^a+1 →
    let d := orderOf (-2 : ZMod p)
    1 < d → d < orderOf (-2 : ZMod r) →
    ∀ q ∈ d.primeFactors, q ≤ L

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ t ∈ c.primeFactors, 2 ≤ c.factorization t) →
    ∀ m L : ℕ, ∃ E : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
    let b := 2^a*c
    let u := ∏ t ∈ b.primeFactors, (1+t^b.factorization t)
    5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
    (∀ t ∈ S, t.Prime ∧ ¬ t ∣ b) →
    u*(∏ t ∈ S, (1+t)) = (2*b)*(∏ t ∈ S, t) →
    a%2 = 1 → a.primeFactors.card = m → ¬ a.Prime →
    ∀ p r : ℕ, p ∈ S → r ∈ S → p*r ∣ 2^a+1 →
    let d := orderOf (-2 : ZMod p)
    1 < d → d < orderOf (-2 : ZMod r) →
    ∀ q ∈ d.primeFactors, q ≤ L → q%3=1 → ¬ q ∣ 2^a+1 →
    q^2 ∣ d → d.factorization q ≤ E

private theorem numerator_factor {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    2^a + 1 ∣ ∏ q ∈ (2^a*c).primeFactors, (1 + q^(2^a*c).factorization q) := by
  have hc0 := hc.pos.ne'
  have hpow : (2:ℕ)^a ≠ 0 := by positivity
  have h2c : ¬ 2 ∣ c := by
    obtain ⟨j,hj⟩ := hc
    omega
  have hv : (2^a*c).factorization 2 = a := by
    rw [Nat.factorization_mul hpow hc0, Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd h2c,
      add_zero]
  have hm : 2 ∈ (2^a*c).primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_two, dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c, mul_ne_zero hpow hc0⟩
  simpa [hv, Nat.add_comm] using Finset.dvd_prod_of_mem
    (fun q : ℕ => 1+q^(2^a*c).factorization q) hm


/-- The odd order of -2 modulo a seed prime is half the order of 2, and
the seed prime is already a divisor at that odd index. -/
theorem odd_index {a p : ℕ} (odd : Odd a) (prime : p.Prime) (p2 : p ≠ 2)
    (hit : p ∣ 2^a+1) :
    let d := orderOf (-2 : ZMod p)
    d ∣ a ∧ Odd d ∧ orderOf (2 : ZMod p) = 2*d ∧ p ∣ 2^d+1 := by
  let inst : Fact p.Prime := ⟨prime⟩
  have zero := (ZMod.natCast_eq_zero_iff _ p).mpr hit
  push_cast at zero
  have power : (-2 : ZMod p)^a=1 := by rw [odd.neg_pow]; linear_combination -zero
  have div := orderOf_dvd_of_pow_eq_one power
  have od := Odd.of_dvd_nat odd div
  have sign : orderOf (-1 : ZMod p)=2 := by simp [orderOf_neg_one,ZMod.ringChar_zmod_n,p2]
  have cop : (orderOf (-1 : ZMod p)).Coprime (orderOf (-2 : ZMod p)) := by
    rw [sign]
    exact (Nat.coprime_two_right.mpr od).symm
  have ord := (Commute.all (-1 : ZMod p) (-2)).orderOf_mul_eq_mul_orderOf_of_coprime cop
  rw [sign,neg_mul_neg,one_mul] at ord
  refine ⟨div,od,ord,(ZMod.natCast_eq_zero_iff _ p).mp ?_⟩
  push_cast
  have full := pow_orderOf_eq_one (-2 : ZMod p)
  rw [od.neg_pow] at full
  linear_combination -full

/-- Lifting the exponent after removing the entire q-part of a yields an
extra factor of q in the seed. -/
theorem seed_valuation {q a : ℕ} (prime : q.Prime) (odd : Odd q) (hit : q ∣ 2^a+1) :
    1+a.factorization q ≤ (2^a+1).factorization q := by
  let inst : Fact q.Prime := ⟨prime⟩
  let v := a.factorization q
  let k := a/q^v
  have eq : k*q^v = a := Nat.div_mul_cancel (Nat.ordProj_dvd a q)
  have short : q ∣ 2^k+1 := by
    apply (ZMod.natCast_eq_zero_iff _ q).mp
    have h := (ZMod.natCast_eq_zero_iff _ q).mpr hit
    push_cast at h ⊢
    rw [← eq,pow_mul,ZMod.pow_card_pow] at h
    exact h
  have cop : ¬ q ∣ 2^k := fun bad => prime.not_dvd_one ((Nat.dvd_add_right bad).mp short)
  have lift := padicValNat.pow_add_pow (x:=2^k) (y:=1) odd short cop (odd.pow (n:=v))
  rw [one_pow,←pow_mul,eq,padicValNat.prime_pow] at lift
  have lo := one_le_padicValNat_of_dvd (by positivity : 2^k+1 ≠ 0) short
  rw [Nat.factorization_def (2^a+1) prime]
  change 1+v ≤ _
  omega

/-- Under the balance, a seed prime can use its core multiplicity and at
most one simple denominator. The extra factor from lifting pays the latter. -/
theorem core_valuation {q a c u : ℕ} {S : Finset ℕ} (hq : q.Prime) (qo : Odd q)
    (hc : Odd c) (primes : ∀ p ∈ S, p.Prime) (hit : q ∣ 2^a+1) (seed : 2^a+1 ∣ u)
    (balance : u*(∏ p ∈ S, (1+p)) = (2*(2^a*c))*∏ p ∈ S, p) :
    a.factorization q ≤ c.factorization q := by
  classical
  have nums (p : ℕ) (hp : p ∈ S) := (primes p hp).ne_zero
  have nz : 2*(2^a*c)*(∏ p ∈ S, p) ≠ 0 := mul_ne_zero (by have := hc.pos; positivity) (Finset.prod_ne_zero_iff.mpr nums)
  have total : 2^a+1 ∣ (2*(2^a*c))*∏ p ∈ S, p := balance ▸ seed.trans (dvd_mul_right _ _)
  have vals := (Nat.factorization_le_iff_dvd (by positivity : 2^a+1 ≠ 0) nz).mpr total q
  have q2 : q ≠ 2 := fun e => by subst q; revert qo; decide
  have two0 : (2:ℕ).factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun d => q2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp d))
  have pow0 : (2^a : ℕ).factorization q = 0 := by simp [Nat.factorization_pow,two0]
  have powerNZ : 2^a*c ≠ 0 := mul_ne_zero (by positivity) hc.pos.ne'
  rw [Nat.factorization_mul (mul_ne_zero (by decide : 2 ≠ 0) powerNZ) (Finset.prod_ne_zero_iff.mpr nums),
    Finsupp.add_apply,Nat.factorization_mul (by decide : 2 ≠ 0) powerNZ,Finsupp.add_apply,two0,zero_add,
    Nat.factorization_mul (by positivity : (2:ℕ)^a ≠ 0) hc.pos.ne',Finsupp.add_apply,pow0,zero_add,
    Nat.factorization_prod_apply nums] at vals
  have fs (p : ℕ) (hp : p ∈ S) : p.factorization q = if p=q then 1 else 0 := by
    split_ifs with e
    · subst p; exact hq.factorization_self
    · exact Nat.factorization_eq_zero_of_not_dvd fun d => e ((Nat.prime_dvd_prime_iff_eq hq (primes p hp)).mp d).symm
  have atMost : (∑ p ∈ S, p.factorization q) ≤ 1 := by
    rw [Finset.sum_congr rfl fs]
    simp
    split <;> omega
  have lift := seed_valuation hq qo hit
  omega

/-- A prime in the missing residue classes cannot occur more often than
the entire fixed-core budget. -/
theorem valuation_le_marked {a q : ℕ} (odd : Odd a) (hq : q.Prime) (qm : q%3 ≠ 1) :
    a.factorization q ≤ (a.primeFactorsList.filter (fun p => decide (p ≠ 2 ∧ p%3 ≠ 1))).length := by
  by_cases two : q=2
  · subst q
    rw [Nat.factorization_eq_zero_of_not_dvd odd.not_two_dvd_nat]
    exact Nat.zero_le _
  have count : (a.primeFactorsList.filter fun p => decide (p ≠ 2 ∧ p%3 ≠ 1)).count q ≤ _ := List.count_le_length
  simpa [Nat.primeFactorsList_count_eq, List.count_filter,two,qm] using count

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1.H2 := by
  classical
  intro h1 h2 c hc powerful m
  obtain ⟨L,baseBound⟩ := h1 c hc powerful m
  let P := max 2 L
  obtain ⟨E,exceptional⟩ := h2 c hc powerful m P
  let W := (c.primeFactorsList.filter (fun p => decide (p ≠ 2 ∧ p%3 ≠ 1))).length
  let V := (Finset.range (P+1)).sup (fun q => c.factorization q)
  let K := max (max 1 W) (max E V)
  let D := (P^K)^m
  let B := max 3 (2^D+1)
  refine ⟨B,?_⟩
  intro a S b u ha hcard domain primes bal amod count p r hp hr hit pm rm ne separate
  have ao := Nat.odd_iff.mpr amod
  have sd : 2^a+1 ∣ u := numerator_factor (by omega) hc
  have pr (s : ℕ) (sm : s ∈ S) : s.Prime ∧ 3 ≤ s := ⟨(primes s sm).1,(Finset.mem_Icc.mp (domain sm)).1⟩
  have budget := exponent_budget ao hc pr sd bal
  have work (p r : ℕ) (pm : p ∈ S) (rm : r ∈ S) (hit : p*r ∣ 2^a+1)
      (ascending : orderOf (-2 : ZMod p) < orderOf (-2 : ZMod r)) : p ≤ B := by
    let d := orderOf (-2 : ZMod p)
    let e := orderOf (-2 : ZMod r)
    have pp := (pr p pm).1
    have rp := (pr r rm).1
    obtain ⟨da,od,_,pd⟩ := odd_index ao pp (by have := (pr p pm).2; omega) ((dvd_mul_right p r).trans hit)
    obtain ⟨ea,oe,_,_⟩ := odd_index ao rp (by have := (pr r rm).2; omega) ((dvd_mul_left r p).trans hit)
    change d ∣ a at da
    change e ∣ a at ea
    change Odd d at od
    change Odd e at oe
    change d < e at ascending
    change p ∣ 2^d+1 at pd
    by_cases one : d=1
    · rw [one] at pd
      exact (Nat.le_of_dvd (by decide : 0 < 3) pd).trans (le_max_left ..)
    have dgt : 1 < d := by have := od.pos; omega
    have composite : ¬ a.Prime := by
      intro aPrime
      have same := ((Nat.dvd_prime aPrime).mp da).resolve_left one
      have ele := Nat.le_of_dvd ao.pos ea
      omega
    have allBases := baseBound a S ha hcard domain primes bal amod count composite p r pm rm hit dgt ascending
    have high (q : ℕ) (qm : q ∈ d.primeFactors) : d.factorization q ≤ K := by
      have qprime := Nat.prime_of_mem_primeFactors qm
      have qcap : q ≤ P := (allBases q qm).trans (le_max_right ..)
      have dv := (Nat.factorization_le_iff_dvd od.pos.ne' ao.pos.ne').mpr da q
      by_cases res : q%3=1
      · by_cases inSeed : q ∣ 2^a+1
        · have qo := Odd.of_dvd_nat od (Nat.dvd_of_mem_primeFactors qm)
          have val := core_valuation qprime qo hc (fun t ht => (primes t ht).1) inSeed sd bal
          have cv : c.factorization q ≤ V := Finset.le_sup (Finset.mem_range.mpr (by omega : q < P+1))
          exact (dv.trans (val.trans cv)).trans ((le_max_right E V).trans (le_max_right ..))
        · by_cases square : q^2 ∣ d
          · have small := exceptional a S ha hcard domain primes bal amod count composite p r pm rm hit
                dgt ascending q qm qcap res inSeed square
            exact small.trans ((le_max_left E V).trans (le_max_right ..))
          · have low : d.factorization q ≤ 1 := by
              have := (qprime.pow_dvd_iff_le_factorization od.pos.ne' (k:=2)).not.mp square
              omega
            exact low.trans ((le_max_left 1 W).trans (le_max_left ..))
      · have val := valuation_le_marked ao qprime res
        exact (dv.trans (val.trans budget)).trans ((le_max_right 1 W).trans (le_max_left ..))
    have cards : d.primeFactors.card ≤ m := count ▸ Finset.card_le_card (Nat.primeFactors_mono da ao.pos.ne')
    have P1 : 1 ≤ P := (by decide : 1 ≤ 2).trans (le_max_left ..)
    have cap : d ≤ D := calc
      d = ∏ q ∈ d.primeFactors, q^d.factorization q := (Nat.prod_factorization_pow_eq_self od.pos.ne').symm
      _ ≤ ∏ _q ∈ d.primeFactors, P^K := by
        apply Finset.prod_le_prod' (fun q qm => ?_)
        exact (Nat.pow_le_pow_left ((allBases q qm).trans (le_max_right ..)) _).trans
          (pow_le_pow_right₀ P1 (high q qm))
      _ = (P^K)^d.primeFactors.card := Finset.prod_const ..
      _ ≤ D := pow_le_pow_right₀ (one_le_pow₀ P1) cards
    exact (Nat.le_of_dvd (by positivity) pd).trans ((Nat.add_le_add_right
      (Nat.pow_le_pow_right (by decide : 0 < 2) cap) 1).trans (le_max_right ..))
  have op := (odd_index ao hp (by have := (pr p pm).2; omega) ((dvd_mul_right p r).trans hit)).2.2.1
  have orr := (odd_index ao hr (by have := (pr r rm).2; omega) ((dvd_mul_left r p).trans hit)).2.2.1
  rcases lt_trichotomy (orderOf (-2 : ZMod p)) (orderOf (-2 : ZMod r)) with h|h|h
  · exact (min_le_left ..).trans (work p r pm rm hit h)
  · exact (separate (op.trans ((congrArg (2*·) h).trans orr.symm))).elim
  · exact (min_le_right ..).trans (work r p rm pm (Nat.mul_comm p r ▸ hit) h)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1
