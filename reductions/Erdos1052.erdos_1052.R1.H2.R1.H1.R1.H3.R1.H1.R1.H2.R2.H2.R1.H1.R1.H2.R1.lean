import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R1
import Mathlib

/-! Primitive two-power successor chains for even binary recipients.
The valuation balance, three-adic saturation and factorial covering lemmas adapt the adjacent odd-exponent proof by @sobrien032 (PR 67581), with the parent reduction by @Aryan-Poonacha. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1
open Finset


theorem binary_balance {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h2 : 0 < padicValNat 2 n)
    (hq : 2 < q) :
    (2^(padicValNat 2 n)+1).factorization q +
      (∏ p ∈ n.primeFactors.erase 2, (1 + p^n.factorization p)).factorization q = n.factorization q := by
  have hv := Nat.factorization_def n Nat.prime_two
  have hmem : 2 ∈ n.primeFactors := Finsupp.mem_support_iff.mpr (by omega : n.factorization 2 ≠ 0)
  let f := fun p : ℕ => 1 + p^n.factorization p
  have nonzero (p : ℕ) : f p ≠ 0 := by dsimp [f]; positivity
  have tot : (∑ p ∈ n.primeFactors, (f p).factorization q) = n.factorization q := by
    rw [← Nat.factorization_prod_apply (fun p _ => nonzero p)]
    change (∏ p ∈ n.primeFactors, (1+p^n.factorization p)).factorization q = _
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn,
      Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply]
    simp [Nat.prime_two.factorization, show 2 ≠ q by omega]
  rw [← Finset.add_sum_erase _ _ hmem] at tot
  rw [Nat.factorization_prod_apply (fun p _ => nonzero p)]
  simpa only [f, hv, add_comm 1 (2^padicValNat 2 n)] using tot


theorem cover_prime_powers {u C L : ℕ} (hu : u ≠ 0) (hc : C ≠ 0)
    (h : ∀ r ∈ u.primeFactors, r ^ u.factorization r ∣ C ∨ r ^ u.factorization r ≤ L) :
    u ∣ C * L.factorial := by
  have hprod := mul_ne_zero hc (Nat.factorial_ne_zero L)
  apply (Nat.factorization_le_iff_dvd hu hprod).mp
  intro r
  by_cases he : u.factorization r = 0
  · simp [he]
  have hr : r ∈ u.primeFactors := Finsupp.mem_support_iff.mpr he
  have hp := Nat.prime_of_mem_primeFactors hr
  apply (hp.pow_dvd_iff_le_factorization hprod).mp
  rcases h r hr with hd | hb
  · exact hd.trans (dvd_mul_right C L.factorial)
  · exact (Nat.dvd_factorial (pow_pos hp.pos _) hb).trans (dvd_mul_left L.factorial C)


theorem saturated {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hq : q.Prime) (q2 : q≠2)
    (T : Finset ℕ) (g : ℕ→ℕ) (members : T ⊆ n.primeFactors)
    (cert : ∀ p∈T,q^(g p)∣p^n.factorization p+1) (full : ∑p∈T,g p=n.factorization q)
    {r : ℕ} (hr : r∈n.primeFactors) (fresh : r∉T) : ¬q∣r^n.factorization r+1 := by
  intro hd
  let f (p : ℕ) := if p=r then 1 else g p
  have total := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2.odd_charge_le
    hn hq q2 (insert r T) (insert_subset hr members) f (by
      intro p hp
      rcases mem_insert.mp hp with h|h
      · subst p; simpa [f] using hd
      · have diff : p≠r := by rintro rfl; exact fresh h
        simpa [f,diff] using cert p h)
  have old : ∑p∈T,f p=∑p∈T,g p := sum_congr rfl fun p hp => by
    have diff : p≠r := by rintro rfl; exact fresh hp
    simp [f,diff]
  rw [sum_insert fresh,old,full] at total
  simp [f] at total

theorem three_closed {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : n.factorization 3=5)
    (simple : ∀ p : ℕ, (p.Prime ∧ 5≤p ∧ n.factorization p=1) ↔
        p∈({5,7,11,13,17,19,23,31,37} : Finset ℕ))
    {r : ℕ} (hr : r∈n.primeFactors) (large : 37<r) : ¬3∣r^n.factorization r+1 := by
  let T : Finset ℕ := {5,11,17,23}
  let g (p : ℕ) := if p=17 then 2 else 1
  have sub : T⊆({5,7,11,13,17,19,23,31,37}:Finset ℕ) := by decide
  have one (p) (hp : p∈T) : n.factorization p=1 := ((simple p).mpr (sub hp)).2.2
  apply saturated hn Nat.prime_three (by decide) T g
  · intro p hp
    exact Finsupp.mem_support_iff.mpr (show n.factorization p≠0 by rw [one p hp]; decide)
  · intro p hp
    rw [one p hp,pow_one]
    simp only [T,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> decide
  · rw [h3]
    decide
  · exact hr
  · simp only [T,mem_insert,mem_singleton]
    omega

theorem odd_prime_residue {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : n.factorization 3=5)
    (simple : ∀ p : ℕ, (p.Prime ∧ 5≤p ∧ n.factorization p=1) ↔
        p∈({5,7,11,13,17,19,23,31,37} : Finset ℕ))
    {r : ℕ} (pr : r.Prime) (large : 37<r) (odd : n.factorization r%2=1) : r%3=1 := by
  have present : r∈n.primeFactors := Finsupp.mem_support_iff.mpr (show n.factorization r≠0 by omega)
  have misses := three_closed hn h3 simple present large
  have nr : r%3≠0 := by
    intro hz
    have eq := (Nat.dvd_prime pr).mp (Nat.dvd_of_mod_eq_zero hz)
    omega
  by_contra! bad
  have step : 3∣r+1 := by omega
  exact misses (step.trans (by simpa only [one_pow] using (Nat.odd_iff.mpr odd).nat_add_dvd_pow_add_pow r 1))


/-- The dyadic part of a component exponent gives a primitive successor independent
of its odd multiplier. Each odd prime recipient has the full order stated here. -/
theorem primitive_factor {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (pm : p ∈ n.primeFactors) (pc : p % 4 = 1) :
    let d := 2 ^ (n.factorization p).factorization 2
    let u := (p^d+1)/2
    2*u = p^d+1 ∧ Odd u ∧ u ∣ n ∧
    ∀ r ∈ u.primeFactors, r ≠ p ∧ orderOf (p : ZMod r) = 2*d ∧ 2*d ∣ r-1 := by
  let e := n.factorization p
  let k := e.factorization 2
  let d := 2^k
  let u := (p^d+1)/2
  change 2*u = p^d+1 ∧ Odd u ∧ u ∣ n ∧ _
  have he : e ≠ 0 := Finsupp.mem_support_iff.mp pm
  have hm : p^d ≡ 1 [MOD 4] := by
    have h : p ≡ 1 [MOD 4] := pc
    simpa using h.pow d
  have hmod : p^d % 4 = 1 := hm
  have hh : 2*u=p^d+1 := by dsimp only [u]; omega
  have oddU : Odd u := Nat.odd_iff.mpr (by omega)
  have oddM : Odd (ordCompl[2] e) :=
    Nat.odd_iff.mpr (by have := Nat.not_dvd_ordCompl Nat.prime_two he; omega)
  have split : d * (ordCompl[2] e) = e := Nat.ordProj_mul_ordCompl_eq_self _ _
  have div : p^d+1 ∣ p^e+1 := by
    conv_rhs => rw [←split,pow_mul]
    simpa only [one_pow] using oddM.nat_add_dvd_pow_add_pow (p^d) 1
  have prod := Finset.dvd_prod_of_mem (fun b : ℕ => 1+b^n.factorization b) pm
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at prod
  have un : u ∣ n := (Nat.mul_dvd_mul_iff_left (by decide : 0<2)).mp
    (hh ▸ div.trans (by simpa only [add_comm 1] using prod))
  refine ⟨hh,oddU,un,?_⟩
  intro r hr
  have rp := Nat.prime_of_mem_primeFactors hr
  have ru := Nat.dvd_of_mem_primeFactors hr
  have r2 : r ≠ 2 := by rintro rfl; change 2 ∣ u at ru; have := Nat.odd_iff.mp oddU; omega
  let : Fact r.Prime := ⟨rp⟩
  have hdiv : r ∣ p^d+1 := hh ▸ ru.trans (dvd_mul_left u 2)
  have hz := (ZMod.natCast_eq_zero_iff _ r).mpr hdiv
  push_cast at hz
  have minus : (p : ZMod r)^d = -1 := eq_neg_of_add_eq_zero_left hz
  have notone : (-1 : ZMod r) ≠ 1 := by
    intro bad
    have z : (2 : ZMod r) = 0 := by linear_combination -bad
    have rd := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using z)
    have := Nat.le_of_dvd (by decide : 0<2) rd
    have := rp.two_le
    omega
  have ord : orderOf (p : ZMod r) = 2*d := by
    have h := orderOf_eq_prime_pow (p:=2) (n:=k) (x:=(p:ZMod r))
      (fun h => notone (minus.symm.trans h)) (by rw [pow_succ,pow_mul,minus]; norm_num)
    simpa [d,pow_succ,mul_comm] using h
  have nonzero : (p:ZMod r) ≠ 0 := by
    intro z
    rw [z,zero_pow (by exact pow_ne_zero _ (by decide : (2:ℕ)≠0) : d≠0)] at minus
    exact (neg_ne_zero.mpr one_ne_zero) minus.symm
  refine ⟨?_,ord,ord ▸ ZMod.orderOf_dvd_card_sub_one nonzero⟩
  rintro rfl
  exact nonzero (ZMod.natCast_self _)

theorem upward_terminal (P : Finset ℕ) (edge : ℕ → ℕ → Prop) {q : ℕ}
    (start : q ∈ P) (rising : ∀ {a b}, edge a b → a < b)
    (closed : ∀ {a b}, a ∈ P → edge a b → b ∈ P) :
    ∃ p ∈ P, q ≤ p ∧ Relation.ReflTransGen edge q p ∧ ∀ s, ¬ edge p s := by
  classical
  let T := P.filter (Relation.ReflTransGen edge q)
  have qm : q∈T := mem_filter.mpr ⟨start,.refl⟩
  let p := T.max' ⟨q,qm⟩
  have pm : p∈T := T.max'_mem _
  obtain ⟨mem,reach⟩ := mem_filter.mp pm
  refine ⟨p,mem,T.le_max' q qm,reach,?_⟩
  intro s step
  have sm : s∈T := mem_filter.mpr ⟨closed mem step,reach.tail step⟩
  exact (not_lt_of_ge (T.le_max' s sm)) (rising step)

/-- A terminal with a large dyadic exponent forces high prime-power divisibility
of a Fermat quotient's numerator at a strictly smaller prime. -/
theorem terminal_capacity {p d u : ℕ} (hp : 2<p) (hd : 0<d) (hu : 0<u)
    (split : 2*u=p^d+1) (smaller : ∀ r∈u.primeFactors, r<p)
    (indices : ∀ r∈u.primeFactors, 2*d ∣ r-1) :
    d ≤ ∑ r ∈ u.primeFactors, u.factorization r ∧
    2*d*u.primeFactors.card ≤ p-2 ∧
    ∀ j : ℕ, j*(p-2)<2*d^2 → ∃ r∈u.primeFactors,
      r^(j+1) ∣ u ∧ r^(j+1) ∣ p^(r-1)-1 := by
  let T := u.primeFactors
  let w := ∑ r∈T, u.factorization r
  have mass : d≤w := by
    have h : u ≤ p^w := calc
      u = ∏ r∈T, r^u.factorization r := Nat.prod_primeFactors_pow_factorization hu.ne'
      _ ≤ ∏ r∈T, p^u.factorization r := Finset.prod_le_prod' fun r hr =>
        Nat.pow_le_pow_left (smaller r hr).le _
      _ = p^w := Finset.prod_pow_eq_pow_sum T _ p
    by_contra! low
    have inc : p^(w+1) ≤ p^d := Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_succ] at inc
    have high : 2*(p^w) ≤ (p^w)*p := by
      simpa only [mul_comm 2] using Nat.mul_le_mul_left (p^w) (show 2≤p by omega)
    omega
  have step : 0<2*d := by omega
  let slot := fun r : ℕ => (r-1)/(2*d)
  have exactSlot (r) (hr : r∈T) : slot r * (2*d) = r-1 :=
    Nat.div_mul_cancel (indices r hr)
  have fits : T.card ≤ (p-2)/(2*d) := by
    have count := Finset.card_le_card_of_injOn (s:=T) (t:=Finset.Icc 1 ((p-2)/(2*d))) slot (by
      intro r hr
      have repr := exactSlot r hr
      have rp := (Nat.prime_of_mem_primeFactors hr).two_le
      have lt := smaller r hr
      apply Finset.mem_Icc.mpr
      constructor
      · by_contra! h
        have eq : slot r=0 := by omega
        rw [eq,zero_mul] at repr
        omega
      · exact (Nat.le_div_iff_mul_le step).mpr (by omega)) (by
        intro a ha b hb eq
        have a2 := (Nat.prime_of_mem_primeFactors ha).two_le
        have b2 := (Nat.prime_of_mem_primeFactors hb).two_le
        have ma := exactSlot a ha
        have mb := exactSlot b hb
        rw [eq] at ma
        omega)
    simpa using count
  have capacity : 2*d*T.card ≤ p-2 := by
    simpa only [mul_comm T.card] using (Nat.le_div_iff_mul_le step).mp fits
  refine ⟨mass,capacity,?_⟩
  intro j heavy
  have high : ∃ r∈T, j+1 ≤ u.factorization r := by
    by_contra! thin
    have count : w ≤ T.card*j := calc
      w ≤ ∑ _r∈T, j := sum_le_sum fun r hr => by have := thin r hr; omega
      _ = T.card*j := by simp
    have lo := Nat.mul_le_mul_left (2*d) (mass.trans count)
    have hi := Nat.mul_le_mul_right j capacity
    rw [←mul_assoc] at lo
    rw [mul_comm j] at heavy
    nlinarith only [lo,hi,heavy]
  obtain ⟨r,hr,deep⟩ := high
  have m := ((Nat.prime_of_mem_primeFactors hr).pow_dvd_iff_le_factorization hu.ne').mpr deep
  refine ⟨r,hr,m,?_⟩
  let M := r^(j+1)
  have lift : M ∣ p^d+1 := split ▸ m.trans (dvd_mul_left u 2)
  have zero := (ZMod.natCast_eq_zero_iff _ M).mpr lift
  push_cast at zero
  have minus : (p : ZMod M)^d = -1 := eq_neg_of_add_eq_zero_left zero
  obtain ⟨k,hk⟩ := indices r hr
  have one : (p : ZMod M)^(r-1)=1 := by
    rw [hk,mul_comm 2 d,pow_mul,pow_mul,minus]
    simp
  change M ∣ p^(r-1)-1
  apply (ZMod.natCast_eq_zero_iff _ M).mp
  rw [Nat.cast_sub (by exact Nat.one_le_pow _ _ (by omega)),Nat.cast_pow,Nat.cast_one,one,sub_self]

/-- The exact multiplicity in a primitive successor is already visible at r-1. -/
theorem primitive_multiplicity {p d r u : ℕ} (hp : 1<p) (hd : 0<d) (hu : 0<u)
    (twice : 2*u=p^d+1) (rp : r.Prime) (r2 : 2<r) (ru : r∣u)
    (idx : 2*d∣r-1) : u.factorization r = (p^(r-1)-1).factorization r := by
  let : Fact r.Prime := ⟨rp⟩
  let x := p^d
  have xp : 1<x := Nat.one_lt_pow hd.ne' hp
  have plus : r∣x+1 := twice ▸ ru.trans (dvd_mul_left u 2)
  have no2 : ¬ r∣2 := fun h => (not_le_of_gt r2) (Nat.le_of_dvd (by decide) h)
  have neg : ¬r∣x-1 := by
    intro dv
    have diff := Nat.dvd_sub plus dv
    exact no2 (by simpa only [show x+1-(x-1)=2 by omega] using diff)
  have nx : ¬r∣x := fun v => rp.not_dvd_one ((Nat.dvd_add_left v).mp (by simpa only [add_comm x] using plus))
  have split : x^2-1=(x-1)*(x+1) := by
    have eq : x-1+1=x := by omega
    nlinarith [pow_two x,congrArg (fun t : ℕ => t*(x+1)) eq, Nat.sub_add_cancel (by exact Nat.one_le_pow _ _ (by omega) : 1≤x^2)]
  have divis : r ∣ x^2-1 := split ▸ plus.trans (dvd_mul_left _ _)
  obtain ⟨j,hj⟩ := idx
  have jp : 0<j := by
    by_contra! h
    have zero : j=0 := by omega
    rw [zero,mul_zero] at hj
    omega
  have jl : j≤r-1 := by
    have : j∣r-1 := ⟨2*d,by simpa only [mul_comm j] using hj⟩
    exact Nat.le_of_dvd (by omega) this
  have jfree : ¬r∣j := by intro dj; have := Nat.le_of_dvd jp dj; omega
  have val := padicValNat.pow_sub_pow (rp.odd_of_ne_two (by omega))
    (by exact Nat.one_lt_pow (by decide) xp : 1<x^2) divis (fun dv => nx (rp.dvd_of_dvd_pow dv)) jp.ne'
  rw [one_pow,padicValNat.eq_zero_of_not_dvd jfree,add_zero,split,
    padicValNat.mul (by omega) (by positivity),padicValNat.eq_zero_of_not_dvd neg,zero_add] at val
  change 2*u=x+1 at twice
  rw [←twice,padicValNat.mul (by decide) hu.ne',padicValNat.eq_zero_of_not_dvd no2,zero_add] at val
  have exponent : p^(r-1)=(x^2)^j := by dsimp [x]; rw [←pow_mul,←pow_mul,hj,mul_comm 2 d,mul_assoc]
  rw [Nat.factorization_def _ rp,Nat.factorization_def _ rp,exponent,val]

/-- For an odd divisor of 2^a+1 with 2 a quadratic residue, the modulus has
one more factor of two than the basic order argument supplies. -/
theorem binary_index {q a : ℕ} (qp : q.Prime) (q2 : q≠2) (res : q%8=1)
    (div : q∣2^a+1) : 4*(2^a.factorization 2) ∣ q-1 := by
  let : Fact q.Prime := ⟨qp⟩
  let k := a.factorization 2
  let m := ordCompl[2] a
  have split : m*2^k=a := (Nat.mul_comm ..).trans (Nat.ordProj_mul_ordCompl_eq_self a 2)
  obtain ⟨x,hx⟩ := (ZMod.exists_sq_eq_two_iff q2).mpr (Or.inl res)
  let b := x^m
  have z := (ZMod.natCast_eq_zero_iff _ q).mpr div
  push_cast at z
  have square : x^2=2 := by simpa [pow_two] using hx.symm
  have eql : b^(2^(k+1))=(2:ZMod q)^a := by
    dsimp [b]
    rw [←pow_mul,pow_succ]
    rw [show m*(2^k*2)=2*(m*2^k) by ring,pow_mul,square,split]
  have dvd : q∣b.val^(2^(k+1))+1 := (ZMod.natCast_eq_zero_iff _ q).mp (by
    push_cast
    rw [ZMod.natCast_zmod_val,eql]
    exact z)
  obtain ⟨t,form⟩ := Nat.pow_pow_add_primeFactors_one_lt qp q2 dvd
  refine ⟨t,?_⟩
  change q-1=4*2^k*t
  rw [form]
  simp only [Nat.add_sub_cancel]
  ring


/-- Even terminal along an increasing primitive-successor chain. -/
def H1 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ,
    let e := n.factorization
    let d := fun p : ℕ => 2 ^ (e p).factorization 2
    let u := fun p : ℕ => (p ^ d p + 1) / 2
    let edge := fun p r : ℕ => p < r ∧ e p % 2 = 0 ∧ r.Prime ∧ r ∣ u p
    Erdos1052.IsUnitaryPerfect n → 24 ≤ padicValNat 2 n → e 3 = 5 → 61^2 ∣ n →
    4 ∣ padicValNat 2 n →
    (∀ p : ℕ, (p.Prime ∧ 5 ≤ p ∧ e p = 1) ↔ p ∈ ({5,7,11,13,17,19,23,31,37} : Finset ℕ)) →
    ∀ q : ℕ, q.Prime → 37 < q → q % 8 = 1 → e q % 2 = 0 →
    (2^(padicValNat 2 n)+1).factorization q % 2 = 1 → 4*d 2 ∣ q-1 →
    (∏ p ∈ n.primeFactors.erase 2, (1 + p^e p)).factorization q % 2 = 1 →
    ∀ p : ℕ, p.Prime → 37 < p → Relation.ReflTransGen edge q p →
    (∀ s ∈ (u p).primeFactors, s < p) →
    p % 4 = 1 → e p % 2 = 0 → 2 * d p < p →
    d p ≤ ∑ r ∈ (u p).primeFactors, (u p).factorization r →
    2*d p*(u p).primeFactors.card ≤ p-2 →
    (∀ j : ℕ, j*(p-2)<2*(d p)^2 → ∃ r∈(u p).primeFactors,
      r^(j+1) ∣ u p ∧ r^(j+1) ∣ p^(r-1)-1) →
    ∀ r : ℕ, r.Prime → (r = 29 ∨ 37 < r) → r < p → 2 ≤ e r →
      r ∣ u p → orderOf (p : ZMod r) = 2 * d p → 2 * d p ∣ r-1 →
      (u p).factorization r = (p^(r-1)-1).factorization r → r ^ (u p).factorization r ≤ L


/-- Odd terminal reached from an even predecessor. -/
def H2 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ,
    let e := n.factorization
    let d := fun p : ℕ => 2 ^ (e p).factorization 2
    let u := fun p : ℕ => (p ^ d p + 1) / 2
    let edge := fun p r : ℕ => p < r ∧ e p % 2 = 0 ∧ r.Prime ∧ r ∣ u p
    Erdos1052.IsUnitaryPerfect n → 24 ≤ padicValNat 2 n → e 3 = 5 → 61^2 ∣ n →
    4 ∣ padicValNat 2 n →
    (∀ p : ℕ, (p.Prime ∧ 5 ≤ p ∧ e p = 1) ↔ p ∈ ({5,7,11,13,17,19,23,31,37} : Finset ℕ)) →
    ∀ q : ℕ, q.Prime → 37 < q → q % 8 = 1 → e q % 2 = 0 →
    (2^(padicValNat 2 n)+1).factorization q % 2 = 1 → 4*d 2 ∣ q-1 →
    (∏ p ∈ n.primeFactors.erase 2, (1 + p^e p)).factorization q % 2 = 1 →
    ∀ p : ℕ, p.Prime → 37 < p → Relation.ReflTransGen edge q p →
    (∀ s ∈ (u p).primeFactors, s < p) →
    p % 12 = 1 → e p % 2 = 1 →
    (∃ t, Relation.ReflTransGen edge q t ∧ edge t p ∧ orderOf (t : ZMod p) = 2*d t) →
    ∀ r : ℕ, r.Prime → (r = 29 ∨ 37 < r) → r < p → 2 ≤ e r →
      r ∣ (p+1)/2 → orderOf (p : ZMod r) = 2 →
      ((p+1)/2).factorization r = (p^(r-1)-1).factorization r → r ^ ((p+1)/2).factorization r ≤ L

/-- Bounding the repeated prime powers at the smaller recipients of either
kind of terminal bounds the original even-exponent prime. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R1.H2 := by
  classical
  rintro ⟨L₁,h₁⟩ ⟨L₂,h₂⟩
  let C := (37:ℕ).factorial * 3^5
  let L := max L₁ L₂
  refine ⟨2*(C*L.factorial),?_⟩
  intro n hn ha h3 h61 h4 simple q qp qbig qm qe incoming
  let e := n.factorization
  let d := fun p : ℕ => 2^(e p).factorization 2
  let u := fun p : ℕ => (p^d p+1)/2
  let edge := fun p r : ℕ => p<r ∧ e p%2=0 ∧ r.Prime ∧ r∣u p
  let P := n.primeFactors.filter (fun p => p%4=1)
  have balance := binary_balance hn (q:=q) (by omega) (by omega)
  have binary : (2^(padicValNat 2 n)+1).factorization q % 2 = 1 := by omega
  have index : 4*d 2 ∣ q-1 := by
    have dv := (qp.dvd_iff_one_le_factorization (by positivity : 2^(padicValNat 2 n)+1≠0)).mpr
      (show 1≤(2^(padicValNat 2 n)+1).factorization q by omega)
    simpa only [d,e,Nat.factorization_def n Nat.prime_two] using binary_index qp (by omega) qm dv
  have qin : q∈P := mem_filter.mpr
    ⟨Finsupp.mem_support_iff.mpr (show n.factorization q ≠ 0 by omega),by omega⟩
  have dyEven {p : ℕ} (pp : p∈n.primeFactors) (even : e p%2=0) : 2∣d p := by
    have ez : e p ≠ 0 := Finsupp.mem_support_iff.mp pp
    have pos := Nat.prime_two.factorization_pos_of_dvd ez (Nat.dvd_of_mod_eq_zero even)
    exact dvd_pow_self 2 pos.ne'
  have stepFacts {p r : ℕ} (pm : p∈P) (step : edge p r) :
      r∈P ∧ orderOf (p : ZMod r) = 2*d p := by
    obtain ⟨pp,pc⟩ := mem_filter.mp pm
    obtain ⟨lt,even,rp,div⟩ := step
    obtain ⟨hh,_,un,orders⟩ := primitive_factor hn pp pc
    have up : 0 < u p := by change 2*u p=p^d p+1 at hh; omega
    have recipientMem := Nat.mem_primeFactors.mpr ⟨rp,div,up.ne'⟩
    obtain ⟨_,ord,sub⟩ := orders r recipientMem
    have four : 4∣r-1 := (Nat.mul_dvd_mul_left 2 (dyEven pp even)).trans sub
    have rp2 := rp.two_le
    exact ⟨mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨rp,div.trans un,hn.2.ne'⟩,by omega⟩,ord⟩
  obtain ⟨p,pm,large,reach,stop⟩ := upward_terminal P edge qin
    (fun h => h.1) (fun mem h => (stepFacts mem h).1)
  obtain ⟨pp,pc⟩ := mem_filter.mp pm
  have pp' := Nat.prime_of_mem_primeFactors pp
  have pbig : 37<p := by omega
  obtain ⟨hh,uo,un,orders⟩ := primitive_factor hn pp pc
  change 2*u p=p^d p+1 at hh
  change Odd (u p) at uo
  change u p ∣ n at un
  have dp : 0<d p := pow_pos (by decide : 0<2) _
  have ple : p≤p^d p := le_self_pow₀ (by omega) dp.ne'
  have up : 1<u p := by omega
  have dOne (odd : e p%2=1) : d p=1 := by
    simp only [d,Nat.factorization_eq_zero_of_not_dvd (show ¬2∣e p by omega),pow_zero]
  have smaller (r) (hr : r∈(u p).primeFactors) : r<p := by
    obtain ⟨diff,_,_⟩ := orders r hr
    have rp := Nat.prime_of_mem_primeFactors hr
    have ru := Nat.dvd_of_mem_primeFactors hr
    by_cases even : e p%2=0
    · by_contra! le
      exact stop r ⟨by omega,even,rp,ru⟩
    · have one := dOne (by omega)
      rw [one,pow_one] at hh
      have := Nat.le_of_dvd (by omega : 0<u p) ru
      omega
  obtain ⟨mass,slots,depth⟩ := terminal_capacity (by omega : 2<p) dp (by omega : 0<u p)
    hh smaller (fun r hr => (orders r hr).2.2)
  have bounded (r) (hr : r∈(u p).primeFactors) (rc : r=29 ∨ 37<r) (er : 2≤e r) :
      r^(u p).factorization r ≤ L := by
    have rp := Nat.prime_of_mem_primeFactors hr
    have ru := Nat.dvd_of_mem_primeFactors hr
    obtain ⟨_,order,div⟩ := orders r hr
    have rlarge : 2<r := by rcases rc with h|h <;> omega
    have eqVal := primitive_multiplicity (by omega : 1<p) dp (by omega : 0<u p) hh rp rlarge ru div
    by_cases even : e p%2=0
    · obtain ⟨s,sm⟩ := Nat.nonempty_primeFactors.mpr up
      obtain ⟨_,_,ds⟩ := orders s sm
      have sp := (Nat.prime_of_mem_primeFactors sm).two_le
      have l := Nat.le_of_dvd (show 0<s-1 by omega) ds
      have sp' := smaller s sm
      have dlt : 2*d p < p := by
        change 2*d p ≤ s - 1 at l
        omega
      exact (h₁ n hn ha h3 h61 h4 simple q qp qbig qm qe binary index incoming p pp' pbig reach
        smaller pc even dlt mass slots depth r rp rc (smaller r hr) er ru order div eqVal).trans
        (le_max_left ..)
    · have odd : e p%2=1 := by omega
      have res := odd_prime_residue hn h3 simple pp' pbig odd
      have prev : ∃ t, Relation.ReflTransGen edge q t ∧ edge t p ∧
          orderOf (t : ZMod p) = 2*d t := by
        rcases reach.cases_tail with eq|⟨t,rt,st⟩
        · subst p; change e q%2=0 at qe; omega
        · have tin : t∈P := by
            clear st
            induction rt with
            | refl => exact qin
            | tail _ last ih => exact (stepFacts ih last).1
          exact ⟨t,rt,st,(stepFacts tin st).2⟩
      have spec : u p=(p+1)/2 := by simp only [u,dOne odd,pow_one]
      have or2 : orderOf (p : ZMod r)=2 := by
        change orderOf (p : ZMod r)=2*d p at order
        simpa only [dOne odd,mul_one] using order
      rw [spec] at ru eqVal ⊢
      exact (h₂ n hn ha h3 h61 h4 simple q qp qbig qm qe binary index incoming p pp' pbig reach
        smaller (by omega) odd prev r rp rc (smaller r hr) er ru or2 eqVal).trans (le_max_right ..)
  have coverage := cover_prime_powers (u:=(u p)) (C:=C) (L:=L) (by omega)
    (by dsimp [C]; positivity) (by
      intro r hr
      have rp := Nat.prime_of_mem_primeFactors hr
      have ru := Nat.dvd_of_mem_primeFactors hr
      have er : 0<e r := rp.factorization_pos_of_dvd hn.2.ne' (ru.trans un)
      have le := (Nat.factorization_le_iff_dvd (show u p≠0 by omega) hn.2.ne').mpr un r
      change (u p).factorization r≤e r at le
      have r2 : r≠2 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr uo) (even_iff_two_dvd.mpr ru)
      by_cases is3 : r=3
      · subst r
        change e 3=5 at h3
        exact Or.inl ((pow_dvd_pow 3 (le.trans h3.le)).trans (dvd_mul_left _ _))
      have five : 5≤r := by
        have rt := rp.two_le
        have nf : r≠4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) rp
        omega
      by_cases is1 : e r=1
      · have sm := (simple r).mp ⟨rp,five,is1⟩
        simp only [mem_insert,mem_singleton] at sm
        have maxr : r≤37 := by omega
        exact Or.inl ((pow_dvd_pow r (le.trans is1.le)).trans (by
          rw [pow_one]; exact (Nat.dvd_factorial rp.pos maxr).trans (dvd_mul_right _ _)))
      · right
        apply bounded r hr _ (by omega)
        by_cases big : 37<r
        · exact Or.inr big
        · have table : ∀ t : Fin 38, (t:ℕ).Prime → 5≤(t:ℕ) → (t:ℕ)=29 ∨
              (t:ℕ) ∈ ({5,7,11,13,17,19,23,31,37}:Finset ℕ) := by decide
          rcases table ⟨r,by omega⟩ rp five with eq|mem
          · exact Or.inl eq
          · exact False.elim (is1 ((simple r).mpr mem).2.2))
  have cap := Nat.le_of_dvd (show 0<C*L.factorial by dsimp [C]; positivity) coverage
  omega


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1
