import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H2_R1
import Mathlib

/-! The dyadic component on the repeated-five branch has successor 4^u+1,
where u is odd and coprime to five. For each prime power l^i dividing u,
the corresponding alternating geometric sum furnishes a prime of order
exactly l^i for -4. Distinct layers require distinct primes. If l is a
quadratic nonresidue modulo five, a prime with odd multiplicity in the
layer can be chosen in class 13 or 17 modulo twenty.

The first open step bounds witnesses of prime order. The second bounds
the number of eligible primes of higher l-power order separately for
each fixed l. Their combination first bounds the primes in u, then the
multiplicity of each, and hence u itself. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H2_R1_H3_R2
open Finset

private theorem layer_identity {x : ℕ} (hx : 1 ≤ x) (t : ℕ) :
    (x+1)*(1+(x-1)*x*∑ i ∈ range t, (x^2)^i) = x^(2*t+1)+1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [sum_range_succ] at ih ⊢
    rw [show 2*(t+1)+1=(2*t+1)+2 by omega,pow_add]
    have hsub := Nat.sub_add_cancel hx
    rw [← pow_mul]
    have p : x^(2*t+1)=x^(2*t)*x := pow_succ ..
    nlinarith [congrArg (fun y : ℕ => y*(x+1)*x*x^(2*t)) hsub]

private theorem layer_mod {x t r : ℕ} (hx : 1 ≤ x) (h : (x : ZMod r) = -1) :
    (((1+(x-1)*x*∑ i ∈ range t, (x^2)^i) : ℕ) : ZMod r) = (2*t+1 : ℕ) := by
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_sub hx,Nat.cast_sum,
    Nat.cast_pow,h,neg_one_sq,one_pow,sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat]
  ring

private theorem residue_prime {w : ℕ} (h : w%5=2 ∨ w%5=3) :
    ∃ q ∈ w.primeFactors, (q%5=2 ∨ q%5=3) ∧ Odd (w.factorization q) := by
  have nz : w ≠ 0 := by omega
  have wz : (w : ZMod 5)^2 ≠ 1 := by
    have hw : (w : ZMod 5) = ((w%5 : ℕ) : ZMod 5) := by simp
    rw [hw]; rcases h with h|h <;> rw [h] <;> decide
  by_contra! no
  apply wz
  have hp := congrArg (fun v : ℕ => ((v : ZMod 5)^2)) (Nat.prod_primeFactors_pow_factorization nz)
  push_cast at hp
  rw [hp, ← Finset.prod_pow]
  apply prod_eq_one
  intro q hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have c : (q : ZMod 5) = ((q%5 : ℕ) : ZMod 5) := by simp
  have h0 : q%5 ≠ 0 := by
    intro hq0
    have h5 := (Nat.dvd_of_mod_eq_zero hq0).trans hd
    have := Nat.mod_eq_zero_of_dvd h5; omega
  by_cases hn : q%5=2 ∨ q%5=3
  · have even := Nat.not_odd_iff_even.mp (no q hq hn)
    obtain ⟨v,hv⟩ := even
    have h4 : (q : ZMod 5)^4=1 := by rw [c]; rcases hn with h|h <;> rw [h] <;> decide
    rw [← pow_mul,show w.factorization q*2=4*v by omega,pow_mul,h4,one_pow]
  · have hsq : (q : ZMod 5)^2=1 := by
      rw [c]; have hm := Nat.mod_lt q (by decide : 0 < 5)
      rcases (by omega : q%5=1 ∨ q%5=4) with h|h <;> rw [h] <;> decide
    rw [← pow_mul,Nat.mul_comm,pow_mul,hsq,one_pow]

/-- Each prime-power layer introduces a prime of exact order. At nonresidue
layers modulo five, choose the prime in one of two classes modulo twenty and
with odd multiplicity. -/
theorem primitive_layer {l : ℕ} (hl : l.Prime) (hlodd : Odd l) (hl5 : l ≠ 5) (j : ℕ) :
    ∃ q : ℕ, q.Prime ∧ q%4=1 ∧ q ∣ 4^(l^(j+1))+1 ∧
      orderOf (-4 : ZMod q)=l^(j+1) ∧
      ((l%5=2 ∨ l%5=3) → (q%20=13 ∨ q%20=17) ∧ Odd ((4^(l^(j+1))+1).factorization q)) := by
  let m := l^j
  let x := 4^m
  obtain ⟨t, ht⟩ := hlodd
  have hlt : l=2*t+1 := by omega
  have hx : 1 ≤ x := Nat.one_le_pow _ _ (by decide : 0 < 4)
  have hm : Odd m := Odd.pow (show Odd l from ⟨t,ht⟩)
  have big : 4^(l^(j+1))+1=(x+1)*(1+(x-1)*x*∑ i ∈ range t, (x^2)^i) := by
    rw [layer_identity hx,← hlt, pow_succ l j,pow_mul]
  have x5 : (x : ZMod 5) = -1 := by
    dsimp [x]; push_cast; rw [show (4 : ZMod 5) = -1 by decide, hm.neg_one_pow]
  have w5 : (1+(x-1)*x*∑ i ∈ range t, (x^2)^i) ≡ l [MOD 5] := (ZMod.natCast_eq_natCast_iff ..).mp (by rw [hlt]; exact layer_mod hx x5)
  obtain ⟨q,hq,marked⟩ : ∃ q ∈ ((1+(x-1)*x*∑ i ∈ range t, (x^2)^i)).primeFactors, (l%5=2 ∨ l%5=3) →
      (q%5=2 ∨ q%5=3) ∧ Odd (((1+(x-1)*x*∑ i ∈ range t, (x^2)^i)).factorization q) := by
    by_cases hnr : l%5=2 ∨ l%5=3
    · obtain ⟨q,hq,rest⟩ := residue_prime (w := (1+(x-1)*x*∑ i ∈ range t, (x^2)^i)) (by change (1+(x-1)*x*∑ i ∈ range t, (x^2)^i) % 5 = l%5 at w5; omega)
      exact ⟨q,hq,fun _ => rest⟩
    · have xlarge : 1 < x := Nat.one_lt_pow (pow_ne_zero _ hl.ne_zero) (by decide)
      have hgt : x < x^l := by
        simpa only [pow_one] using Nat.pow_lt_pow_right xlarge hl.one_lt
      have wgt : 1 < (1+(x-1)*x*∑ i ∈ range t, (x^2)^i) := by
        have eq := layer_identity (x := x) hx t
        rw [←hlt] at eq
        by_contra! small
        interval_cases (1+(x-1)*x*∑ i ∈ range t, (x^2)^i) <;> simp at eq; omega
      obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd wgt.ne'
      exact ⟨q,Nat.mem_primeFactors.mpr ⟨hq,hd,by omega⟩,fun h => (hnr h).elim⟩
  have prime := Nat.prime_of_mem_primeFactors hq
  let _ : Fact q.Prime := ⟨prime⟩
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdB : q ∣ 4^(l^(j+1))+1 := big ▸ hd.mul_left _
  have hq2 : q ≠ 2 := by
    rintro rfl
    have pe : 0 < l^(j+1) := pow_pos hl.pos _
    have h4 := dvd_pow_self 4 pe.ne'
    omega
  have ql : q ≠ l := by
    rintro rfl
    have hfer (k : ℕ) : (4 : ZMod q)^(q^k)=4 := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ,pow_mul,ih,ZMod.pow_card]
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr hdB
    push_cast at z
    rw [hfer] at z
    have h5 : q ∣ 5 := (ZMod.natCast_eq_zero_iff 5 q).mp (by norm_num at z ⊢; exact z)
    have eq := (Nat.prime_dvd_prime_iff_eq prime (by decide : Nat.Prime 5)).mp h5
    omega
  have qbase : ¬ q ∣ x+1 := by
    intro hb
    have xq := (ZMod.natCast_eq_zero_iff _ _).mpr hb
    push_cast at xq
    have h := layer_mod (t := t) hx (show (x : ZMod q) = -1 by linear_combination xq)
    rw [← hlt,(ZMod.natCast_eq_zero_iff _ _).mpr hd] at h
    exact ql ((Nat.prime_dvd_prime_iff_eq prime hl).mp ((ZMod.natCast_eq_zero_iff l q).mp h.symm))
  have hdZ := (ZMod.natCast_eq_zero_iff _ _).mpr hdB
  push_cast at hdZ
  have oddL : Odd (l^(j+1)) := Odd.pow ⟨t,ht⟩
  have power : (-4 : ZMod q)^(l^(j+1)) = 1 := by
    rw [oddL.neg_pow]; linear_combination -hdZ
  have prev : (-4 : ZMod q)^m ≠ 1 := by
    rw [hm.neg_pow]
    intro eq
    apply qbase
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    dsimp [x]; push_cast
    linear_combination -eq
  have ord : orderOf (-4 : ZMod q)=l^(j+1) := by
    obtain ⟨b,hb,eq⟩ := (Nat.dvd_prime_pow hl).mp (orderOf_dvd_of_pow_eq_one power)
    have top : b = j+1 := by
      by_contra hn
      exact prev ((orderOf_dvd_iff_pow_eq_one.mp (eq ▸ pow_dvd_pow l (by omega : b≤j))))
    simpa [top] using eq
  have q4 : q%4 ≠ 3 := by
    apply ZMod.mod_four_ne_three_of_sq_eq_neg_one (y := (2 : ZMod q)^(l^(j+1)))
    rw [← pow_mul,Nat.mul_comm,pow_mul,show (2 : ZMod q)^2=4 by norm_num]
    linear_combination hdZ
  have qodd := prime.odd_of_ne_two hq2
  obtain ⟨s,hs⟩ := qodd
  refine ⟨q,prime,by omega,hdB,ord,?_⟩
  intro hnr
  obtain ⟨hr,ho⟩ := marked hnr
  refine ⟨by omega,?_⟩
  rwa [big,Nat.factorization_mul (by omega) (by intro eq; rw [eq] at hq; simp at hq),
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd qbase,zero_add]

/-- Transport the witness for a prime-power layer to the full even component. -/
theorem seed_witness {u l : ℕ} (hu : Odd u) (hl : l.Prime) (ho : Odd l) (h5 : l ≠ 5)
    (j : ℕ) (div : l^(j+1) ∣ u) :
    ∃ q ∈ (4^u+1).primeFactors, q%4=1 ∧ orderOf (-4 : ZMod q)=l^(j+1) ∧
      ((l%5=2 ∨ l%5=3) → (q%20=13 ∨ q%20=17) ∧ Odd ((4^(l^(j+1))+1).factorization q) ∧
        (q ∣ u ∨ Odd ((4^u+1).factorization q))) := by
  obtain ⟨v,hv⟩ := div
  obtain ⟨q,hq,hr,hd,hord,extra⟩ := primitive_layer hl ho h5 j
  have hov : Odd v := (Nat.odd_mul.mp (hv ▸ hu)).2
  have hb : 4^(l^(j+1))+1 ∣ 4^u+1 := by
    rw [hv,pow_mul]
    simpa only [one_pow] using hov.nat_add_dvd_pow_add_pow (4^(l^(j+1))) 1
  refine ⟨q,Nat.mem_primeFactors.mpr ⟨hq,hd.trans hb,by positivity⟩,hr,hord,?_⟩
  intro hnr
  obtain ⟨hc,hm⟩ := extra hnr
  refine ⟨hc,hm,?_⟩
  by_cases qu : q ∣ u
  · exact Or.inl qu
  · right
    have eqv : v.factorization q=0 := Nat.factorization_eq_zero_of_not_dvd (fun hdv => qu (hv ▸ hdv.mul_left _))
    have qo := hq.odd_of_ne_two (by omega)
    let _ : Fact q.Prime := ⟨hq⟩
    have hx : ¬ q ∣ 4^(l^(j+1)) := fun hdiv => hq.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_right hdiv).mp hd))
    have lift := padicValNat.pow_add_pow (p := q) (x := 4^(l^(j+1))) (y := 1) qo hd hx hov
    rw [one_pow,← pow_mul,← hv,← Nat.factorization_def _ hq,← Nat.factorization_def _ hq,
      ← Nat.factorization_def _ hq,eqv,add_zero] at lift
    rwa [lift]

/-- Every prime produced by a layer divides the unitary-perfect number itself. -/
theorem seed_prime_in_support {n u q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n=2*u) (hu : Odd u) (hq : q ∈ (4^u+1).primeFactors)
    (hr : q%4=1) : q ∈ n.primeFactors := by
  have prime := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hfac : n.factorization 2=2*u := (Nat.factorization_def n Nat.prime_two).trans ha
  have hpos : 0 < n.factorization 2 := by obtain ⟨t,ht⟩ := hu; omega
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,Nat.dvd_of_factorization_pos hpos.ne',hn.2.ne'⟩
  have hcomp := dvd_prod_of_mem (fun p => 1+p^n.factorization p) two
  rw [R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn,hfac,pow_mul,show (2:ℕ)^2=4 by decide,Nat.add_comm 1] at hcomp
  have qn := (prime.dvd_mul.mp (hd.trans hcomp)).resolve_left (fun h =>
    (show q ≠ 2 by omega) ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h))
  exact Nat.mem_primeFactors.mpr ⟨prime,qn,hn.2.ne'⟩

/-- Every higher power of a fixed l produces a distinct seed prime with
l-power order. In the two nonresidue classes the witness is restricted
further by its residue and the parity of its valuation in its own layer. -/
theorem layer_count {u l : ℕ} (hu : Odd u) (hl : l.Prime) (ho : Odd l) (h5 : l ≠ 5) :
    u.factorization l ≤ 1 + ((4^u+1).primeFactors.filter (fun q =>
      let d := orderOf (-4 : ZMod q)
      q%4=1 ∧ d.primeFactors={l} ∧ l<d ∧
      ((l%5=2 ∨ l%5=3) → (q%20=13 ∨ q%20=17) ∧ Odd ((4^d+1).factorization q) ∧
        (q ∣ u ∨ Odd ((4^u+1).factorization q))))).card := by
  classical
  let T := (4^u+1).primeFactors.filter (fun q =>
    let d := orderOf (-4 : ZMod q)
    q%4=1 ∧ d.primeFactors={l} ∧ l<d ∧
    ((l%5=2 ∨ l%5=3) → (q%20=13 ∨ q%20=17) ∧ Odd ((4^d+1).factorization q) ∧
        (q ∣ u ∨ Odd ((4^u+1).factorization q))))
  let J := range (u.factorization l - 1)
  have witnesses (j : ℕ) (hj : j ∈ J) : ∃ q ∈ T, orderOf (-4 : ZMod q)=l^(j+2) := by
    have le := mem_range.mp hj
    have hdiv := (hl.pow_dvd_iff_le_factorization (by obtain ⟨v,hv⟩ := hu; omega : u ≠ 0)).mpr (by omega : j+2 ≤ u.factorization l)
    obtain ⟨q,hq,hr,ord,hmark⟩ := seed_witness hu hl ho h5 (j+1) hdiv
    refine ⟨q,mem_filter.mpr ⟨hq,?_⟩,ord⟩
    dsimp only
    rw [ord]
    exact ⟨hr,Nat.primeFactors_prime_pow (by omega) hl,by
      simpa only [pow_one] using Nat.pow_lt_pow_right hl.one_lt (by omega : 1<j+1+1),hmark⟩
  choose f hf using witnesses
  let g (j : ℕ) := if hj : j ∈ J then f j hj else 0
  have c : J.card ≤ T.card := by
    apply card_le_card_of_injOn g
    · intro j hj; simpa [g,show j ∈ J from hj] using (hf j hj).1
    · intro i hi j hj eq
      have fi := (hf i hi).2
      have fj := (hf j hj).2
      have e : f i hi=f j hj := by simpa [g,show i∈J from hi,show j∈J from hj] using eq
      rw [e,fj] at fi
      have powinj := (Nat.pow_right_injective hl.one_lt) fi
      omega
  rw [show J.card=u.factorization l-1 from card_range _] at c
  change u.factorization l ≤ 1+T.card
  omega

/-- Only primitive witnesses for the first layer (order l prime) are bounded. -/
def H1 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    padicValNat 2 n % 4 = 2 →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    5 ∣ 2 ^ padicValNat 2 n + 1 → 5 ∣ n → ¬ 3 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 4 = 1) →
    5^2 ∣ n → padicValNat 2 n % 20 ≠ 10 →
    (∃ q ∈ n.primeFactors.erase 2, q ≠ 5 ∧ 5 ∣ 1 + q^n.factorization q) →
    ∀ q ∈ n.primeFactors, q ∈ (2 ^ padicValNat 2 n + 1).primeFactors →
      let d := orderOf (-4 : ZMod q)
      q%4=1 → d.Prime →
      ((d%5=2 ∨ d%5=3) → (q%20=13 ∨ q%20=17) ∧ Odd ((4^d+1).factorization q) ∧
        (q ∣ padicValNat 2 n/2 ∨ Odd ((2^padicValNat 2 n+1).factorization q))) → q≤B

/-- For each fixed prime l, bound the number of higher layers' eligible
witnesses. The bound may depend on l. -/
def H2 : Prop := ∀ l : ℕ, ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    padicValNat 2 n % 4 = 2 →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    5 ∣ 2 ^ padicValNat 2 n + 1 → 5 ∣ n → ¬ 3 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 4 = 1) →
    5^2 ∣ n → padicValNat 2 n % 20 ≠ 10 →
    (∃ q ∈ n.primeFactors.erase 2, q ≠ 5 ∧ 5 ∣ 1 + q^n.factorization q) →
    (((2 ^ padicValNat 2 n + 1).primeFactors).filter (fun q =>
      let d := orderOf (-4 : ZMod q)
      q%4=1 ∧ d.primeFactors={l} ∧ l<d ∧
      ((l%5=2 ∨ l%5=3) → (q%20=13 ∨ q%20=17) ∧ Odd ((4^d+1).factorization q) ∧
        (q ∣ padicValNat 2 n/2 ∨ Odd ((2^padicValNat 2 n+1).factorization q))))).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H2_R1.H3 := by
  classical
  rintro ⟨B,hB⟩ heights
  choose C hC using heights
  let V := ∏ p ∈ range (B+1), (p+1)^(1+C p)
  refine ⟨2*V,?_⟩
  intro n hn S hS hmany bad hmod ledger hseed h5 h3 res square h20 supply
  let a := padicValNat 2 n
  let u := a/2
  have ha : a=2*u := by change a%4=2 at hmod; dsimp [u]; omega
  have hu : Odd u := by
    refine ⟨a/4,?_⟩
    change a%4=2 at hmod; dsimp [u]; omega
  have u0 : u ≠ 0 := by obtain ⟨t,ht⟩ := hu; omega
  have off : ¬5 ∣ u := by
    change a%20≠10 at h20
    change a%4=2 at hmod
    omega
  have eqseed : 2^padicValNat 2 n+1=4^u+1 := by
    change 2^a+1=_
    rw [ha,pow_mul]; norm_num
  have first := hB n hn S hS hmany bad hmod ledger hseed h5 h3 res square h20 supply
  rw [eqseed] at first
  have bounds (p : ℕ) (hp : p ∈ u.primeFactors) : p ≤ B ∧ u.factorization p ≤ 1+C p := by
    have prime := Nat.prime_of_mem_primeFactors hp
    have div := Nat.dvd_of_mem_primeFactors hp
    have oddp : Odd p := by obtain ⟨v,hv⟩ := div; exact (Nat.odd_mul.mp (hv ▸ hu)).1
    have p5 : p ≠ 5 := by rintro rfl; exact off div
    obtain ⟨q,hq,q4,ord,mark⟩ := seed_witness hu prime oddp p5 0 (by simpa using div)
    simp only [Nat.zero_add,pow_one] at ord mark
    have qb := first q (seed_prime_in_support hn ha hu hq q4) hq q4 (ord ▸ prime) (ord ▸ mark)
    have primeq := Nat.prime_of_mem_primeFactors hq
    let _ : Fact q.Prime := ⟨primeq⟩
    have nq : ¬ q ∣ 4 := by
      intro hd
      have two := primeq.two_le
      have le := Nat.le_of_dvd (by decide) hd
      omega
    have nz : (-4 : ZMod q) ≠ 0 := neg_ne_zero.mpr (by
      exact (ZMod.natCast_eq_zero_iff 4 q).not.mpr nq)
    have pq : p ∣ q-1 := ord ▸ ZMod.orderOf_dvd_card_sub_one nz
    have pq' := Nat.le_of_dvd (by have := primeq.two_le; omega) pq
    have next := hC p n hn S hS hmany bad hmod ledger hseed h5 h3 res square h20 supply
    rw [eqseed] at next
    exact ⟨by omega,(layer_count hu prime oddp p5).trans (Nat.add_le_add_left next 1)⟩
  have total : u ≤ V := calc
    u = ∏ p ∈ u.primeFactors, p^u.factorization p := Nat.prod_primeFactors_pow_factorization u0
    _ ≤ ∏ p ∈ u.primeFactors, (p+1)^(1+C p) := by
      apply prod_le_prod'
      intro p hp
      exact (Nat.pow_le_pow_left (Nat.le_succ p) _).trans
        (Nat.pow_le_pow_right (by omega : 0 < p+1) (bounds p hp).2)
    _ ≤ V := prod_le_prod_of_subset_of_one_le (fun p hp => mem_range.mpr (Nat.lt_succ_of_le (bounds p hp).1))
      (fun _ _ => Nat.zero_le _) (fun p _ _ => Nat.one_le_pow _ _ (by omega))
  change a ≤ 2*V
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H2_R1_H3_R2
