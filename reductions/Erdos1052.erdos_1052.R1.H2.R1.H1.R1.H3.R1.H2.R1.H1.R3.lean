import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1

/-!
For a unitary perfect number with odd dyadic exponent a and exactly one factor of 3,
the odd prime factors outside the divisors of 2^a + 1 contribute at least
(3a - 44)/4 to the dyadic valuation of the unitary divisor sum. We count small
seed primes by their orders and large seed primes by their product. This leaves
two possible obstructions to a uniform bound on prime powers dividing a.

The quadratic-residue argument for the seed primes also appears in @Denyven's
first reduction of this step (PR 45717).
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1
-- Credit: @sarrazola

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (branch_odd fact2_eq)

private theorem seed_residue {q a : ℕ} (hq : q.Prime) (odd : Odd a) (hit : q ∣ 2^a+1) :
    q%8=1 ∨ q%8=3 := by
  let inst : Fact q.Prime := ⟨hq⟩
  have q2 : q ≠ 2 := by rintro rfl; have := dvd_pow_self 2 odd.pos.ne'; omega
  have zero := (ZMod.natCast_eq_zero_iff _ q).mpr hit
  push_cast at zero
  obtain ⟨k,hk⟩ := odd
  apply (ZMod.exists_sq_eq_neg_two_iff q2).mp
  refine ⟨(2 : ZMod q)^(k+1),?_⟩
  rw [←pow_add,show k+1+(k+1)=a+1 by omega,pow_succ]
  linear_combination -2*zero

/-- Exactly ten primes below 256 can divide a seed with index coprime to six. -/
private theorem small_seed {q a : ℕ} (hq : q.Prime) (ha : Odd a) (a3 : a%3≠0)
    (hit : q ∣ 2^a+1) (small : q<256) :
    q ∈ ({3,11,43,59,83,107,131,179,227,251} : Finset ℕ) := by
  let inst : Fact q.Prime := ⟨hq⟩
  let d := orderOf (-2 : ZMod q)
  have z := (ZMod.natCast_eq_zero_iff _ q).mpr hit
  push_cast at z
  have pow : (-2 : ZMod q)^a=1 := by rw [ha.neg_pow]; linear_combination -z
  have da : d ∣ a := orderOf_dvd_of_pow_eq_one pow
  have od := Odd.of_dvd_nat ha da
  have oz := pow_orderOf_eq_one (-2 : ZMod q)
  change (-2 : ZMod q)^d=1 at oz
  have qd : q ∣ 2^d+1 := by
    apply (ZMod.natCast_eq_zero_iff _ q).mp
    push_cast
    rw [od.neg_pow] at oz
    linear_combination -oz
  have nz : (-2 : ZMod q) ≠ 0 := fun e => by rw [e,zero_pow ha.pos.ne'] at pow; exact zero_ne_one pow
  have dm := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) (ZMod.orderOf_dvd_card_sub_one nz)
  change d ≤ q-1 at dm
  have d3 : d%3 ≠ 0 := fun e => a3 (Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero e).trans da))
  let T : Finset ℕ := {3,11,43,59,83,107,131,179,227,251}
  have table : ((List.range 256).all fun t => decide (¬t.Prime ∨ t ∈ T) ||
      ((List.range 256).all fun j => decide (j%2≠1 ∨ j%3=0 ∨ ¬t ∣ 2^j+1))) = true := by decide +kernel
  have row := List.all_eq_true.mp table q (List.mem_range.mpr small)
  rcases Bool.or_eq_true_iff.mp row with yes | no
  · exact (of_decide_eq_true yes).resolve_left (not_not.mpr hq)
  · have entry := of_decide_eq_true (List.all_eq_true.mp no d (List.mem_range.mpr (by omega)))
    rcases entry with h|h|h
    · exact (h (Nat.odd_iff.mp od)).elim
    · exact (d3 h).elim
    · exact (h qd).elim

private theorem mod_eight_power {q : ℕ} (oq : Odd q) (k : ℕ) : q^(2*k)%8=1 := by
  have sq : q^2%8=1 := by
    have od := Nat.odd_iff.mp oq
    have res : q%8=1 ∨ q%8=3 ∨ q%8=5 ∨ q%8=7 := by omega
    rw [Nat.pow_mod]
    rcases res with e|e|e|e <;> rw [e]
  rw [pow_mul,Nat.pow_mod,sq,one_pow]
  decide

private theorem expensive_source {q e : ℕ} (oq : Odd q)
    (large : 2 < (1+q^e).factorization 2) : Odd e ∧ q%8=7 := by
  have div : 2^3 ∣ 1+q^e := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1+q^e≠0)).mpr large
  change 8 ∣ 1+q^e at div
  have modv : q^e%8=7 := by omega
  rcases Nat.even_or_odd e with ⟨k,hk⟩|oe
  · have eq : e=2*k := by omega
    rw [eq,mod_eight_power oq] at modv
    contradiction
  · obtain ⟨k,eq⟩ := oe
    have eq' : e=2*k+1 := by omega
    rw [eq',pow_succ,Nat.mul_mod,mod_eight_power oq,one_mul,Nat.mod_mod] at modv
    exact ⟨⟨k,eq⟩,modv⟩

private theorem even_source {q e : ℕ} (oq : Odd q) (ev : Even e) :
    (1+q^e).factorization 2 ≤ 1 := by
  obtain ⟨k,hk⟩ := ev
  have val := mod_eight_power oq k
  by_contra! high
  have div : 2^2 ∣ 1+q^e := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1+q^e≠0)).mpr high
  change 4 ∣ 1+q^e at div
  rw [show e=2*k by omega] at div
  omega

private theorem odd_successor {q e : ℕ} (oq : Odd q) (oe : Odd e) :
    (1+q^e).factorization 2 = (1+q).factorization 2 := by
  obtain ⟨k,rfl⟩ := oe
  have mul (j : ℕ) : ∃ v : ℕ, Odd v ∧ 1+q^(2*j+1)=(1+q)*v := by
    induction j with
    | zero => exact ⟨1,by decide,by simp⟩
    | succ j ih =>
      obtain ⟨v,ov,eq⟩ := ih
      refine ⟨v+(q-1)*q^(2*j+1),ov.add_even ((show Even (q-1) by
        apply Nat.even_iff.mpr; have := Nat.odd_iff.mp oq; omega).mul_right _),?_⟩
      rw [show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add,mul_add,←eq]
      have diff := Nat.sub_add_cancel (show 1 ≤ q from oq.pos)
      nlinarith only [congrArg (fun x : ℕ => x*((1+q)*q^(2*j+1))) diff]
  obtain ⟨v,ov,eq⟩ := mul k
  rw [eq,Nat.factorization_mul (by omega : 1+q≠0) ov.pos.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd ov.not_two_dvd_nat,add_zero]


/-- In this branch at least three quarters of the dyadic valuation, up to
the additive constant eleven, must come from odd primes outside the seed. -/
theorem external_budget {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (three : n.factorization 3=1) (am : padicValNat 2 n % 2=1) :
    let a := padicValNat 2 n
    let U := (n.primeFactors.erase 2).filter fun q => ¬q ∣ 2^a+1
    3*a ≤ 44 + 4*∑ q ∈ U, (1+q^n.factorization q).factorization 2 := by
  classical
  let a := padicValNat 2 n
  let O := n.primeFactors.erase 2
  let R := O.filter fun q => q ∣ 2^a+1
  let U := O.filter fun q => ¬q ∣ 2^a+1
  let A := R.filter fun q => q<256
  let G := R.filter fun q => ¬q<256
  let f := fun q : ℕ => (1+q^n.factorization q).factorization 2
  let T : Finset ℕ := {3,11,43,59,83,107,131,179,227,251}
  have ao : Odd a := Nat.odd_iff.mpr am
  have a3 := (branch_odd hn hs three am).1
  have qdata {q : ℕ} (mem : q ∈ O) : q.Prime ∧ q≠2 ∧ Odd q := by
    obtain ⟨q2,qn⟩ := Finset.mem_erase.mp mem
    have prime := Nat.prime_of_mem_primeFactors qn
    exact ⟨prime,q2,prime.odd_of_ne_two q2⟩
  have rcost {q : ℕ} (rq : q ∈ R) : f q ≤ 2 := by
    obtain ⟨qm,hit⟩ := Finset.mem_filter.mp rq
    obtain ⟨prime,_,odd⟩ := qdata qm
    have res := seed_residue prime ao hit
    by_contra! high
    have := (expensive_source odd high).2
    omega
  have inc : A ⊆ T := by
    intro q mem
    obtain ⟨rq,sm⟩ := Finset.mem_filter.mp mem
    obtain ⟨qm,hit⟩ := Finset.mem_filter.mp rq
    exact small_seed (qdata qm).1 ao a3 hit sm
  let w := fun q : ℕ => if q=3 ∨ q=43 then 2 else 1
  have smallCost : ∑ q ∈ A, f q ≤ 12 := calc
    _ ≤ ∑ q ∈ A, w q := by
      apply Finset.sum_le_sum
      intro q qm
      have rq := (Finset.mem_filter.mp qm).1
      dsimp [w]
      split_ifs with ex
      · exact rcost rq
      · obtain ⟨om,hit⟩ := Finset.mem_filter.mp rq
        obtain ⟨prime,q2,odd⟩ := qdata om
        have options := inc qm
        change q ∈ ({3,11,43,59,83,107,131,179,227,251} : Finset ℕ) at options
        simp only [Finset.mem_insert,Finset.mem_singleton] at options
        have res : q%3=2 := by omega
        have factor := Finset.mem_of_mem_erase om
        have pos := prime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors factor)
        have rules := (branch_odd hn hs three am).2
        have neq : n.factorization q≠1 := fun eq => rules.1 q factor q2 eq res
        have qs := (hs q).mpr ⟨prime,q2,(prime.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
        exact even_source odd (Nat.even_iff.mpr (rules.2.1 q qs res))
    _ ≤ ∑ q ∈ T, w q := Finset.sum_le_sum_of_subset_of_nonneg inc (by intros; omega)
    _ = 12 := by decide
  have into : G ⊆ (2^a+1).primeFactors := by
    intro q qm
    obtain ⟨rq,_⟩ := Finset.mem_filter.mp qm
    obtain ⟨om,hit⟩ := Finset.mem_filter.mp rq
    exact Nat.mem_primeFactors.mpr ⟨(qdata om).1,hit,Nat.succ_ne_zero _⟩
  have sizes : (2:ℕ)^(8*G.card) ≤ 2^a+1 := calc
    _ = ∏ _q ∈ G, 256 := by rw [pow_mul,Finset.prod_const]; rfl
    _ ≤ ∏ q ∈ G, q := Finset.prod_le_prod' (fun q hq => by have := (Finset.mem_filter.mp hq).2; omega)
    _ ≤ _ := Nat.le_of_dvd (by positivity)
      ((Finset.prod_dvd_prod_of_subset G _ id into).trans (Nat.prod_primeFactors_dvd _))
  have cap : 8*G.card ≤ a := by
    by_contra! exceeds
    have pow : (2:ℕ)^(a+1) ≤ 2^(8*G.card) := pow_le_pow_right₀ (by decide) exceeds
    rw [pow_succ] at pow
    have lo : 2 ≤ (2:ℕ)^a := (by decide : (2:ℕ)^1 ≥ 2).trans (pow_le_pow_right₀ (by decide) ao.pos)
    omega
  have largeCost : (∑ q ∈ G, f q) ≤ 2*G.card := calc
    _ ≤ ∑ _q ∈ G, 2 := Finset.sum_le_sum (fun q hq => rcost (Finset.mem_filter.mp hq).1)
    _ = _ := by simp [Nat.mul_comm]
  have splitSmall : (∑ q ∈ A,f q)+(∑ q ∈ G,f q)=∑ q ∈ R,f q := Finset.sum_filter_add_sum_filter_not ..
  have splitSeed : (∑ q ∈ R,f q)+(∑ q ∈ U,f q)=∑ q ∈ O,f q := Finset.sum_filter_add_sum_filter_not ..
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  have atTwo : f 2=0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    have even : 2 ∣ 2^n.factorization 2 := dvd_pow_self 2 (by rw [fact2_eq]; exact ao.pos.ne')
    exact fun h => (by decide : ¬2 ∣ 1) ((Nat.dvd_add_left even).mp h)
  have eq := congrArg (fun t : ℕ => t.factorization 2) (prod_eq_two_mul hn)
  simp only [Nat.factorization_prod_apply (fun q _ => by omega : ∀ q ∈ n.primeFactors, 1+q^n.factorization q≠0),
    Nat.factorization_mul (by decide : 2≠0) hn.2.ne',Finsupp.add_apply,Nat.Prime.factorization_self Nat.prime_two,fact2_eq] at eq
  change ∑ q ∈ n.primeFactors, f q = 1+a at eq
  rw [← Finset.add_sum_erase n.primeFactors f two,atTwo,zero_add] at eq
  change (∑ q ∈ O,f q)=1+a at eq
  change 3*a ≤ 44+4*(∑ q ∈ U,f q)
  omega


def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z) ∧
      (∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097) →
    n.factorization 3=1 → padicValNat 2 n % 2=1 →
    ∀ p k : ℕ, p.Prime → p%3=1 → p^k ∣ padicValNat 2 n → 256 < p^k →
    (p^k).sqrt ≤ ((n.primeFactors.erase 2).filter (fun q => ¬q ∣ 2^padicValNat 2 n+1)).card →
    p^k ≤ B

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z) ∧
      (∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097) →
    n.factorization 3=1 → padicValNat 2 n % 2=1 →
    ∀ p k : ℕ, p.Prime → p%3=1 → p^k ∣ padicValNat 2 n → 256 < p^k →
    ∀ q ∈ n.primeFactors, ¬q ∣ 2^padicValNat 2 n+1 → q%24=7 →
    Odd (n.factorization q) → 2^((p^k).sqrt/2+1) ∣ q+1 →
    (∃ b ∈ n.primeFactors, b≠2 ∧ b≠q ∧ q ∣ 1+b^n.factorization b) →
    p^k ≤ B

private theorem odd_supplier {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hq : q.Prime)
    (qn : q ∈ n.primeFactors) (off : ¬ q ∣ 2^padicValNat 2 n+1) :
    ∃ b ∈ n.primeFactors, b≠2 ∧ b≠q ∧ q ∣ 1+b^n.factorization b := by
  have all : q ∣ ∏ b ∈ n.primeFactors, (1+b^n.factorization b) :=
    (prod_eq_two_mul hn) ▸ (Nat.dvd_of_mem_primeFactors qn).trans (dvd_mul_left n 2)
  obtain ⟨b,bm,src⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp all
  refine ⟨b,bm,?_,?_,src⟩
  · rintro rfl
    exact off (by simpa [fact2_eq,Nat.add_comm] using src)
  · rintro rfl
    have pos := hq.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors qn)
    exact hq.not_dvd_one ((Nat.dvd_add_left (dvd_pow_self _ pos.ne')).mp src)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  classical
  rintro ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max 256 (max B C),?_⟩
  intro n hn S hs sc bad three am p k hp res divides
  let Q := p^k
  let a := padicValNat 2 n
  let U := (n.primeFactors.erase 2).filter fun q => ¬q ∣ 2^a+1
  let s := Q.sqrt
  let f := fun q : ℕ => (1+q^n.factorization q).factorization 2
  by_cases small : Q ≤ 256
  · exact small.trans (le_max_left ..)
  have big : 256<Q := Nat.lt_of_not_ge small
  have apos := (Nat.odd_iff.mpr am).pos
  have qa : Q ≤ a := Nat.le_of_dvd apos divides
  by_cases many : s ≤ U.card
  · exact (hB n hn S hs sc bad three am p k hp res divides big many).trans
      ((le_max_left B C).trans (le_max_right ..))
  have spent := external_budget hn hs three am
  change 3*a ≤ 44+4*(∑ q ∈ U, f q) at spent
  have witness : ∃ q ∈ U, s/2 < f q := by
    by_contra! lacks
    have bound : (∑q ∈ U, f q) ≤ U.card*(s/2) := calc
      _ ≤ ∑ _q ∈ U, s/2 := Finset.sum_le_sum lacks
      _ = _ := by simp [Nat.mul_comm]
    have half : 2*(U.card*(s/2)) ≤ Q := calc
      _ = U.card*(2*(s/2)) := by ring
      _ ≤ s*s := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ Q := Nat.sqrt_le Q
    omega
  obtain ⟨q,uq,high⟩ := witness
  obtain ⟨qo,off⟩ := Finset.mem_filter.mp uq
  obtain ⟨q2,qn⟩ := Finset.mem_erase.mp qo
  have prime := Nat.prime_of_mem_primeFactors qn
  have low : 16 ≤ s := Nat.le_sqrt.mpr (by change 256 ≤ Q; omega)
  obtain ⟨odd,seven⟩ := expensive_source (prime.odd_of_ne_two q2) (by change 2 < f q; omega)
  have rules := (branch_odd hn hs three am).2
  have n3 : q≠3 := by omega
  have mod3 : q%3=1 := by
    have nonzero : q%3≠0 := fun z => n3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp
      (Nat.dvd_of_mod_eq_zero z)).symm
    by_contra! other
    have two : q%3=2 := by omega
    by_cases simple : n.factorization q=1
    · exact rules.1 q qn q2 simple two
    · have pos := prime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors qn)
      have qs := (hs q).mpr ⟨prime,q2,(prime.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
      have even := rules.2.1 q qs two
      have := Nat.odd_iff.mp odd
      omega
  have div : 2^(s/2+1) ∣ q+1 := by
    apply (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr
    change s/2 < (1+q^n.factorization q).factorization 2 at high
    rw [odd_successor (prime.odd_of_ne_two q2) odd,Nat.add_comm 1 q] at high
    exact high
  exact (hC n hn S hs sc bad three am p k hp res divides big q qn off (by omega) odd div
    (odd_supplier hn prime qn off)).trans ((le_max_right B C).trans (le_max_right ..))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3
