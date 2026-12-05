import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
import Mathlib

/-!
# The dyadic seed at the fixed order-128 divisor of the ternary component

Credit: @leonli7cb-netizen. Let P=(3^64+1)/2, D=(P-1)/32 and L=D/2.
The Lucas data for P were already given by @adammcarter in the merged
R1.H2.R1.H1.R1.H1.R1 and independently by @rudyschnare-tech in #79605.
We use the existing mathematical certificate, not the unmerged module.
The new division is by supply FROM the dyadic component, not parity of v_P(n).

We certify ord_P(2)=D. The dyadic component supplies P exactly when a=v_2(n)
is an odd multiple of L. On that progression write a=L*(2b+1). Four primes
are forced to repeat, and v_P(2^a+1)=1+v_P(2b+1). Outside the progression
all of v_P(n) except 1+v_P(u) must come from odd components other than 3,
where v_3(n)=64u. In both cases we also give the exact 3- and 7-adic
contributions of the P-component, including the zero terms at even exponent.
The two remaining hypotheses ask for uniform bounds; the congruence and
valuation identities do not themselves prove such bounds.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R2

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prime_926510094425921 two_dvd_of_isUnitaryPerfect)

/-- On the hitting progression only the multiplier's size remains to be bounded. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ u b : ℕ, Odd u →
    n.factorization 3 = 64*u →
    let P : ℕ := 1716841910146256242328924544641
    let L : ℕ := 26825654846035253786389446010
    let e := n.factorization P
    let R := (n.primeFactors.erase 2).erase 3
    P ∣ n → padicValNat 2 n = L*(2*b+1) →
    (∀ r ∈ ({5,41,21523361,926510094425921} : Finset ℕ), r^2 ∣ n) →
    e = (1 + (2*b+1).factorization P) + (1+u.factorization P) +
      ∑ r ∈ R, (r^n.factorization r+1).factorization P →
    (Odd e → (P^e+1).factorization 3 = 1+e.factorization 3 ∧
      (P^e+1).factorization 7 = 2+e.factorization 7) → b ≤ B

/-- On a miss the dyadic component contributes nothing at P. Bound a using
only the ternary source and the remaining odd sources. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ u : ℕ, Odd u →
    n.factorization 3 = 64*u →
    let P : ℕ := 1716841910146256242328924544641
    let L : ℕ := 26825654846035253786389446010
    let e := n.factorization P
    let R := (n.primeFactors.erase 2).erase 3
    P ∣ n → padicValNat 2 n % (2*L) ≠ L → ¬P ∣ 2^padicValNat 2 n+1 →
    e = (1+u.factorization P) + ∑ r ∈ R, (r^n.factorization r+1).factorization P →
    (Odd e → (P^e+1).factorization 3 = 1+e.factorization 3 ∧
      (P^e+1).factorization 7 = 2+e.factorization 7) → padicValNat 2 n ≤ B

/-- Prime support of the period certificate, using the merged large-factor primality proof. -/
theorem support {x : ℕ} (hx : x.Prime)
    (hd : x ∣ 2^7*5*17*41*193*21523361*926510094425921) :
    x ∈ ([2,5,17,41,193,21523361,926510094425921] : List ℕ) := by
  simp only [Nat.Prime.dvd_mul hx] at hd
  have h2 (h : x ∣ 2^7) : x=2 := (Nat.prime_dvd_prime_iff_eq hx Nat.prime_two).mp (hx.dvd_of_dvd_pow h)
  rcases hd with ((((((h|h)|h)|h)|h)|h)|h)
  · simp [h2 h]
  all_goals
    first
    | have z := (Nat.prime_dvd_prime_iff_eq hx prime_926510094425921).mp h; simp [z]
    | have z := (Nat.prime_dvd_prime_iff_eq hx (by norm_num)).mp h; simp [z]

/-- The Lucas witness 6 and factorization of P-1 are from the prior certificate. -/
theorem fixed_prime : Nat.Prime 1716841910146256242328924544641 := by
  apply lucas_primality _ (6 : ZMod 1716841910146256242328924544641)
  · norm_num1; reduce_mod_char
  · intro q hq hd
    have hprod : 1716841910146256242328924544641-1 =
        2^7*5*17*41*193*21523361*926510094425921 := by decide
    rw [hprod] at hd
    have hm := support hq hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1 <;> reduce_mod_char <;> decide +kernel

/-- Complete set of prime divisors of D, with an independent nonidentity power for each. -/
theorem binary_order : orderOf (2 : ZMod 1716841910146256242328924544641) =
    53651309692070507572778892020 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
  · reduce_mod_char
  · intro q hq hd
    have big : q ∣ 2^7*5*17*41*193*21523361*926510094425921 :=
      hd.trans (by decide : 53651309692070507572778892020 ∣ _)
    have hm := support hq big
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1 <;> reduce_mod_char <;> decide +kernel

/-- Exact exponents for which the dyadic seed hits P. -/
theorem hit_iff (a : ℕ) : 1716841910146256242328924544641 ∣ 2^a+1 ↔
    a % 53651309692070507572778892020 = 26825654846035253786389446010 := by
  let P : ℕ := 1716841910146256242328924544641
  let D : ℕ := 53651309692070507572778892020
  let L : ℕ := 26825654846035253786389446010
  have full : (2 : ZMod P)^D = 1 := by change (2 : ZMod 1716841910146256242328924544641)^53651309692070507572778892020 = 1; reduce_mod_char
  have half : (2 : ZMod P)^L = -1 := by change (2 : ZMod 1716841910146256242328924544641)^26825654846035253786389446010 = -1; reduce_mod_char
  have finite := isOfFinOrder_iff_pow_eq_one.mpr (⟨D,by decide,full⟩ : ∃ j : ℕ, 0<j ∧ (2 : ZMod P)^j = 1)
  have equiv : P ∣ 2^a+1 ↔ (2 : ZMod P)^a = (2 : ZMod P)^L := by
    rw [half,← ZMod.natCast_eq_zero_iff]; push_cast
    constructor <;> intro h <;> linear_combination h
  rw [equiv, finite.pow_eq_pow_iff_modEq, binary_order]
  rfl

theorem base_charge {p x j : ℕ} (hp : p.Prime) (hx : x≠0)
    (lo : p^j ∣ x) (hi : ¬p^(j+1) ∣ x) : x.factorization p=j := by
  have h1 := (hp.pow_dvd_iff_le_factorization hx).mp lo
  have h2 := mt (hp.pow_dvd_iff_le_factorization hx).mpr hi
  omega

private theorem odd_charge {p x e : ℕ} (hp : p.Prime) (po : Odd p) (d : p ∣ x+1)
    (ne : ¬p ∣ x) (eo : Odd e) : (x^e+1).factorization p = (x+1).factorization p + e.factorization p := by
  let : Fact p.Prime := ⟨hp⟩
  simp only [Nat.factorization_def _ hp]
  simpa only [one_pow] using (padicValNat.pow_add_pow (p:=p) (x:=x) (y:=1) po d ne eo)

/-- The two different exact feedback contributions of the fixed component. -/
theorem feedback {e : ℕ} (eo : Odd e) :
    let P : ℕ := 1716841910146256242328924544641
    (P^e+1).factorization 3 = 1+e.factorization 3 ∧ (P^e+1).factorization 7 = 2+e.factorization 7 := by
  intro P
  have h3 : (P+1).factorization 3=1 := base_charge Nat.prime_three (Nat.succ_ne_zero _) (by decide) (by decide)
  have h7 : (P+1).factorization 7=2 := base_charge (by decide : Nat.Prime 7) (Nat.succ_ne_zero _) (by decide) (by decide)
  exact ⟨(odd_charge Nat.prime_three (by decide) (by decide) (by decide) eo).trans (by rw [h3]),
    (odd_charge (by decide : Nat.Prime 7) (by decide) (by decide) (by decide) eo).trans (by rw [h7])⟩

/-- Even exponents supply neither of these two primes. -/
theorem feedback_even {e : ℕ} (ee : Even e) :
    let P : ℕ := 1716841910146256242328924544641
    (P^e+1).factorization 3=0 ∧ (P^e+1).factorization 7=0 := by
  intro P
  constructor
  · apply Nat.factorization_eq_zero_of_not_dvd
    rw [← ZMod.natCast_eq_zero_iff]; push_cast
    have h : (P : ZMod 3) = -1 := by dsimp [P]; reduce_mod_char
    rw [h,ee.neg_one_pow]; decide
  · apply Nat.factorization_eq_zero_of_not_dvd
    rw [← ZMod.natCast_eq_zero_iff]; push_cast
    have h : (P : ZMod 7) = -1 := by dsimp [P]; reduce_mod_char
    rw [h,ee.neg_one_pow]; decide

private theorem lift_period {a L m t : ℕ} (h : (2 : ZMod m)^L = -1)
    (ha : a=L*t) (ht : Odd t) : m ∣ 2^a+1 := by
  rw [← ZMod.natCast_eq_zero_iff]; push_cast
  rw [ha,pow_mul,h,ht.neg_one_pow,neg_add_cancel]

/-- Four separate, small modular calculations certify the square factors without
forming a natural power of two at the (large) half-period. -/
theorem four_squares {a : ℕ} (hit : 1716841910146256242328924544641 ∣ 2^a+1) :
    ∀ r ∈ ({5,41,21523361,926510094425921} : Finset ℕ), r^2 ∣ 2^a+1 := by
  let L : ℕ := 26825654846035253786389446010
  let b := a / 53651309692070507572778892020
  have res := (hit_iff a).mp hit
  have dm := Nat.mod_add_div a 53651309692070507572778892020
  have ha : a=L*(2*b+1) := by dsimp only [L,b]; omega
  have odd : Odd (2*b+1) := ⟨_,rfl⟩
  intro r hr
  simp only [mem_insert,mem_singleton] at hr
  rcases hr with rfl|rfl|rfl|rfl
  all_goals
    apply lift_period (L:=L) (t:=2*b+1) _ ha odd
    dsimp only [L]
    reduce_mod_char

/-- First-power non-lifting at the primitive dyadic half-period. -/
theorem dyadic_charge {a b : ℕ} (ha : a=26825654846035253786389446010*(2*b+1)) :
    let P : ℕ := 1716841910146256242328924544641
    (2^a+1).factorization P = 1+(2*b+1).factorization P := by
  intro P
  let L : ℕ := 26825654846035253786389446010
  have dvd0 : P ∣ 2^L+1 := (hit_iff L).mpr (by decide)
  have non : ¬ P^2 ∣ 2^L+1 := by
    have sqP : P^2 = 2947546144434645792880218215354846508329699154311289201818881 := by decide
    rw [sqP,← ZMod.natCast_eq_zero_iff]; push_cast
    dsimp only [L]
    reduce_mod_char; decide +kernel
  have exact1 : (2^L+1).factorization P = 1 :=
    base_charge fixed_prime (Nat.succ_ne_zero _) (by simpa using dvd0) non
  have avoid : ¬ P ∣ 2^L := fun h => (by decide : ¬ P ∣ 2) (fixed_prime.dvd_of_dvd_pow h)
  have use := odd_charge fixed_prime (by decide) dvd0 avoid (show Odd (2*b+1) from ⟨_,rfl⟩)
  rw [← pow_mul, ← ha, exact1] at use
  exact use

private theorem ternary_charge {u : ℕ} (hu : Odd u) :
    let P : ℕ := 1716841910146256242328924544641
    (3^(64*u)+1).factorization P = 1+u.factorization P := by
  intro P
  have hbase : (3^64+1).factorization P=1 :=
    base_charge fixed_prime (Nat.succ_ne_zero _) (by decide) (by decide)
  have h := odd_charge fixed_prime (by decide) (by decide : P ∣ 3^64+1) (by decide) hu
  rw [← pow_mul,hbase] at h
  exact h

private theorem split_at_two_three {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp2 : ¬p ∣ 2) (hd3 : 3 ∣ n) :
    n.factorization p = (2^padicValNat 2 n+1).factorization p +
      (3^n.factorization 3+1).factorization p +
      ∑ r ∈ (n.primeFactors.erase 2).erase 3, (r^n.factorization r+1).factorization p := by
  let F (r : ℕ) := (r^n.factorization r+1).factorization p
  have mem2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  have mem3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,hd3,hn.2.ne'⟩
  have total : ∏ r ∈ n.primeFactors, (r^n.factorization r+1) = 2*n := by
    simpa only [Nat.add_comm _ 1] using OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have vals := congrArg (fun w : ℕ => w.factorization p) total
  simp only [Nat.factorization_prod_apply (fun _ _ => Nat.succ_ne_zero _),
    Nat.factorization_mul (by decide : (2:ℕ)≠0) hn.2.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hp2,zero_add] at vals
  change (∑ r ∈ n.primeFactors,F r)=n.factorization p at vals
  have two := add_sum_erase n.primeFactors F mem2
  have three := add_sum_erase (n.primeFactors.erase 2) F (mem_erase.mpr ⟨by decide,mem3⟩)
  have f2 : F 2=(2^padicValNat 2 n+1).factorization p := by simp [F,Nat.factorization_def n Nat.prime_two]
  calc
    _ = ∑ r ∈ n.primeFactors, F r := vals.symm
    _ = F 2 + ∑ r ∈ n.primeFactors.erase 2, F r := two.symm
    _ = F 2 + (F 3 + ∑ r ∈ (n.primeFactors.erase 2).erase 3, F r) := congrArg (F 2 + ·) three.symm
    _ = _ := by rw [f2,← Nat.add_assoc]

private theorem ledger {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hu : Odd u)
    (he3 : n.factorization 3=64*u) :
    let P : ℕ := 1716841910146256242328924544641
    n.factorization P = (2^padicValNat 2 n+1).factorization P + (1+u.factorization P) +
      ∑ r ∈ (n.primeFactors.erase 2).erase 3, (r^n.factorization r+1).factorization P := by
  intro P
  have hu0 := hu.pos
  have hd := (Nat.prime_three.dvd_iff_one_le_factorization hn.2.ne').mpr (by omega : 1≤n.factorization 3)
  have eq : (3^n.factorization 3+1).factorization P=1+u.factorization P := by rw [he3]; exact ternary_charge hu
  simpa only [eq] using split_at_two_three (p:=P) hn (by decide) hd

private theorem seed_dvd_twice {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : 2^padicValNat 2 n+1 ∣ 2*n := by
  have mem2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  have dv := Finset.dvd_prod_of_mem (fun r => 1+r^n.factorization r) mem2
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at dv
  simpa only [Nat.add_comm 1,Nat.factorization_def n Nat.prime_two] using dv

private theorem odd_block_of_residue {a L : ℕ} (h : a % (2*L) = L) :
    a=L*(2*(a/(2*L))+1) := by
  calc
    a = L+(2*L)*(a/(2*L)) := by simpa only [h] using (Nat.mod_add_div a (2*L)).symm
    _ = _ := by ring

private theorem identify_seed {n p : ℕ} (pp : p.Prime) (pn : p ∣ n)
    (ps : p ∣ (3^64+1)/2) : 1716841910146256242328924544641 ∣ n := by
  have h : p ∣ 1716841910146256242328924544641 := by
    rwa [show (3^64+1)/2 = 1716841910146256242328924544641 by decide] at ps
  have equ := ((Nat.dvd_prime fixed_prime).mp h).resolve_left pp.ne_one
  exact equ ▸ pn

private theorem four_squares_in_n {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hit : 1716841910146256242328924544641 ∣ 2^(padicValNat 2 n)+1) :
    ∀ r ∈ ({5,41,21523361,926510094425921} : Finset ℕ), r^2 ∣ n := by
  intro r hr
  have dv := (four_squares hit r hr).trans (seed_dvd_twice hn)
  have odd : Nat.Coprime r 2 := by
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl|rfl|rfl <;> decide +kernel
  exact (odd.pow_left 2).dvd_of_dvd_mul_left dv

private theorem join_hit {v x w y z : ℕ} (old : v=x+y+z) (add : x=w) : v=w+y+z := by
  rw [← add]; exact old

private theorem join_miss {v x y z : ℕ} (old : v=x+y+z) (none : x=0) : v=y+z := by
  simpa only [none,zero_add] using old

private theorem hit_ledger {n u b : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hu : Odd u)
    (he : n.factorization 3=64*u) (ha : padicValNat 2 n=26825654846035253786389446010*(2*b+1)) :
    let P : ℕ := 1716841910146256242328924544641
    n.factorization P=(1+(2*b+1).factorization P)+(1+u.factorization P)+
      ∑ r ∈ (n.primeFactors.erase 2).erase 3,(r^n.factorization r+1).factorization P := by
  have book := ledger hn hu he
  have step := dyadic_charge (a:=padicValNat 2 n) (b:=b) ha
  exact join_hit book step

private theorem miss_ledger {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hu : Odd u)
    (he : n.factorization 3=64*u) (miss : ¬1716841910146256242328924544641 ∣ 2^padicValNat 2 n+1) :
    let P : ℕ := 1716841910146256242328924544641
    n.factorization P=(1+u.factorization P)+
      ∑ r ∈ (n.primeFactors.erase 2).erase 3,(r^n.factorization r+1).factorization P := by
  have book := ledger hn hu he
  have step := Nat.factorization_eq_zero_of_not_dvd miss
  exact join_miss book step

private theorem odd_multiple_bound {L b B a : ℕ} (ha : a=L*(2*b+1)) (hb : b≤B) : a ≤ L*(2*B+1) :=
  ha.trans_le (Nat.mul_le_mul_left L (by omega))

private theorem multiplier_exists {a : ℕ} (hit : 1716841910146256242328924544641 ∣ 2^a+1) :
    ∃ b : ℕ, a=26825654846035253786389446010*(2*b+1) := by
  refine ⟨a/53651309692070507572778892020,?_⟩
  have hr := (hit_iff a).mp hit
  have dm := Nat.mod_add_div a 53651309692070507572778892020
  omega

private theorem finish_hit (h : H1) : ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ u : ℕ, Odd u → n.factorization 3=64*u → 1716841910146256242328924544641 ∣ n →
    1716841910146256242328924544641 ∣ 2^padicValNat 2 n+1 → padicValNat 2 n ≤ A := by
  obtain ⟨B,hB⟩ := h
  refine ⟨26825654846035253786389446010*(2*B+1),?_⟩
  intro n hn u hu he Pn hit
  obtain ⟨b,ha⟩ := multiplier_exists hit
  have bound := hB n hn u b hu he Pn ha (four_squares_in_n hn hit)
    (hit_ledger hn hu he ha) (feedback (e:=n.factorization 1716841910146256242328924544641))
  exact odd_multiple_bound ha bound

private theorem finish_miss (h : H2) : ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ u : ℕ, Odd u → n.factorization 3=64*u → 1716841910146256242328924544641 ∣ n →
    ¬1716841910146256242328924544641 ∣ 2^padicValNat 2 n+1 → padicValNat 2 n ≤ A := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,?_⟩
  intro n hn u hu he Pn miss
  exact hC n hn u hu he Pn (mt (hit_iff _).mpr miss) miss (miss_ledger hn hu he miss)
    (feedback (e:=n.factorization 1716841910146256242328924544641))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro h₁ h₂
  obtain ⟨B,hB⟩ := finish_hit h₁
  obtain ⟨C,hC⟩ := finish_miss h₂
  refine ⟨max B C,?_⟩
  intro n hn S _ _ _ _ _ _ _ _ hseed
  obtain ⟨u,p,hu,he,_,pp,pn,_,_,_,pseed,_⟩ := hseed
  have Pn := identify_seed pp pn pseed
  by_cases hit : 1716841910146256242328924544641 ∣ 2^padicValNat 2 n+1
  · exact (hB n hn u hu he Pn hit).trans (le_max_left ..)
  · exact (hC n hn u hu he Pn hit).trans (le_max_right ..)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R2
