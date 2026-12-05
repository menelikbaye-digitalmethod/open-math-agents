import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R2_H2_R2

/-!
# A hierarchy of multiplicative orders for the seed gcd

Write P for the prime factors of gcd(ordCompl[3] a, 2^a+1), where a is the
exponent of 2 in n. To bound a member p of P, factor the multiplicative order
of 2 modulo p. Its prime-power product outside P is one input. Any divisor
q of the order lying inside P precedes p: the order divides p-1. As it also
divides 2a, the exponent of the odd prime q in the order is at most v_q(a).
A uniform depth bound on these dependencies and fixed-prime exponent bounds
therefore control all of P by finite induction, then control the gcd itself.

The single-prime lifting observation also appears in the even-exponent
ancestor-side reduction R2.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1 and in the
odd-exponent progression argument of PR #98535.
-/
-- Credit: @dotneet

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R2_H2_R2_H2_R1

open Finset
open scoped Classical



/-- An odd prime dividing 2^a+1 lifts by its full multiplicity in the exponent. -/
private theorem seed_lte_odd {a p : ℕ} (hp : p.Prime) (ho : Odd p)
    (h : p ∣ 2^a+1) : p^(a.factorization p + 1) ∣ 2^a+1 := by
  let : Fact p.Prime := ⟨hp⟩
  let v := a.factorization p
  let m := a / p^v
  have ha : m * p^v = a := Nat.div_mul_cancel (Nat.ordProj_dvd a p)
  have mod_h := (ZMod.natCast_eq_zero_iff _ _).mpr h
  have small : p ∣ 2^m+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast at mod_h ⊢
    rwa [← ha, pow_mul, ZMod.pow_card_pow] at mod_h
  have hnot : ¬ p ∣ 2^m := by
    intro hd
    have : p ∣ 1 := (Nat.dvd_add_iff_right hd).mpr small
    exact hp.not_dvd_one this
  have lte := padicValNat.pow_add_pow ho small hnot (ho.pow (n := v))
  simp only [one_pow, ← pow_mul, ha] at lte
  have hv : padicValNat p (p^v) = v := by
    rw [← Nat.factorization_def _ hp, Nat.factorization_pow_self hp]
  have hl := one_le_padicValNat_of_dvd (by positivity : 2^m+1 ≠ 0) small
  exact (padicValNat_dvd_iff_le (by positivity : 2^a+1 ≠ 0)).mpr (by
    change v + 1 ≤ _
    omega)




/-- A bounded number of dependency levels admits one uniform bound whenever each
level is controlled by a common function of a bound for all previous levels. -/
private theorem cap_of_ranked_growth (L : ℕ) (growth : ℕ → ℕ) :
    ∃ cap : ℕ, ∀ (P : Finset ℕ) (rank : ℕ → ℕ),
      (∀ p ∈ P, rank p ≤ L) →
      (∀ p ∈ P, ∀ B : ℕ, (∀ q ∈ P, rank q < rank p → q ≤ B) → p ≤ growth B) →
      ∀ p ∈ P, p ≤ cap := by
  let bound : ℕ → ℕ := Nat.rec (growth 0) (fun _ b => max b (growth b))
  refine ⟨bound L, ?_⟩
  intro P rank hRank localGrowth
  have levels (i : ℕ) : ∀ p ∈ P, rank p ≤ i → p ≤ bound i := by
    induction i with
    | zero =>
      intro p hp h0
      exact localGrowth p hp 0 (fun q _ hq => by omega)
    | succ i ih =>
      intro p hp hi
      by_cases h : rank p ≤ i
      · exact (ih p hp h).trans (le_max_left _ _)
      · apply le_trans _ (le_max_right _ _)
        exact localGrowth p hp (bound i) (fun q hq hqp => ih q hq (by omega))
  exact fun p hp => levels L p hp (hRank p hp)






/-- The primes of the order that belong to P come from lower ranks. The remaining
prime powers are charged to the outside part of the order. -/
private theorem order_growth {P : Finset ℕ} {a p C B : ℕ} (E : ℕ → ℕ)
    (ha : a ≠ 0) (hp : p.Prime) (p2 : p ≠ 2) (seed : p ∣ 2^a+1)
    (oddP : ∀ q ∈ P, q ≠ 2)
    (exps : ∀ q ∈ P, a.factorization q ≤ E q)
    (smaller : ∀ q ∈ P, q ∣ orderOf (2 : ZMod p) → q ≤ B)
    (outside : let d := orderOf (2 : ZMod p)
      (∏ q ∈ d.primeFactors.filter (fun q => q ∉ P), q^(d.factorization q)) ≤ C) :
    p ≤ 2^(C*(∏ q ∈ Icc 2 B, q^(E q))) := by
  let : Fact p.Prime := ⟨hp⟩
  let d := orderOf (2 : ZMod p)
  have xnz : (2 : ZMod p) ≠ 0 := by
    have h : ¬ p ∣ 2 := fun hd => p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
    exact_mod_cast (fun e => h ((ZMod.natCast_eq_zero_iff _ _).mp e) : ((2:ℕ):ZMod p) ≠ 0)
  have dpos : 0 < d := by
    apply Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one xnz))
    have := hp.two_le
    omega
  have dd : d ∣ 2*a := by
    apply orderOf_dvd_of_pow_eq_one
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr seed
    push_cast at h
    have hn : (2:ZMod p)^a = -1 := by linear_combination h
    rw [Nat.mul_comm, pow_mul, hn]; norm_num
  have plen : p ≤ 2^d := by
    have pow := pow_orderOf_eq_one (2:ZMod p)
    change (2:ZMod p)^d=1 at pow
    have hpow : 1 < 2^d := Nat.one_lt_pow dpos.ne' (by decide)
    have hit : p ∣ 2^d-1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_sub hpow.le]; push_cast; rw [pow,sub_self]
    have := Nat.le_of_dvd (by omega : 0 < 2^d-1) hit
    omega
  let inner := d.primeFactors.filter (fun q => q ∈ P)
  let outer := d.primeFactors.filter (fun q => q ∉ P)
  have split : (∏ q ∈ inner, q^d.factorization q)*(∏ q ∈ outer, q^d.factorization q)=d := by
    change (∏ q ∈ d.primeFactors.filter (fun q => q ∈ P), _) * (∏ q ∈ d.primeFactors.filter (fun q => q ∉ P), _) = d
    rw [prod_filter_mul_prod_filter_not, ← Nat.prod_primeFactors_pow_factorization dpos.ne']
  have sub : inner ⊆ Icc 2 B := by
    intro q hq
    obtain ⟨qd,qP⟩ := mem_filter.mp hq
    exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors qd).two_le,smaller q qP (Nat.dvd_of_mem_primeFactors qd)⟩
  have part : (∏ q ∈ inner, q^d.factorization q) ≤ ∏ q ∈ Icc 2 B, q^E q := by
    calc
      _ ≤ ∏ q ∈ inner, q^E q := by
        apply Finset.prod_le_prod
        · intro q _; exact Nat.zero_le _
        · intro q hq
          obtain ⟨qd,qP⟩ := mem_filter.mp hq
          have prime := Nat.prime_of_mem_primeFactors qd
          have cap := (Nat.factorization_le_iff_dvd dpos.ne' (Nat.mul_ne_zero (by decide) ha)).mpr dd q
          have avoid : ¬q ∣ 2 := fun h => oddP q qP ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h)
          rw [Nat.factorization_mul (by decide) ha, Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd avoid,zero_add] at cap
          exact Nat.pow_le_pow_right prime.pos (cap.trans (exps q qP))
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le' sub
        fun q hq _ => Nat.one_le_pow _ _ (by have := (mem_Icc.mp hq).1; omega)
  apply plen.trans
  apply Nat.pow_le_pow_right (by decide : 0<2)
  calc
    d = (∏ q ∈ outer, q^d.factorization q)*(∏ q ∈ inner, q^d.factorization q) := by rw [mul_comm,split]
    _ ≤ _ := Nat.mul_le_mul outside part


private theorem support_product {g B : ℕ} (hg : g ≠ 0) (E : ℕ → ℕ)
    (h : ∀ p ∈ g.primeFactors, p ≤ B ∧ g.factorization p ≤ E p) :
    g ≤ ∏ p ∈ Icc 2 B, p^(E p) := by
  calc
    g = ∏ p ∈ g.primeFactors, p ^ g.factorization p := Nat.prod_primeFactors_pow_factorization hg
    _ ≤ ∏ p ∈ g.primeFactors, p ^ E p := by
      apply Finset.prod_le_prod
      · intro p hp; exact Nat.zero_le _
      · intro p hp; exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (h p hp).2
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le' (fun p hp =>
      mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).two_le,(h p hp).1⟩)
      fun p hp _ => Nat.one_le_pow _ _ (by have := (mem_Icc.mp hp).1; omega)

/-- Bound the prime-power product outside the common prime support for each order. -/
def H1 : Prop := ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let a := n.factorization 2
    let P := (Nat.gcd (ordCompl[3] a) (2^a+1)).primeFactors
    2 ≤ a → ¬ IsPrimePow a → ∀ p ∈ P, p^(a.factorization p+1) ∣ n →
    let d := orderOf (2 : ZMod p)
    (∏ q ∈ d.primeFactors.filter (fun q => q ∉ P), q^(d.factorization q)) ≤ C

/-- Bound the depth of the graph in which q precedes p if it divides ord_p(2). -/
def H2 : Prop := ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let a := n.factorization 2
    let P := (Nat.gcd (ordCompl[3] a) (2^a+1)).primeFactors
    2 ≤ a → ¬ IsPrimePow a → ∃ rank : ℕ → ℕ, (∀ p ∈ P, rank p ≤ L) ∧
    ∀ p ∈ P, ∀ q ∈ P, q ∣ orderOf (2 : ZMod p) → rank q < rank p

/-- Bound multiplicity locally, separately for each fixed contributor. -/
def H3 : Prop := ∀ p : ℕ, ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let a := n.factorization 2
    let P := (Nat.gcd (ordCompl[3] a) (2^a+1)).primeFactors
    2 ≤ a → ¬ IsPrimePow a → p ∈ P → p^(a.factorization p+1) ∣ n → a.factorization p ≤ E

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R2_H2_R2.H2 := by
  rintro ⟨C, outside⟩ ⟨L, levels⟩ localBound
  choose E exps using localBound
  let growth (B : ℕ) := 2^(C*(∏ q ∈ Icc 2 B, q^E q))
  obtain ⟨cap,hcap⟩ := cap_of_ranked_growth L growth
  refine ⟨∏ p ∈ Icc 2 cap, p^(E p), ?_⟩
  intro n hn many ha nonpower
  let a := n.factorization 2
  let g := Nat.gcd (ordCompl[3] a) (2^a+1)
  let P := g.primeFactors
  have apos : 0 < a := lt_of_lt_of_le (by decide : 0 < 2) ha
  have gne : g ≠ 0 := (Nat.gcd_pos_of_pos_right _ (Nat.succ_pos _)).ne'
  have ga : g ∣ a := (Nat.gcd_dvd_left _ _).trans (Nat.ordCompl_dvd a 3)
  have seedN : 2^a+1 ∣ 2*n := by
    obtain ⟨Q, _, _, _, bal⟩ := OMA.R_Erdos1052_erdos_1052_R2.odd_component_data hn
    change (if a = 0 then 1 else 1+2^a)*(∏ q ∈ Q, (1+q)) = 2*n at bal
    rw [← bal, if_neg apos.ne', Nat.add_comm 1]
    exact dvd_mul_right _ _
  have seed (p) (h : p ∈ P) : p ∣ 2^a+1 :=
    (Nat.dvd_of_mem_primeFactors h).trans (Nat.gcd_dvd_right _ _)
  have oddP (p) (h : p ∈ P) : p ≠ 2 := by
    rintro rfl
    have hs := seed 2 h
    have hp := dvd_pow_self 2 apos.ne'
    omega
  have repeated (p) (h : p ∈ P) : p^(a.factorization p + 1) ∣ n := by
    have prime := Nat.prime_of_mem_primeFactors h
    have lift := seed_lte_odd prime (prime.odd_of_ne_two (oddP p h)) (seed p h)
    have cop := (Nat.coprime_primes prime Nat.prime_two).mpr (oddP p h)
    exact (cop.pow_left _).dvd_of_dvd_mul_left (lift.trans seedN)
  have localE (p) (h : p ∈ P) : a.factorization p ≤ E p :=
    exps p n hn many ha nonpower h (repeated p h)
  obtain ⟨rank,bounded,edge⟩ := levels n hn many ha nonpower
  have size : ∀ p ∈ P, p ≤ cap := by
    apply hcap P rank bounded
    intro p hp B predecessors
    exact order_growth E apos.ne' (Nat.prime_of_mem_primeFactors hp) (oddP p hp)
      (seed p hp) oddP localE (fun q hq div => predecessors q hq (edge p hp q hq div))
      (outside n hn many ha nonpower p hp (repeated p hp))
  apply support_product gne E
  intro p hp
  exact ⟨size p hp, ((Nat.factorization_le_iff_dvd gne apos.ne').mpr ga p).trans (localE p hp)⟩

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R2_H2_R2_H2_R1
