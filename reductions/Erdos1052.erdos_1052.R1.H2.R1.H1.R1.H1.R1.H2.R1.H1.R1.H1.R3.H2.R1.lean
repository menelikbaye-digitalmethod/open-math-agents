import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3
import Mathlib

/-! Divisor-chain multiplicity bounds for the odd exponent in Erdos 1052. -/

-- Credit: @CataP97
-- Divisor-chain charges refine the exact ternary ledger in desk note 229452.

namespace Erdos1052SeedStages

open Finset Function Relation

private theorem odd_dvd_of_odd {a p : ℕ} (ha : Odd a) (hp : p ∣ a) : Odd p := by
  obtain ⟨k,hk⟩ := hp
  exact (Nat.odd_mul.mp (hk ▸ ha)).1

private theorem product_of_threes (L : List ℕ) (h : ∀ p ∈ L, p = 3) : L.prod = 3^L.length := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    have hp := h p List.mem_cons_self
    have hL := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp only [List.prod_cons,List.length_cons,hp,hL,pow_succ,Nat.mul_comm 3]

theorem exists_large_prime_of_not_dvd_27 {a : ℕ} (hOdd : Odd a) (hLarge : 262 ≤ a)
    (hNot : ¬27 ∣ a) : ∃ p, p.Prime ∧ 5 ≤ p ∧ p ∣ a := by
  by_contra! hNone
  have hEvery (p : ℕ) (hp : p ∈ a.primeFactorsList) : p = 3 := by
    obtain ⟨hP,hDvd⟩ := (Nat.mem_primeFactorsList hOdd.pos.ne').mp hp
    have hpOdd := odd_dvd_of_odd hOdd hDvd
    have hP2 := hP.two_le
    have hPsmall : p < 5 := by
      by_contra! hg
      exact hNone p hP hg hDvd
    have hParity := Nat.odd_iff.mp hpOdd
    omega
  have hPow := product_of_threes a.primeFactorsList hEvery
  rw [Nat.prod_primeFactorsList hOdd.pos.ne'] at hPow
  let len := a.primeFactorsList.length
  change a=3^len at hPow
  have hLength : len < 3 := by
    by_contra! hg
    apply hNot
    rw [hPow]
    exact pow_dvd_pow 3 hg
  interval_cases len <;> omega

set_option maxHeartbeats 2500000 in
theorem bounded_multiplicity {a p : ℕ} (hOdd : Odd a) (hp : p.Prime)
    (hFive : 5 ≤ p) (hDvd : p ∣ a)
    (hBalance :
      let roots := (2^a+1).primeFactors.filter (3 < ·)
      let Q := (fun S : Finset ℕ => S ∪ S.biUnion
        (fun q => (q+1).primeFactors.filter (3 < ·)))^[a+1] roots
      (2^a+1)*8192*(∏ q ∈ Q, (q+1)) = 2^(a+1)*6561*(∏ q ∈ Q, q)) :
    let counted := padicValNat 3 a + (a.primeFactorsList.filter (fun q => q%3=2)).length
    counted ≤ 4 ∧ (p%3=1 → counted ≤ 3) := by
  let binaryAllowance (b : ℕ) : ℕ :=
    3*b/2 + if b = 7 then 1 else 0

  have allowance_gap {b : ℕ} (hb : b ≤ 8) :
      33*3^b < 32*2^(binaryAllowance b+1) := by
    interval_cases b <;> decide

  have seed_quotient_near_binary {d e x : ℕ} (hd : 5 ≤ d)
      (hx : (2^d+1)*x = 2^(d+e)+1) : 32*2^e ≤ 33*x := by
    have hdPow : 32 ≤ (2:ℕ)^d := by
      calc
        32 = (2:ℕ)^5 := rfl
        _ ≤ _ := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hd
    have hSmall : 32*((2:ℕ)^d+1) ≤ 33*2^d := by omega
    apply Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < (2:ℕ)^d+1)
    calc
      _ = (32*((2:ℕ)^d+1))*2^e := by ac_rfl
      _ ≤ (33*2^d)*2^e := Nat.mul_le_mul_right _ hSmall
      _ = 33*2^(d+e) := by
        rw [pow_add]
        ac_rfl
      _ ≤ 33*(2^(d+e)+1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
      _ = _ := by rw [← hx]; ac_rfl

  have seed_stage_allowance {e alpha beta x : ℕ} (hb : beta ≤ 8)
      (hNear : 32*2^e ≤ 33*x) (hCost : x ≤ 2^alpha*3^beta) :
      e ≤ alpha+binaryAllowance beta := by
    by_contra! hn
    have hPow : (2:ℕ)^(alpha+(binaryAllowance beta+1)) ≤ 2^e :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hGap : 33*(2^alpha*3^beta) < 32*2^e := by
      calc
        _ = 2^alpha*(33*3^beta) := by ac_rfl
        _ < 2^alpha*(32*2^(binaryAllowance beta+1)) :=
          Nat.mul_lt_mul_of_pos_left (allowance_gap hb) (by positivity)
        _ = 32*2^(alpha+(binaryAllowance beta+1)) := by
          rw [pow_add (2:ℕ) alpha (binaryAllowance beta+1)]
          ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ hPow
    exact (not_lt_of_ge (hNear.trans (Nat.mul_le_mul_left _ hCost))) hGap

  have allowance_with_indicator {b : ℕ} (hb : b ≤ 8) :
      binaryAllowance b + (if 0 < b then 1 else 0) ≤ 2*b := by
    interval_cases b <;> decide

  let RootPath (children : ℕ → Finset ℕ) :=
    ReflTransGen (fun p q => q ∈ children p)

  let RootedSupport (Q roots : Finset ℕ) (children : ℕ → Finset ℕ) : Prop :=
    roots ⊆ Q ∧
    (∀ {p q : ℕ}, p ∈ Q → q ∈ children p → q ∈ Q) ∧
    (∀ {p r : ℕ}, p ∈ Q → r ∈ roots → r ∉ children p) ∧
    (∀ {p q t : ℕ}, p ∈ Q → q ∈ Q → t ∈ children p → t ∈ children q → p = q) ∧
    (∀ {p : ℕ}, p ∈ Q → ∃ r ∈ roots, RootPath children r p)

  have iterate_from_roots (roots : Finset ℕ) (children : ℕ → Finset ℕ) (n : ℕ) :
      ∀ p ∈ (fun S : Finset ℕ => S ∪ S.biUnion children)^[n] roots,
        ∃ r ∈ roots, RootPath children r p := by
    induction n with
    | zero =>
      intro p hp
      exact ⟨p,hp,.refl⟩
    | succ n ih =>
      intro p hp
      rw [iterate_succ_apply'] at hp
      rcases mem_union.mp hp with hOld | hNew
      · exact ih p hOld
      · obtain ⟨q,hq,hEdge⟩ := mem_biUnion.mp hNew
        obtain ⟨r,hr,hPath⟩ := ih q hq
        exact ⟨r,hr,hPath.tail hEdge⟩

  have path_mem {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) {r p : ℕ} (hr : r ∈ roots) (hPath : RootPath children r p) : p ∈ Q := by
    induction hPath with
    | refl => exact forest.1 hr
    | tail _ edge ih => exact forest.2.1 ih edge

  have root_unique {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) {r s p : ℕ} (hr : r ∈ roots) (hs : s ∈ roots)
      (hR : RootPath children r p) (hS : RootPath children s p) : r = s := by
    induction hR with
    | refl =>
      rcases hS.cases_tail with hEq | ⟨prev,hPrev,hEdge⟩
      · exact hEq
      · exact (forest.2.2.1 ((path_mem forest) hs hPrev) hr hEdge).elim
    | @tail prev t hPrev hEdge ih =>
      rcases hS.cases_tail with hEq | ⟨other,hOther,hLast⟩
      · subst t
        exact (forest.2.2.1 ((path_mem forest) hr hPrev) hs hEdge).elim
      · have hEq := forest.2.2.2.1 ((path_mem forest) hr hPrev)
          ((path_mem forest) hs hOther) hEdge hLast
        subst other
        exact ih hOther

  let rootOf {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) (p : ℕ) : ℕ :=
    if hp : p ∈ Q then Classical.choose (forest.2.2.2.2 hp) else p

  have root_spec {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) {p : ℕ} (hp : p ∈ Q) :
      (rootOf forest) p ∈ roots ∧ RootPath children ((rootOf forest) p) p := by
    simp only [rootOf, dif_pos hp]
    exact Classical.choose_spec (forest.2.2.2.2 hp)

  have root_self {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) {r : ℕ} (hr : r ∈ roots) : (rootOf forest) r = r := by
    obtain ⟨hRoot,hPath⟩ := (root_spec forest) (forest.1 hr)
    exact (root_unique forest) hRoot hr hPath .refl

  have root_edge {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) {p t : ℕ} (hp : p ∈ Q) (hEdge : t ∈ children p) :
      (rootOf forest) t = (rootOf forest) p := by
    obtain ⟨hRootP,hPathP⟩ := (root_spec forest) hp
    obtain ⟨hRootT,hPathT⟩ := (root_spec forest) (forest.2.1 hp hEdge)
    exact (root_unique forest) hRootT hRootP hPathT (hPathP.tail hEdge)

  let region {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) (R : Finset ℕ) : Finset ℕ :=
    Q.filter (fun p => (rootOf forest) p ∈ R)

  have region_mono {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) {R S : Finset ℕ} (hRS : R ⊆ S) : (region forest) R ⊆ (region forest) S := by
    intro p hp
    obtain ⟨hpQ,hpR⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hpQ,hRS hpR⟩

  have region_all {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) : (region forest) roots = Q := by
    ext p
    exact ⟨fun hp => (mem_filter.mp hp).1, fun hp => mem_filter.mpr ⟨hp,((root_spec forest) hp).1⟩⟩

  have region_sdiff {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) (R S : Finset ℕ) :
      (region forest) (R \ S) = (region forest) R \ (region forest) S := by
    ext p
    by_cases hp : p ∈ Q <;> simp [region,hp]

  have root_in_region {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) {R : Finset ℕ} (hR : R ⊆ roots) : R ⊆ (region forest) R := by
    intro r hr
    exact mem_filter.mpr ⟨forest.1 (hR hr),by rwa [(root_self forest) (hR hr)]⟩

  have children_region {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) {R : Finset ℕ} (hR : R ⊆ roots) :
      ((region forest) R).biUnion children = (region forest) R \ R := by
    ext t
    constructor
    · intro ht
      obtain ⟨p,hp,hChild⟩ := mem_biUnion.mp ht
      obtain ⟨hpQ,hpRoot⟩ := mem_filter.mp hp
      have htRoot : (rootOf forest) t ∈ R := by rwa [(root_edge forest) hpQ hChild]
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨forest.2.1 hpQ hChild,htRoot⟩,
        fun htr => forest.2.2.1 hpQ (hR htr) hChild⟩
    · intro ht
      obtain ⟨htRegion,htNotRoot⟩ := mem_sdiff.mp ht
      obtain ⟨htQ,htRoot⟩ := mem_filter.mp htRegion
      rcases ((root_spec forest) htQ).2.cases_tail with hEq | ⟨prev,hPrev,hEdge⟩
      · exact (htNotRoot (hEq ▸ htRoot)).elim
      · have hp := (path_mem forest) (hR htRoot) hPrev
        have hpRoot : (rootOf forest) prev ∈ R := by
          rwa [← (root_edge forest) hp hEdge]
        exact mem_biUnion.mpr ⟨prev,mem_filter.mpr ⟨hp,hpRoot⟩,hEdge⟩

  let largePrimeFactors (x : ℕ) := x.primeFactors.filter (3 < ·)

  let seed (a : ℕ) : ℕ := 2^a+1

  let children (p : ℕ) := largePrimeFactors (p+1)

  let support (a : ℕ) :=
    (fun S : Finset ℕ => S ∪ S.biUnion children)^[a+1] (largePrimeFactors (seed a))

  let Balanced (a : ℕ) (Q : Finset ℕ) : Prop :=
    seed a*8192*(∏ p ∈ Q, (p+1)) = 2^(a+1)*6561*(∏ p ∈ Q, p)

  let SimpleAboveThree (x : ℕ) : Prop :=
    ∀ p : ℕ, p.Prime → 3 < p → ¬ p*p ∣ x

  let shiftCharge (S : Finset ℕ) (p : ℕ) : ℕ :=
    ∑ q ∈ S, (q+1).factorization p

  have mem_largePrimeFactors {x p : ℕ} (hx : x ≠ 0) :
      p ∈ largePrimeFactors x ↔ p.Prime ∧ 3 < p ∧ p ∣ x := by
    simp only [largePrimeFactors, mem_filter, Nat.mem_primeFactors]
    exact ⟨fun ⟨⟨hp,hd,_⟩,hl⟩ => ⟨hp,hl,hd⟩, fun ⟨hp,hl,hd⟩ => ⟨⟨hp,hd,hx⟩,hl⟩⟩

  have balance_forest {a : ℕ} (hBalance : Balanced a (support a)) :
      RootedSupport (support a) (largePrimeFactors (seed a)) children ∧
      SimpleAboveThree (seed a) ∧ ∀ p ∈ support a, SimpleAboveThree (p+1) := by
    have hPrime (p : ℕ) (hp : p ∈ support a) : p.Prime ∧ p ≠ 2 :=
      ⟨(OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.primes_in_support a p hp).1, by
        have hLarge := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.primes_in_support a p hp).2
        omega⟩
    have hK : ∀ p : ℕ, p.Prime → p ∣ 6561 → p ∈ ({3} : Finset ℕ) := by
      intro p hp hd
      have hThree : p ∣ 3 := hp.dvd_of_dvd_pow (n := 8) hd
      exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hThree)
    obtain ⟨hClosed,hRoot,hUnique,hNoParent,hSimple,hSimpleShift,_⟩ :=
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts (m := a) (K := 6561) (K' := 8192) hPrime hK (by
        dsimp only [Balanced,seed] at hBalance
        exact hBalance)
    have hSmall (p : ℕ) (hp : 3 < p) : p ≠ 2 ∧ p ∉ ({3} : Finset ℕ) := by simp; omega
    have hFacts (p : ℕ) (hp : p ∈ largePrimeFactors (seed a)) := 
      (mem_largePrimeFactors (Nat.succ_ne_zero _)).mp hp
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro r hr
      obtain ⟨hP,hLarge,hDvd⟩ := hFacts r hr
      exact hRoot r hP (hSmall r hLarge).1 (hSmall r hLarge).2 hDvd
    · intro p q hp hq
      obtain ⟨hP,hLarge,hDvd⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.child_iff.mp hq
      exact hClosed q hP (hSmall q hLarge).1 (hSmall q hLarge).2 p hp hDvd
    · intro p r hp hr hChild
      obtain ⟨hP,hLarge,hDvd⟩ := hFacts r hr
      exact hNoParent r hP (hSmall r hLarge).1 (hSmall r hLarge).2 hDvd p hp
        (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.child_iff.mp hChild).2.2
    · intro p q t hp hq ht ht'
      obtain ⟨hP,hLarge,hDvd⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.child_iff.mp ht
      exact hUnique t hP (hSmall t hLarge).1 (hSmall t hLarge).2 p hp q hq hDvd
        (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.child_iff.mp ht').2.2
    · intro p hp
      exact iterate_from_roots _ _ _ p hp
    · intro r hr hl
      exact hSimple r hr (hSmall r hl).1 (hSmall r hl).2
    · intro p hp r hr hl
      exact hSimpleShift r hr (hSmall r hl).1 (hSmall r hl).2 p hp

  have odd_simple_factorization {x : ℕ} (hOdd : Odd x) (hSimple : SimpleAboveThree x) :
      x = 3^(x.factorization 3) * ∏ r ∈ largePrimeFactors x, r := by
    have hPred : x-1+1 = x := Nat.sub_add_cancel hOdd.pos
    have hTwo : x.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hOdd.not_two_dvd_nat
    have hFactor := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.factor_successor (p := x-1) (fun r hr => by
      obtain ⟨hP,hLarge,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.child_iff.mp hr
      rw [hPred]
      exact hSimple r hP hLarge)
    rw [hPred,hTwo,pow_zero,one_mul] at hFactor
    simpa only [largePrimeFactors,hPred] using hFactor

  have region_balance {Q roots : Finset ℕ}
      (forest : RootedSupport Q roots children)
      (hSimpleShift : ∀ p ∈ Q, SimpleAboveThree (p+1))
      {x : ℕ} (hOdd : Odd x) (hSimple : SimpleAboveThree x)
      (hRoots : largePrimeFactors x ⊆ roots) :
      let S := (region forest) (largePrimeFactors x)
      x * (∏ p ∈ S, (p+1)) =
        2^(shiftCharge S 2) * 3^(x.factorization 3+shiftCharge S 3) * ∏ p ∈ S, p := by
    intro S
    let R := largePrimeFactors x
    have hSub : S ⊆ Q := filter_subset _ _
    have hRSub : R ⊆ S := (root_in_region forest) hRoots
    have hDisjoint : (S : Set ℕ).PairwiseDisjoint children := by
      intro p hp q hq hn
      exact disjoint_left.mpr (fun t ht ht' => hn (forest.2.2.2.1
        (hSub hp) (hSub hq) ht ht'))
    have hChildProduct : (∏ p ∈ S, ∏ q ∈ children p, q) = ∏ p ∈ S \ R, p := by
      rw [← prod_biUnion hDisjoint, (children_region forest) hRoots]
    have hTerms := prod_congr (s₁ := S) (s₂ := S) rfl (fun p hp =>
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.factor_successor (p := p) (fun r hr => by
        obtain ⟨hP,hLarge,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.child_iff.mp hr
        exact hSimpleShift p (hSub hp) r hP hLarge))
    rw [prod_mul_distrib,prod_mul_distrib,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,hChildProduct] at hTerms
    calc
      _ = (3^(x.factorization 3) * ∏ r ∈ R, r) *
          (2^(shiftCharge S 2) * 3^(shiftCharge S 3) * ∏ p ∈ S \ R, p) := by
        exact congrArg₂ Nat.mul (odd_simple_factorization hOdd hSimple) hTerms
      _ = 2^(shiftCharge S 2) * (3^(x.factorization 3)*3^(shiftCharge S 3)) *
          ((∏ p ∈ S \ R, p)*(∏ r ∈ R, r)) := by ac_rfl
      _ = _ := by rw [← pow_add, prod_sdiff hRSub]

  have region_cost {Q roots : Finset ℕ}
      (forest : RootedSupport Q roots children)
      (hPrimes : ∀ p ∈ Q, p.Prime) (hSimpleShift : ∀ p ∈ Q, SimpleAboveThree (p+1))
      {x : ℕ} (hOdd : Odd x) (hSimple : SimpleAboveThree x)
      (hRoots : largePrimeFactors x ⊆ roots) :
      let S := (region forest) (largePrimeFactors x)
      x ≤ 2^(shiftCharge S 2) * 3^(x.factorization 3+shiftCharge S 3) := by
    intro S
    have hSub : S ⊆ Q := filter_subset _ _
    have hPositive : 0 < ∏ p ∈ S, p := prod_pos fun p hp => (hPrimes p (hSub hp)).pos
    apply Nat.le_of_mul_le_mul_right ?_ hPositive
    calc
      _ ≤ x*(∏ p ∈ S, (p+1)) := Nat.mul_le_mul_left _ (prod_le_prod' fun p _ => Nat.le_succ p)
      _ = _ := region_balance forest hSimpleShift hOdd hSimple hRoots

  have seedOdd {a : ℕ} (ha : a ≠ 0) : Odd (seed a) :=
    (Even.pow_of_ne_zero (by decide : Even 2) ha).add_one

  have total_charges {a : ℕ} (ha : a ≠ 0) (hBalance : Balanced a (support a)) :
      shiftCharge (support a) 2+12 = a ∧
        (seed a).factorization 3+shiftCharge (support a) 3 = 8 := by
    let Q := support a
    change seed a*8192*(∏ p ∈ Q, (p+1)) = 2^(a+1)*6561*(∏ p ∈ Q, p) at hBalance
    obtain ⟨forest,hSimple,hSimpleShift⟩ := balance_forest hBalance
    have hProduct := region_balance forest hSimpleShift (seedOdd ha) hSimple (Subset.refl _)
    dsimp only at hProduct
    rw [(region_all forest)] at hProduct
    have hPos : 0 < ∏ p ∈ Q, p :=
      prod_pos fun p hp => (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.primes_in_support a p hp).1.pos
    have hEq : 2^(shiftCharge Q 2+13)*3^((seed a).factorization 3+shiftCharge Q 3) =
        2^(a+1)*3^8 := by
      apply Nat.eq_of_mul_eq_mul_right hPos
      rw [pow_add (2:ℕ) (shiftCharge Q 2) 13, show (2:ℕ)^13 = 8192 by decide]
      calc
        _ = (2^(shiftCharge Q 2)*3^((seed a).factorization 3+shiftCharge Q 3)*
            ∏ p ∈ Q, p)*8192 := by ac_rfl
        _ = (seed a*8192)*(∏ p ∈ Q, (p+1)) := by rw [← hProduct]; ac_rfl
        _ = _ := hBalance
    have hTwo := congrArg (padicValNat 2) hEq
    have hThree := congrArg (padicValNat 3) hEq
    rw [padicValNat_mul_pow_left _ _ (by decide : 2 ≠ 3),
        padicValNat_mul_pow_left _ _ (by decide : 2 ≠ 3)] at hTwo
    rw [padicValNat_mul_pow_right _ _ (by decide : 3 ≠ 2),
        padicValNat_mul_pow_right _ _ (by decide : 3 ≠ 2)] at hThree
    change shiftCharge (support a) 2+13 = a+1 at hTwo
    exact ⟨by omega,hThree⟩

  have seed_dvd_of_odd {d a : ℕ} (hOdd : Odd a) (hDiv : d ∣ a) : seed d ∣ seed a := by
    obtain ⟨k,hk⟩ := hDiv
    have hProd : Odd (d*k) := hk ▸ hOdd
    rw [hk]
    exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.old_seed (Nat.odd_mul.mp hProd).2

  have large_factors_mono {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hDiv : m ∣ n) :
      largePrimeFactors m ⊆ largePrimeFactors n := by
    intro p hp
    obtain ⟨hP,hLarge,hDvd⟩ := (mem_largePrimeFactors hm).mp hp
    exact (mem_largePrimeFactors hn).mpr ⟨hP,hLarge,hDvd.trans hDiv⟩

  have large_factors_quotient {y x z : ℕ} (hy : y ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0)
      (hProd : z = y*x) (hSimple : SimpleAboveThree z) :
      largePrimeFactors x = largePrimeFactors z \ largePrimeFactors y := by
    ext p
    rw [mem_sdiff,mem_largePrimeFactors hx,mem_largePrimeFactors hy,mem_largePrimeFactors hz]
    constructor
    · intro h
      refine ⟨⟨h.1,h.2.1,?_⟩,?_⟩
      · rw [hProd]
        exact h.2.2.mul_left _
      · intro hp
        apply hSimple p h.1 h.2.1
        rw [hProd]
        exact Nat.mul_dvd_mul hp.2.2 h.2.2
    · rintro ⟨⟨hP,hLarge,hDvd⟩,hn⟩
      rw [hProd] at hDvd
      exact ⟨hP,hLarge,(hP.dvd_mul.mp hDvd).resolve_left (fun hp => hn ⟨hP,hLarge,hp⟩)⟩

  let SeedForest (a : ℕ) :=
    RootedSupport (support a) (largePrimeFactors (seed a)) children

  let prefixSupport {a : ℕ} (forest : SeedForest a) (d : ℕ) :=
    (region forest) (largePrimeFactors (seed d))

  let prefixAlpha {a : ℕ} (forest : SeedForest a) (d : ℕ) :=
    shiftCharge (prefixSupport forest d) 2

  let prefixBeta {a : ℕ} (forest : SeedForest a) (d : ℕ) :=
    (seed d).factorization 3 + shiftCharge (prefixSupport forest d) 3

  have prefixBeta_le_eight {a d : ℕ} (forest : SeedForest a)
      (hSeedDiv : seed d ∣ seed a)
      (hTotal : (seed a).factorization 3 + shiftCharge (support a) 3 = 8) :
      prefixBeta forest d ≤ 8 := by
    have hSeed : (seed d).factorization 3 ≤ (seed a).factorization 3 :=
      (Nat.factorization_le_iff_dvd (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)).mpr hSeedDiv 3
    have hShift : shiftCharge (prefixSupport forest d) 3 ≤ shiftCharge (support a) 3 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    rw [← hTotal]
    exact Nat.add_le_add hSeed hShift

  have is_seed_divisible_by_three {d : ℕ} (hd : Odd d) : 3 ∣ seed d := by
    have h := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.seed_mod_three d hd
    change 2^d%3=2 at h
    change 3 ∣ 2^d+1
    omega

  have quotient_by_three_factor {d x : ℕ} (hd : Odd d)
      (hProduct : seed (d*3) = seed d*x) : 3 ∣ x := by
    obtain ⟨w,hw,hm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.quotient_mod_three (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.seed_mod_three d hd) 1
    have hSame : seed d*w = seed d*x := by
      calc
        _ = (2^d)^3+1 := hw
        _ = seed (d*3) := by simp only [seed,pow_mul]
        _ = _ := hProduct
    have hEq := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < seed d) hSame
    rw [← hEq]
    omega

  have initial_prefix {a d : ℕ} (forest : SeedForest a)
      (hPrimes : ∀ p ∈ support a, p.Prime) (hSimple : SimpleAboveThree (seed a))
      (hSimpleShift : ∀ p ∈ support a, SimpleAboveThree (p+1))
      (hTotal : (seed a).factorization 3 + shiftCharge (support a) 3 = 8)
      (hOddA : Odd a) (hOddD : Odd d) (hDvd : d ∣ a) :
      d+1 ≤ prefixAlpha forest d+2*prefixBeta forest d := by
    have hDiv := seed_dvd_of_odd hOddA hDvd
    have hRoots := large_factors_mono (Nat.succ_ne_zero _) (Nat.succ_ne_zero _) hDiv
    have hSimpleD : SimpleAboveThree (seed d) :=
      fun p hp hl h => hSimple p hp hl (h.trans hDiv)
    have hCost := region_cost forest hPrimes hSimpleShift (seedOdd hOddD.pos.ne') hSimpleD hRoots
    have hNear : 32*2^d ≤ 33*seed d := by
      change 32*2^d ≤ 33*(2^d+1)
      omega
    have hBeta := prefixBeta_le_eight forest hDiv hTotal
    have hCharge := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero _)
      (is_seed_divisible_by_three hOddD)
    have hBetaPos : 0 < prefixBeta forest d := Nat.lt_of_lt_of_le hCharge (Nat.le_add_right _ _)
    have hBound : d ≤ prefixAlpha forest d+binaryAllowance (prefixBeta forest d) :=
      seed_stage_allowance hBeta hNear hCost
    have hLocal := allowance_with_indicator hBeta
    rw [if_pos hBetaPos] at hLocal
    calc
      d+1 ≤ (prefixAlpha forest d+binaryAllowance (prefixBeta forest d))+1 :=
        Nat.add_le_add_right hBound 1
      _ = prefixAlpha forest d+(binaryAllowance (prefixBeta forest d)+1) := Nat.add_assoc _ _ _
      _ ≤ _ := Nat.add_le_add_left hLocal _

  let flagged (p : ℕ) : Bool := decide (p = 3 ∨ p%3 = 2)

  have extend_prefix {a d r : ℕ} (forest : SeedForest a)
      (hPrimes : ∀ p ∈ support a, p.Prime) (hSimple : SimpleAboveThree (seed a))
      (hSimpleShift : ∀ p ∈ support a, SimpleAboveThree (p+1))
      (hTotal : (seed a).factorization 3 + shiftCharge (support a) 3 = 8)
      (hOddA : Odd a) (hOddD : Odd d) (hOddR : Odd r) (hFive : 5 ≤ d) (hDvd : d*r ∣ a) :
      d*r+prefixAlpha forest d+2*prefixBeta forest d+(if flagged r then 1 else 0) ≤
        d+prefixAlpha forest (d*r)+2*prefixBeta forest (d*r) := by
    have hDiv := seed_dvd_of_odd hOddA hDvd
    have hSimpleNew : SimpleAboveThree (seed (d*r)) :=
      fun p hp hl h => hSimple p hp hl (h.trans hDiv)
    obtain ⟨x,hX⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.old_seed (d := d) hOddR
    change seed (d*r) = seed d*x at hX
    have hProductOdd : Odd (seed d*x) := hX ▸ seedOdd (Nat.mul_ne_zero hOddD.pos.ne' hOddR.pos.ne')
    have hOddX := (Nat.odd_mul.mp hProductOdd).2
    have hXpos := hOddX.pos
    have hXdiv : x ∣ seed (d*r) := by rw [hX]; exact dvd_mul_left _ _
    have hDividend : seed d ∣ seed (d*r) := ⟨x,hX⟩
    have hSimpleX : SimpleAboveThree x :=
      fun p hp hLarge hSq => hSimpleNew p hp hLarge (hSq.trans hXdiv)
    have hRootsNew := large_factors_mono (Nat.succ_ne_zero _) (Nat.succ_ne_zero _) hDiv
    have hRootsX := large_factors_mono hXpos.ne' (Nat.succ_ne_zero _) (hXdiv.trans hDiv)
    have hRootsOld := large_factors_mono (Nat.succ_ne_zero _) (Nat.succ_ne_zero _) hDividend
    let S := (region forest) (largePrimeFactors x)
    let alpha := shiftCharge S 2
    let beta := x.factorization 3 + shiftCharge S 3
    have hXroots : largePrimeFactors x = largePrimeFactors (seed (d*r)) \ largePrimeFactors (seed d) :=
      large_factors_quotient (Nat.succ_ne_zero _) hXpos.ne' (Nat.succ_ne_zero _) hX hSimpleNew
    have hSupport : S = prefixSupport forest (d*r) \ prefixSupport forest d := by
      change (region forest) (largePrimeFactors x) = _
      rw [hXroots,(region_sdiff forest)]
    have hSub : prefixSupport forest d ⊆ prefixSupport forest (d*r) := (region_mono forest) hRootsOld
    have hSum (p : ℕ) :
        shiftCharge S p + shiftCharge (prefixSupport forest d) p =
          shiftCharge (prefixSupport forest (d*r)) p := by
      dsimp only [shiftCharge]
      rw [hSupport, sum_sdiff hSub]
    have hFact : (seed (d*r)).factorization 3 = (seed d).factorization 3 + x.factorization 3 := by
      rw [hX, Nat.factorization_mul (Nat.succ_ne_zero _) hXpos.ne', Finsupp.add_apply]
    have hA : prefixAlpha forest d+alpha = prefixAlpha forest (d*r) := by
      have := hSum 2
      change alpha + prefixAlpha forest d = prefixAlpha forest (d*r) at this
      omega
    have hB : prefixBeta forest d+beta = prefixBeta forest (d*r) := by
      have := hSum 3
      change (seed d).factorization 3 + shiftCharge (prefixSupport forest d) 3 +
        (x.factorization 3 + shiftCharge S 3) =
        (seed (d*r)).factorization 3 + shiftCharge (prefixSupport forest (d*r)) 3
      omega
    have hStageBeta : beta ≤ 8 := by
      have := prefixBeta_le_eight forest hDiv hTotal
      omega
    have hIsPositive : flagged r → 0 < beta := by
      intro hFlag
      have hCond : r=3 ∨ r%3=2 := by simpa [flagged] using hFlag
      rcases hCond with rfl | hr
      · exact Nat.lt_of_lt_of_le (Nat.prime_three.factorization_pos_of_dvd hXpos.ne'
          (quotient_by_three_factor hOddD hX)) (Nat.le_add_right _ _)
      · have hGrow := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.new_bad_root hOddD hOddR hr hSimpleNew
        let before := (largePrimeFactors (seed d)).filter (fun p => p%3=2)
        let after := (largePrimeFactors (seed (d*r))).filter (fun p => p%3=2)
        change before.card < after.card at hGrow
        have hFresh : ∃ p, p ∈ after ∧ p ∉ before := by
          by_contra! hNo
          exact (not_lt_of_ge (card_le_card hNo)) hGrow
        obtain ⟨p,hp,hpNot⟩ := hFresh
        obtain ⟨hpNew,hpMod⟩ := mem_filter.mp hp
        have hpX : p ∈ largePrimeFactors x := by
          rw [hXroots]
          exact mem_sdiff.mpr ⟨hpNew, fun hOld => hpNot (mem_filter.mpr ⟨hOld,hpMod⟩)⟩
        have hpS : p ∈ S := (root_in_region forest) hRootsX hpX
        have hp3 : 3 ∣ p+1 := by change p%3=2 at hpMod; omega
        have hOne : 0 < (p+1).factorization 3 :=
          Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero _) hp3
        have hSummand : (p+1).factorization 3 ≤ shiftCharge S 3 :=
          single_le_sum (fun q _ => Nat.zero_le ((q+1).factorization 3)) hpS
        change 0 < x.factorization 3+shiftCharge S 3
        omega
    have hLe : d ≤ d*r := Nat.le_mul_of_pos_right _ hOddR.pos
    let e := d*r-d
    have hE : d+e=d*r := by dsimp [e]; omega
    have hNear : 32*2^e ≤ 33*x := seed_quotient_near_binary hFive (by
      rw [hE]
      exact hX.symm)
    have hCost : x ≤ 2^alpha*3^beta :=
      region_cost forest hPrimes hSimpleShift hOddX hSimpleX hRootsX
    have hBound := seed_stage_allowance hStageBeta hNear hCost
    have hLocal := allowance_with_indicator hStageBeta
    have hFlagLe : (if flagged r then 1 else 0) ≤ if 0 < beta then 1 else 0 := by
      split
      · rename_i h
        rw [if_pos (hIsPositive h)]
      · exact Nat.zero_le _
    omega

  have prefix_chain {a : ℕ} (forest : SeedForest a)
      (hPrimes : ∀ p ∈ support a, p.Prime) (hSimple : SimpleAboveThree (seed a))
      (hSimpleShift : ∀ p ∈ support a, SimpleAboveThree (p+1))
      (hTotal : (seed a).factorization 3 + shiftCharge (support a) 3 = 8) (hOddA : Odd a)
      (L : List ℕ) :
      ∀ d, Odd d → 5 ≤ d → (∀ p ∈ L, Odd p) → a = d*L.prod →
        a+(L.filter flagged).length+prefixAlpha forest d+2*prefixBeta forest d ≤
          d+prefixAlpha forest a+2*prefixBeta forest a := by
    induction L with
    | nil =>
      intro d _ _ _ hProd
      simp only [List.prod_nil,Nat.mul_one] at hProd
      subst d
      simp
    | cons p L ih =>
      intro d hd hFive hOdd hProd
      have hp := hOdd p List.mem_cons_self
      have hNewProd : a = (d*p)*L.prod := by simpa [List.prod_cons,Nat.mul_assoc] using hProd
      have hDvd : d*p ∣ a := ⟨L.prod,hNewProd⟩
      have hInc := extend_prefix forest hPrimes hSimple hSimpleShift hTotal hOddA hd hp hFive hDvd
      have hFiveNew := hFive.trans (Nat.le_mul_of_pos_right d hp.pos)
      have hNext := ih (d*p) (Nat.odd_mul.mpr ⟨hd,hp⟩) hFiveNew
        (fun q hq => hOdd q (List.mem_cons_of_mem _ hq)) hNewProd
      have hLength : ((p::L).filter flagged).length =
          (L.filter flagged).length+(if flagged p then 1 else 0) := by
        by_cases h : flagged p <;> simp [h]
      rw [hLength]
      omega

  have count_flagged (L : List ℕ) :
      (L.filter flagged).length = L.count 3+(L.filter fun p => p%3=2).length := by
    induction L with
    | nil => rfl
    | cons p L ih =>
      simp [flagged] at ih
      by_cases hEq : p = 3
      · subst p
        simp [flagged,List.count_cons]
        omega
      · by_cases hMod : p%3=2 <;> simp [flagged,List.count_cons,hEq,hMod] <;> omega

  let exponentMultiplicity (a : ℕ) : ℕ :=
    padicValNat 3 a + (a.primeFactorsList.filter (fun p => p%3=2)).length

  have exponent_multiplicity_bound {a p : ℕ} (hOdd : Odd a) (hp : p.Prime)
      (hFive : 5 ≤ p) (hDvd : p ∣ a) (hBalance : Balanced a (support a)) :
      exponentMultiplicity a ≤ 4 ∧ (p%3=1 → exponentMultiplicity a ≤ 3) := by
    obtain ⟨forest,hSimple,hSimpleShift⟩ := balance_forest hBalance
    obtain ⟨hTwo,hThree⟩ := total_charges hOdd.pos.ne' hBalance
    have hPrimes (q : ℕ) (hq : q ∈ support a) := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.primes_in_support a q hq).1
    let L := a.primeFactorsList.erase p
    have hMem := (Nat.mem_primeFactorsList_iff_dvd hOdd.pos.ne' hp).mpr hDvd
    have hPerm : (p::L).Perm a.primeFactorsList := (List.perm_cons_erase hMem).symm
    have hProd : a = p*L.prod := by
      have hEq := hPerm.prod_eq
      rw [Nat.prod_primeFactorsList hOdd.pos.ne',List.prod_cons] at hEq
      exact hEq.symm
    have hOddL (q : ℕ) (hq : q ∈ L) : Odd q :=
      odd_dvd_of_odd hOdd (Nat.dvd_of_mem_primeFactorsList (List.mem_of_mem_erase hq))
    have hStart := initial_prefix forest hPrimes hSimple hSimpleShift hThree hOdd
      (odd_dvd_of_odd hOdd hDvd) hDvd
    have hChain := prefix_chain forest hPrimes hSimple hSimpleShift hThree hOdd L p
      (odd_dvd_of_odd hOdd hDvd) hFive hOddL hProd
    have hFullA : prefixAlpha forest a = shiftCharge (support a) 2 := by
      change shiftCharge ((region forest) (largePrimeFactors (seed a))) 2 = _
      rw [(region_all forest)]
    have hFullB : prefixBeta forest a = 8 := by
      change (seed a).factorization 3+shiftCharge ((region forest) (largePrimeFactors (seed a))) 3 = _
      rw [(region_all forest),hThree]
    rw [hFullA,hFullB] at hChain
    have hRest : (L.filter flagged).length ≤ 3 := by omega
    have hCount : (a.primeFactorsList.filter flagged).length = exponentMultiplicity a := by
      rw [count_flagged,Nat.primeFactorsList_count_eq,Nat.factorization_def _ Nat.prime_three]
    have hTotalCount := (hPerm.filter flagged).length_eq
    rw [hCount] at hTotalCount
    have hCons : ((p::L).filter flagged).length =
        (L.filter flagged).length+(if flagged p then 1 else 0) := by
      by_cases h : flagged p <;> simp [h]
    rw [hCons] at hTotalCount
    have hAtMostOne : (if flagged p then 1 else 0 : ℕ) ≤ 1 := by split <;> decide
    refine ⟨by omega,?_⟩
    intro hMod
    have hNot : ¬ flagged p := by simp [flagged,show p ≠ 3 by omega,hMod]
    rw [if_neg hNot,Nat.add_zero] at hTotalCount
    omega
  exact exponent_multiplicity_bound hOdd hp hFive hDvd hBalance

end Erdos1052SeedStages

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3_H2_R1

open Finset Function Erdos1052SeedStages

/-- The remaining candidates with counted multiplicity at most three. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ a : ℕ, 262 ≤ a → Odd a →
    let roots := (2^a+1).primeFactors.filter (3 < ·)
    let Q := (fun s : Finset ℕ => s ∪ s.biUnion (fun p => (p+1).primeFactors.filter (3 < ·)))^[a+1] roots
    Disjoint Q {7,17,67,83,331,661} → 11 ∈ Q →
    (2^a+1)*8192*(∏ p ∈ Q, (p+1)) = 2^(a+1)*6561*(∏ p ∈ Q, p) →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) →
      a % (2*d) ≠ d) →
    padicValNat 3 a + (a.primeFactorsList.filter (fun p => p%3=2)).length ≤ 3 →
    3 ≤ roots.card → a ≤ A

/-- The saturated case. Every prime factor lies over residue zero or two modulo three. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ a : ℕ, 262 ≤ a → Odd a →
    let roots := (2^a+1).primeFactors.filter (3 < ·)
    let Q := (fun s : Finset ℕ => s ∪ s.biUnion (fun p => (p+1).primeFactors.filter (3 < ·)))^[a+1] roots
    Disjoint Q {7,17,67,83,331,661} → 11 ∈ Q →
    (2^a+1)*8192*(∏ p ∈ Q, (p+1)) = 2^(a+1)*6561*(∏ p ∈ Q, p) →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) →
      a % (2*d) ≠ d) →
    padicValNat 3 a + (a.primeFactorsList.filter (fun p => p%3=2)).length = 4 →
    (∀ p : ℕ, p.Prime → p ∣ a → p%3 ≠ 1) →
    3 ≤ roots.card → a ≤ A

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.H2 := by
  intro h1 h2
  obtain ⟨low,hLow⟩ := h1
  obtain ⟨high,hHigh⟩ := h2
  refine ⟨max low high,?_⟩
  intro a ha hOdd
  dsimp only
  intro hDis h11 hBalance hSieve _ hRoots
  have h27 : ¬27 ∣ a := by
    intro hDiv
    have hMod := Nat.dvd_iff_mod_eq_zero.mp hDiv
    have hParity := Nat.odd_iff.mp hOdd
    exact hSieve 27 (by decide) (by decide) (by decide) (by omega)
  obtain ⟨p,hPrime,hFive,hDiv⟩ := exists_large_prime_of_not_dvd_27 hOdd ha h27
  have hBound := (bounded_multiplicity hOdd hPrime hFive hDiv (by simpa only using hBalance)).1
  let counted := padicValNat 3 a + (a.primeFactorsList.filter (fun q => q%3=2)).length
  change counted ≤ 4 at hBound
  by_cases hSmall : counted ≤ 3
  · exact (hLow a ha hOdd hDis h11 hBalance hSieve hSmall hRoots).trans (le_max_left _ _)
  · have hEq : counted = 4 := by omega
    have hNoGood (q : ℕ) (hq : q.Prime) (hDivQ : q ∣ a) : q%3 ≠ 1 := by
      intro hOne
      have hLarge : 5 ≤ q := by
        by_contra! hSmallQ
        have hTwo := hq.two_le
        interval_cases q <;> first | contradiction | exact (by decide : ¬Nat.Prime 4) hq
      have hThree := (bounded_multiplicity hOdd hq hLarge hDivQ (by simpa only using hBalance)).2 hOne
      change counted ≤ 3 at hThree
      omega
    exact (hHigh a ha hOdd hDis h11 hBalance hSieve hEq hNoGood hRoots).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3_H2_R1
