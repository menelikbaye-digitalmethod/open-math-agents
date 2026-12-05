import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H2_R1
import Mathlib.Logic.Relation
import Mathlib.NumberTheory.ArithmeticFunction.Misc

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H2.R1.H2.R1.H3.R1 of step Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H2.R1.H2.R1.H3
-- Credit: @0xQueenQ

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H2_R1_H3_R1

open Finset ArithmeticFunction
open scoped BigOperators Classical

private theorem distinct_suppliers_disjoint (S : Finset ℕ) (b u : ℕ)
    (hS : ∀ r ∈ S, r.Prime ∧ 3 ≤ r ∧ ¬ r ∣ b)
    (heq : u * (∏ q ∈ S, (1 + q)) = (2 * b) * (∏ q ∈ S, q)) :
    (S : Set ℕ).PairwiseDisjoint (fun p => S.filter (fun r => r ∣ 1 + p)) := by
  classical
  intro p hp q hq hpq
  apply Finset.disjoint_left.mpr
  intro r hrp hrq
  obtain ⟨hr, hdivp⟩ := Finset.mem_filter.mp hrp
  have hdivq := (Finset.mem_filter.mp hrq).2
  obtain ⟨hprime, hthree, hnot⟩ := hS r hr
  have hb : b ≠ 0 := fun e => hnot (e ▸ dvd_zero r)
  have h2b : 2 * b ≠ 0 := Nat.mul_ne_zero (by decide) hb
  have prodne : (∏ i ∈ S, i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i hi => (hS i hi).1.ne_zero)
  have upos : u ≠ 0 := by
    intro hu
    rw [hu, zero_mul] at heq
    exact (Nat.mul_ne_zero h2b prodne) heq.symm
  have hshift : (∏ i ∈ S, (1 + i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => by omega)
  have hrightFactor : (2 * b).factorization r = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hdiv
    exact (hprime.dvd_mul.mp hdiv).elim
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) hnot
  have hright : (∏ i ∈ S, i).factorization r = 1 := by
    rw [Nat.factorization_prod_apply (fun i hi => (hS i hi).1.ne_zero)]
    rw [Finset.sum_eq_single r]
    · simp [hprime.factorization]
    · intro i hi hir
      apply Nat.factorization_eq_zero_of_not_dvd
      exact fun hdiv => hir ((Nat.prime_dvd_prime_iff_eq hprime (hS i hi).1).mp hdiv).symm
    · exact fun hm => (hm hr).elim
  have hbudget := congrArg (fun n : ℕ => n.factorization r) heq
  rw [Nat.factorization_mul upos hshift, Nat.factorization_mul h2b prodne] at hbudget
  simp only [Finsupp.add_apply] at hbudget
  rw [hrightFactor, hright, Nat.factorization_prod_apply (fun i _ => by omega)] at hbudget
  have hPair : ({p,q} : Finset ℕ) ⊆ S := Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hq)
  have hcost : ∑ i ∈ ({p,q} : Finset ℕ), (1+i).factorization r ≤
      ∑ i ∈ S, (1+i).factorization r := Finset.sum_le_sum_of_subset hPair
  rw [Finset.sum_pair hpq] at hcost
  have hpPos := hprime.factorization_pos_of_dvd (by omega : 1 + p ≠ 0) hdivp
  have hqPos := hprime.factorization_pos_of_dvd (by omega : 1 + q ≠ 0) hdivq
  omega



open Finset ArithmeticFunction
open scoped BigOperators

private theorem cardFactors_product_of_primes {T : Finset ℕ} {primeOf : ℕ → ℕ}
    (h : ∀ p ∈ T, (primeOf p).Prime) :
    cardFactors (∏ p ∈ T, primeOf p) = T.card := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
    have hpPrime := h p (Finset.mem_insert_self p T)
    have htPrime q (hq : q ∈ T) := h q (Finset.mem_insert_of_mem hq)
    have hnonzero : (∏ q ∈ T, primeOf q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun q hq => (htPrime q hq).ne_zero)
    rw [Finset.prod_insert hp, Finset.card_insert_of_notMem hp,
      cardFactors_mul hpPrime.ne_zero hnonzero, cardFactors_apply_prime hpPrime, ih htPrime]
    exact Nat.add_comm 1 _

/-- A terminal successor with an odd factor contributes a prime to the fixed odd core. -/
theorem nonmersenne_terminal_bound (c a u : ℕ) (S : Finset ℕ)
    (hc : c ≠ 0) (hS : ∀ p ∈ S, p.Prime)
    (eqn : u * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    (S.filter (fun p => (S.filter (fun r => r ∣ 1 + p)).card = 0 ∧
      ordCompl[2] (1 + p) ≠ 1)).card ≤ cardFactors c := by
  classical
  let T := S.filter (fun p => (S.filter (fun r => r ∣ 1 + p)).card = 0 ∧
    ordCompl[2] (1 + p) ≠ 1)
  let primeOf (p : ℕ) := (ordCompl[2] (1 + p)).minFac
  have pr p (hp : p ∈ T) : (primeOf p).Prime :=
    Nat.minFac_prime (Finset.mem_filter.mp hp).2.2
  have divOdd p : primeOf p ∣ ordCompl[2] (1 + p) := Nat.minFac_dvd _
  have divides p : primeOf p ∣ 1 + p := (divOdd p).trans (Nat.ordCompl_dvd _ _)
  have primeNe2 p : primeOf p ≠ 2 := by
    intro h
    apply Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + p ≠ 0)
    exact h ▸ divOdd p
  have notInS p (hp : p ∈ T) : primeOf p ∉ S := by
    intro member
    have hz := (Finset.mem_filter.mp hp).2.1
    have has : primeOf p ∈ S.filter (fun r => r ∣ 1 + p) :=
      Finset.mem_filter.mpr ⟨member, divides p⟩
    have pos := Finset.card_pos.mpr ⟨primeOf p, has⟩
    omega
  let Q := ∏ p ∈ T, primeOf p
  have qDvd : Q ∣ (2^(a+1) * (∏ p ∈ S, p)) * c := by
    have hT : T ⊆ S := Finset.filter_subset _ _
    have h1 : Q ∣ ∏ p ∈ T, (1 + p) :=
      Finset.prod_dvd_prod_of_dvd _ _ (fun p _ => divides p)
    have h2 : (∏ p ∈ T, (1 + p)) ∣ ∏ p ∈ S, (1 + p) := Finset.prod_dvd_prod_of_subset T S _ hT
    have h3 : Q ∣ u * ∏ p ∈ S, (1 + p) := (h1.trans h2).mul_left u
    rw [eqn] at h3
    convert h3 using 1
    rw [pow_succ]
    ac_rfl
  have cop : Nat.Coprime Q (2^(a+1) * ∏ p ∈ S, p) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    apply Nat.Coprime.mul_right
    · exact ((Nat.coprime_primes (pr p hp) Nat.prime_two).mpr (primeNe2 p)).pow_right _
    · apply Nat.coprime_prod_right_iff.mpr
      intro r hr
      exact (Nat.coprime_primes (pr p hp) (hS r hr)).mpr
        (fun e => notInS p hp (e ▸ hr))
  obtain ⟨d, hd⟩ := cop.dvd_of_dvd_mul_left qDvd
  have qNonzero : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (pr p hp).ne_zero)
  have hdNonzero : d ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hd
    exact hc hd
  change T.card ≤ cardFactors c
  rw [hd, cardFactors_mul qNonzero hdNonzero, cardFactors_product_of_primes pr]
  exact Nat.le_add_right _ _


open scoped Classical

private theorem comparableOrigins {edge : ℕ → ℕ → Prop}
    (unique : ∀ {x y z}, edge x z → edge y z → x = y)
    {x y z : ℕ} (hx : Relation.ReflTransGen edge x z) (hy : Relation.ReflTransGen edge y z) :
    Relation.ReflTransGen edge x y ∨ Relation.ReflTransGen edge y x := by
  induction hx generalizing y with
  | refl => exact Or.inr hy
  | @tail b c fromX lastX ih =>
    cases hy with
    | refl => exact Or.inl (fromX.tail lastX)
    | @tail d _ fromY lastY =>
      cases unique lastX lastY
      exact ih fromY

private theorem reachesDecreasing {edge : ℕ → ℕ → Prop} (decreases : ∀ {x y}, edge x y → y < x)
    {x y : ℕ} (h : Relation.ReflTransGen edge x y) : y ≤ x := by
  induction h with
  | refl => exact le_rfl
  | tail _ last previous => exact (decreases last).le.trans previous

private theorem siblingsCannotReach {edge : ℕ → ℕ → Prop}
    (unique : ∀ {x y z}, edge x z → edge y z → x = y)
    (decreases : ∀ {x y}, edge x y → y < x)
    {p x y : ℕ} (fromPtoX : edge p x) (fromPtoY : edge p y) (different : x ≠ y)
    (reaches : Relation.ReflTransGen edge x y) : False := by
  cases reaches with
  | refl => exact different rfl
  | @tail q _ reachQ last =>
    have eq := unique last fromPtoY
    subst q
    exact (Nat.not_lt_of_ge (reachesDecreasing decreases reachQ)) (decreases fromPtoX)

/-- Any children having no reachable marked terminal can be charged to distinct unmarked terminals. -/
theorem unmatchedChildrenLeUnmarkedTerminals (S : Finset ℕ) (edge : ℕ → ℕ → Prop)
    (edgeInS : ∀ {x y}, edge x y → x ∈ S ∧ y ∈ S)
    (unique : ∀ {x y z}, edge x z → edge y z → x = y)
    (decreases : ∀ {x y}, edge x y → y < x)
    (marked : ℕ → Prop) (p : ℕ) :
    let terminal := fun x => ∀ y, ¬ edge x y
    let markedTerminalReachable := fun x =>
      ∃ r ∈ S, Relation.ReflTransGen edge x r ∧ terminal r ∧ marked r
    (S.filter (fun x => edge p x ∧ ¬ markedTerminalReachable x)).card ≤
      (S.filter (fun r => terminal r ∧ ¬ marked r)).card := by
  classical
  let terminal (x : ℕ) := ∀ y, ¬ edge x y
  let containsMarkedLeaf (x : ℕ) :=
    ∃ r ∈ S, Relation.ReflTransGen edge x r ∧ terminal r ∧ marked r
  let unmarkedChildren := S.filter (fun x => edge p x ∧ ¬ containsMarkedLeaf x)
  let unmarkedLeaves := S.filter (fun r => terminal r ∧ ¬ marked r)
  have hasTerminal (x : ℕ) (hx : x ∈ S) :
      ∃ r ∈ S, Relation.ReflTransGen edge x r ∧ terminal r := by
    let T := S.filter (fun q => Relation.ReflTransGen edge x q)
    have hT : T.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx, Relation.ReflTransGen.refl⟩⟩
    let r := T.min' hT
    have hr : r ∈ T := Finset.min'_mem T hT
    obtain ⟨hrS, reached⟩ := Finset.mem_filter.mp hr
    refine ⟨r, hrS, reached, fun y e => ?_⟩
    have hy : y ∈ T := Finset.mem_filter.mpr ⟨(edgeInS e).2, reached.tail e⟩
    exact (Nat.not_lt_of_ge (Finset.min'_le T y hy)) (decreases e)
  have choiceTerminal (x : ℕ) (hx : x ∈ unmarkedChildren) :
      ∃ r ∈ unmarkedLeaves, Relation.ReflTransGen edge x r := by
    obtain ⟨hxS, _, lacksMarked⟩ := Finset.mem_filter.mp hx
    obtain ⟨r, hrS, reachR, hrTerm⟩ := hasTerminal x hxS
    exact ⟨r, Finset.mem_filter.mpr ⟨hrS, hrTerm,
      fun hrMarked => lacksMarked ⟨r, hrS, reachR, hrTerm, hrMarked⟩⟩, reachR⟩
  choose leaf leafIn reaches using choiceTerminal
  change unmarkedChildren.card ≤ unmarkedLeaves.card
  apply Finset.card_le_card_of_injOn (fun x => if hx : x ∈ unmarkedChildren then leaf x hx else 0)
  · intro x hx
    change x ∈ unmarkedChildren at hx
    change (if h : x ∈ unmarkedChildren then leaf x h else 0) ∈ unmarkedLeaves
    rw [dif_pos hx]
    exact leafIn x hx
  · intro x hx y hy heq
    change x ∈ unmarkedChildren at hx
    change y ∈ unmarkedChildren at hy
    change (if h : x ∈ unmarkedChildren then leaf x h else 0) =
      (if h : y ∈ unmarkedChildren then leaf y h else 0) at heq
    rw [dif_pos hx, dif_pos hy] at heq
    by_contra ne
    have reachX := reaches x hx
    have reachY := reaches y hy
    rw [← heq] at reachY
    have edgeX := (Finset.mem_filter.mp hx).2.1
    have edgeY := (Finset.mem_filter.mp hy).2.1
    exact (@comparableOrigins edge unique x y (leaf x hx) reachX reachY).elim
      (@siblingsCannotReach edge unique decreases p x y edgeX edgeY ne)
      (@siblingsCannotReach edge unique decreases p y x edgeY edgeX (Ne.symm ne))

/-- Bound the Mersenne primes that are immediate factors of a successor. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ p ∈ S, (S.filter (fun q => q ∣ 1 + p ∧ ordCompl[2] (1 + q) = 1)).card ≤ K

/-- Bound the immediate non-Mersenne branches that lead to a Mersenne terminal.
    This counts branches, regardless of how many terminals each one contains. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let edge := fun x y : ℕ => x ∈ S ∧ y ∈ S ∧ y ∣ 1 + x
      let reachesMersenne := fun q =>
        ∃ r ∈ S, Relation.ReflTransGen edge q r ∧ (∀ s, ¬ edge r s) ∧
          ordCompl[2] (1 + r) = 1
      ∀ p ∈ S, (S.filter (fun q => q ∣ 1 + p ∧ ordCompl[2] (1 + q) ≠ 1 ∧
        reachesMersenne q)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H2_R1.H3 := by
  classical
  intro immediate indirect c hc hpowerful
  obtain ⟨K, boundDirect⟩ := immediate c hc hpowerful
  obtain ⟨L, boundIndirect⟩ := indirect c hc hpowerful
  refine ⟨K + L + cardFactors c, ?_⟩
  intro a S
  dsimp only
  intro ha hcard hrange hprime equation
  let edge (x y : ℕ) := x ∈ S ∧ y ∈ S ∧ y ∣ 1 + x
  let children (q : ℕ) := S.filter (fun r => r ∣ 1 + q)
  let mersenne (q : ℕ) := ordCompl[2] (1 + q) = 1
  let target (q : ℕ) := ∃ r ∈ S, Relation.ReflTransGen edge q r ∧ (∀ s, ¬ edge r s) ∧ mersenne r
  have support q (hq : q ∈ S) : q.Prime ∧ 3 ≤ q ∧ ¬ q ∣ 2 ^ a * c :=
    ⟨(hprime q hq).1, (Finset.mem_Icc.mp (hrange hq)).1, (hprime q hq).2⟩
  have edgeInS {x y} (e : edge x y) : x ∈ S ∧ y ∈ S := ⟨e.1,e.2.1⟩
  have decreases {x y} (e : edge x y) : y < x := by
    obtain ⟨hx, hy, divides⟩ := e
    have oddX := Nat.odd_iff.mp ((support x hx).1.odd_of_ne_two (by have := (support x hx).2.1; omega))
    have oddY := Nat.odd_iff.mp ((support y hy).1.odd_of_ne_two (by have := (support y hy).2.1; omega))
    have le := Nat.le_of_dvd (by omega : 0 < 1+x) divides
    have ne : y ≠ x := by
      intro eq
      rw [eq] at divides
      exact (support x hx).1.not_dvd_one ((Nat.dvd_add_left (dvd_refl x)).mp divides)
    omega
  have pairwise := distinct_suppliers_disjoint S (2 ^ a * c) _ support equation
  have unique {x y z} (e : edge x z) (f : edge y z) : x = y := by
    by_contra ne
    exact Finset.disjoint_left.mp (pairwise e.1 f.1 ne)
      (Finset.mem_filter.mpr ⟨e.2.1,e.2.2⟩) (Finset.mem_filter.mpr ⟨f.2.1,f.2.2⟩)
  have hc0 : c ≠ 0 := by
    obtain ⟨t, ht⟩ := hc
    omega
  have nonMersenneTerminals := nonmersenne_terminal_bound c a _ S hc0
    (fun q hq => (hprime q hq).1) equation
  have terminalEq :
      S.filter (fun q => (∀ y, ¬ edge q y) ∧ ¬ mersenne q) =
        S.filter (fun q => (children q).card = 0 ∧ ¬ mersenne q) := by
    ext q
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hq, terminal, hNot⟩
      refine ⟨hq, Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr ?_), hNot⟩
      intro y hy
      obtain ⟨hyS, divides⟩ := Finset.mem_filter.mp hy
      exact terminal y ⟨hq,hyS,divides⟩
    · rintro ⟨hq, hzero, hNot⟩
      refine ⟨hq, fun y e => ?_, hNot⟩
      have belongs : y ∈ children q := Finset.mem_filter.mpr ⟨e.2.1,e.2.2⟩
      have positive := Finset.card_pos.mpr ⟨y,belongs⟩
      omega
  intro p hp
  let D := S.filter (fun q => q ∣ 1 + p ∧ mersenne q)
  let I := S.filter (fun q => q ∣ 1 + p ∧ ¬ mersenne q ∧ target q)
  let U := S.filter (fun q => edge p q ∧ ¬ target q)
  have directBound : D.card ≤ K := boundDirect a S ha hcard hrange hprime equation p hp
  have indirectBound : I.card ≤ L := boundIndirect a S ha hcard hrange hprime equation p hp
  have restBound : U.card ≤ cardFactors c := by
    have matching := @unmatchedChildrenLeUnmarkedTerminals S edge edgeInS unique decreases mersenne p
    dsimp only at matching
    have transferred : U.card ≤ (S.filter (fun q => (∀ y, ¬ edge q y) ∧ ¬ mersenne q)).card := by
      convert matching using 2 <;> ext r <;> simp [U, target]
    rw [terminalEq] at transferred
    exact transferred.trans nonMersenneTerminals
  have contained : children p ⊆ (D ∪ I) ∪ U := by
    intro q hq
    obtain ⟨hqS, divides⟩ := Finset.mem_filter.mp hq
    by_cases hm : mersenne q
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqS,divides,hm⟩))
    by_cases ht : target q
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqS,divides,hm,ht⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqS,⟨hp,hqS,divides⟩,ht⟩)
  have hchild := Finset.card_le_card contained
  have hsum := Finset.card_union_le D I
  have htotal := Finset.card_union_le (D ∪ I) U
  change (children p).card ≤ K + L + cardFactors c
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H2_R1_H3_R1
