import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H2.R1.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H2.R1.H2.R1.H2
-- Credit: @0xQueenQ

/-!
# Bounding repeated branching through terminal vertices

The product identity makes the sets of simple child primes pairwise disjoint.
Counting edges then shows that every vertex with at least three children costs
at least two terminal vertices. Split the terminals by whether their successors
are powers of two. The odd core pays for the other terminals. It is enough to
bound the excess of Mersenne terminals over the branching vertices, rather than
the full number of Mersenne terminals.

The valuation interpretation and the terminal charging argument were discussed
in team note #247033 by @thematthewdunlop-cpu.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H2_R1_H2_R1

open ArithmeticFunction
open Finset
open scoped BigOperators Classical

/-- The odd core pays for all terminal vertices whose successor is not a power of two. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let d := fun p : ℕ => (S.filter (fun r => r ∣ 1 + p)).card
      (S.filter (fun p => d p = 0 ∧ ordCompl[2] (1 + p) ≠ 1)).card ≤ cardFactors c

/-- Bound the excess of Mersenne terminal vertices over vertices with at least three children. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let d := fun p : ℕ => (S.filter (fun r => r ∣ 1 + p)).card
      (S.filter (fun p => d p = 0 ∧ ordCompl[2] (1 + p) = 1)).card ≤
        K + (S.filter (fun p => 3 ≤ d p)).card

/-- When no child has two parents, every vertex of degree at least three consumes two leaves. -/
theorem twice_branching_le_terminal {α : Type} [DecidableEq α]
    (S : Finset α) (children : α → Finset α)
    (contained : ∀ p ∈ S, children p ⊆ S)
    (unique : (S : Set α).PairwiseDisjoint children) :
    2 * (S.filter (fun p => 3 ≤ (children p).card)).card ≤
      (S.filter (fun p => (children p).card = 0)).card := by
  classical
  let live := S.filter (fun p => (children p).card ≠ 0)
  let branch := S.filter (fun p => 3 ≤ (children p).card)
  let terminal := S.filter (fun p => (children p).card = 0)
  have partition : live.card + terminal.card = S.card := by
    simpa [live, terminal] using Finset.card_filter_add_card_filter_not
      (s := S) (p := fun p => (children p).card ≠ 0)
  have count : ∑ p ∈ S, (children p).card ≤ S.card := by
    rw [← Finset.card_biUnion unique]
    apply Finset.card_le_card
    exact Finset.biUnion_subset.mpr contained
  have lower :
      live.card + 2 * branch.card ≤ ∑ p ∈ S, (children p).card := by
    calc
      _ = ∑ p ∈ S, ((if (children p).card ≠ 0 then 1 else 0) +
          (if 3 ≤ (children p).card then 2 else 0)) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
        simp [live, branch, Nat.mul_comm]
      _ ≤ _ := by
        refine Finset.sum_le_sum fun p _ => ?_
        by_cases hz : (children p).card = 0
        · simp [hz]
        · by_cases hp : 3 ≤ (children p).card
          · simpa [hz, hp] using hp
          · have hpos : 1 ≤ (children p).card := Nat.pos_of_ne_zero hz
            simpa [hz, hp] using hpos
  change 2 * branch.card ≤ terminal.card
  omega



theorem distinct_suppliers_disjoint (S : Finset ℕ) (b u : ℕ)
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


theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H2_R1.H2 := by
  classical
  intro boundCore boundMersenne c hc hsquare
  obtain ⟨K, bound⟩ := boundMersenne c hc hsquare
  refine ⟨cardFactors c + K, ?_⟩
  intro a S
  dsimp only
  intro ha hn hRange hPrime eqn
  let children (p : ℕ) := S.filter (fun r => r ∣ 1 + p)
  let terminal := S.filter (fun p => (children p).card = 0)
  let branch := S.filter (fun p => 3 ≤ (children p).card)
  have oddPrimes p (hp : p ∈ S) :
      p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ 2 ^ a * c :=
    ⟨(hPrime p hp).1, (Finset.mem_Icc.mp (hRange hp)).1, (hPrime p hp).2⟩
  have unique := distinct_suppliers_disjoint S _ _ oddPrimes eqn
  have treeCount : 2 * branch.card ≤ terminal.card :=
    twice_branching_le_terminal S children (fun _ _ => Finset.filter_subset _ _) unique
  have countCore :
      (terminal.filter (fun p => ordCompl[2] (1 + p) ≠ 1)).card ≤ cardFactors c := by
    simpa only [terminal, children, Finset.filter_filter, and_comm] using
      boundCore c hc hsquare a S ha hn hRange hPrime eqn
  have countMersenne :
      (terminal.filter (fun p => ordCompl[2] (1 + p) = 1)).card ≤ K + branch.card := by
    simpa only [terminal, branch, children, Finset.filter_filter, and_comm] using
      bound a S ha hn hRange hPrime eqn
  have partition :
      (terminal.filter (fun p => ordCompl[2] (1 + p) = 1)).card +
        (terminal.filter (fun p => ordCompl[2] (1 + p) ≠ 1)).card = terminal.card :=
    Finset.card_filter_add_card_filter_not (s := terminal) (p := fun p => ordCompl[2] (1 + p) = 1)
  change branch.card ≤ cardFactors c + K
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H2_R1_H2_R1
