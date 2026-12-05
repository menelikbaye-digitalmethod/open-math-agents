import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H1_R2

/-!
Branches with a small child are charged to their unique suppliers.
Every remaining branch lies below a divisor of the binary seed, so a bound
on the occupied seed roots and a bound within each root suffice.
-/

namespace OMA.Erdos1052BinaryAncestry

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1 (feeding_cover)

/-- Follow upward shift edges to a maximal reachable prime. Above the fixed core
sum this prime must be fed by `2^a + 1`. -/
theorem reaches_power_two_root {a c p : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hp : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2 ^ a * c)
    (hbal : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
      (∏ q ∈ S, (1 + q)) = (2 * (2 ^ a * c)) * (∏ q ∈ S, q))
    (hpS : p ∈ S) (hLarge : (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) < p) :
    ∃ r ∈ S, p ≤ r ∧ r ∣ 2 ^ a + 1 ∧
      Relation.ReflTransGen (fun x y : ℕ => x ∈ S ∧ y ∈ S ∧ x < y ∧ x ∣ 1 + y) p r := by
  classical
  let R (x y : ℕ) : Prop := x ∈ S ∧ y ∈ S ∧ x < y ∧ x ∣ 1 + y
  let A := S.filter (fun q => Relation.ReflTransGen R p q)
  have hpA : p ∈ A := Finset.mem_filter.mpr ⟨hpS, .refl⟩
  let r := A.max' ⟨p, hpA⟩
  have hrA : r ∈ A := A.max'_mem ⟨p, hpA⟩
  obtain ⟨hrS, hPath⟩ := Finset.mem_filter.mp hrA
  have hpr : p ≤ r := A.le_max' p hpA
  rcases Finset.mem_union.mp (feeding_cover ha hc hp hbal hrS) with hFeed | hShift
  · rcases Finset.mem_union.mp hFeed with hSeed | hCore
    · exact ⟨r, hrS, hpr, (Finset.mem_filter.mp hSeed).2, hPath⟩
    · have hCorePos : 0 < ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) :=
        Finset.prod_pos fun q _ => by omega
      have hrle := Nat.le_of_dvd hCorePos (Finset.mem_filter.mp hCore).2
      exact (not_lt_of_ge hrle (hLarge.trans_le hpr)).elim
  · obtain ⟨q, hq, hrd⟩ := Finset.mem_biUnion.mp hShift
    have hqS := (Finset.mem_filter.mp hq).1
    have hrdvd := (Finset.mem_filter.mp hrd).2
    have hne2 (z : ℕ) (hz : z ∈ S) : z ≠ 2 := fun he =>
      (hp z hz).2 (he ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c)
    have ht : 2 ∣ 1 + q := (odd_one.add_odd ((hp q hqS).1.odd_of_ne_two (hne2 q hqS))).two_dvd
    have hcop : Nat.Coprime 2 r :=
      (Nat.coprime_primes Nat.prime_two (hp r hrS).1).mpr (hne2 r hrS).symm
    have hsize : 2 * r ≤ 1 + q :=
      Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd ht hrdvd)
    have hrq : r < q := by have := (hp r hrS).1.two_le; omega
    have hqA : q ∈ A := Finset.mem_filter.mpr ⟨hqS, hPath.tail ⟨hrS, hqS, hrq, hrdvd⟩⟩
    exact (not_lt_of_ge (A.le_max' q hqA) hrq).elim

end OMA.Erdos1052BinaryAncestry

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H1_R2_H2_R1

open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1 (unique_shift_parent)

open scoped Classical

/-- Uniformly bound the number of seed roots that support a large binary branch. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ R : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let C := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
      let branches (t : ℕ) := S.filter (fun p => p % 3 = 1 ∧ (∃ q ∈ S, p ∣ 1 + q) ∧
        (∃ r ∈ S, ∃ r' ∈ S, 7 ≤ r ∧ r < r' ∧ C < r ∧ ordCompl[2] (1 + p) = r * r') ∧
        Relation.ReflTransGen (fun x y : ℕ => x ∈ S ∧ y ∈ S ∧ x < y ∧ x ∣ 1 + y) p t)
      let occupied := S.filter (fun t => t ∣ 2 ^ a + 1 ∧ (branches t).Nonempty)
      5 ≤ a → 4 ≤ S.card → S ⊆ Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      occupied.card ≤ R

/-- Uniformly bound the large binary branches below a single occupied seed root. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let C := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
      let branches (t : ℕ) := S.filter (fun p => p % 3 = 1 ∧ (∃ q ∈ S, p ∣ 1 + q) ∧
        (∃ r ∈ S, ∃ r' ∈ S, 7 ≤ r ∧ r < r' ∧ C < r ∧ ordCompl[2] (1 + p) = r * r') ∧
        Relation.ReflTransGen (fun x y : ℕ => x ∈ S ∧ y ∈ S ∧ x < y ∧ x ∣ 1 + y) p t)
      let occupied := S.filter (fun t => t ∣ 2 ^ a + 1 ∧ (branches t).Nonempty)
      5 ≤ a → 4 ≤ S.card → S ⊆ Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ t ∈ occupied, (branches t).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H1_R2.H2 := by
  intro hRoots hPerRoot c hc hPowerful
  obtain ⟨R, boundRoots⟩ := hRoots c hc hPowerful
  obtain ⟨B, boundBranch⟩ := hPerRoot c hc hPowerful
  let C := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  refine ⟨C + 1 + R * B, ?_⟩
  intro a S b u ha hSCard hRange hp balance
  classical
  let branches (t : ℕ) := S.filter (fun p => p % 3 = 1 ∧ (∃ q ∈ S, p ∣ 1 + q) ∧
    (∃ r ∈ S, ∃ r' ∈ S, 7 ≤ r ∧ r < r' ∧ C < r ∧ ordCompl[2] (1 + p) = r * r') ∧
    Relation.ReflTransGen (fun x y : ℕ => x ∈ S ∧ y ∈ S ∧ x < y ∧ x ∣ 1 + y) p t)
  let occupied := S.filter (fun t => t ∣ 2 ^ a + 1 ∧ (branches t).Nonempty)
  let smallChildren := S.filter (fun r => r ≤ C)
  let smallSuppliers := smallChildren.biUnion (fun r => S.filter (fun p => r ∣ 1 + p))
  let rootedBranches := (occupied).biUnion (branches)
  have hChildrenCard : smallChildren.card ≤ C + 1 := by
    have hSubset : smallChildren ⊆ range (C + 1) := by
      intro r hr
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hr).2)
    simpa only [card_range] using card_le_card hSubset
  have hSmallCard : smallSuppliers.card ≤ C + 1 := by
    have hEach : ∀ r ∈ smallChildren, (S.filter (fun p => r ∣ 1 + p)).card ≤ 1 := by
      intro r hr
      refine card_le_one.mpr ?_
      intro p hp' q hq'
      obtain ⟨hpS, hpd⟩ := mem_filter.mp hp'
      obtain ⟨hqS, hqd⟩ := mem_filter.mp hq'
      exact unique_shift_parent (by omega) hc hp balance (mem_filter.mp hr).1 hpS hqS hpd hqd
    calc
      smallSuppliers.card ≤ ∑ r ∈ smallChildren, (S.filter (fun p => r ∣ 1 + p)).card := card_biUnion_le
      _ ≤ ∑ _r ∈ smallChildren, (1 : ℕ) := sum_le_sum hEach
      _ ≤ C + 1 := by simpa using hChildrenCard
  have hRootedCard : rootedBranches.card ≤ R * B := calc
    rootedBranches.card ≤ ∑ t ∈ occupied, (branches t).card := card_biUnion_le
    _ ≤ ∑ _t ∈ occupied, B := sum_le_sum (boundBranch a S ha hSCard hRange hp balance)
    _ = (occupied).card * B := by simp
    _ ≤ R * B := Nat.mul_le_mul_right B (boundRoots a S ha hSCard hRange hp balance)
  have hCover : (S.filter (fun p => p % 3 = 1 ∧ (∃ q ∈ S, p ∣ 1 + q) ∧
      ∃ r ∈ S, ∃ r' ∈ S, 7 ≤ r ∧ r < r' ∧ ordCompl[2] (1 + p) = r * r')) ⊆
        smallSuppliers ∪ rootedBranches := by
    intro p hpFilter
    obtain ⟨hpS, hp3, hInternal, r, hrS, r', hr'S, hr7, hrr', hOddPart⟩ := mem_filter.mp hpFilter
    by_cases hrSmall : r ≤ C
    · have hrDvd : r ∣ 1 + p :=
        (hOddPart ▸ dvd_mul_right r r').trans (Nat.ordCompl_dvd (1 + p) 2)
      exact mem_union_left _ (mem_biUnion.mpr ⟨r, mem_filter.mpr ⟨hrS, hrSmall⟩,
        mem_filter.mpr ⟨hpS, hrDvd⟩⟩)
    · have hrLarge := Nat.lt_of_not_ge hrSmall
      have hProdLe : ordCompl[2] (1 + p) ≤ 1 + p := Nat.div_le_self _ _
      rw [hOddPart] at hProdLe
      have hTwice : 2 * r ≤ r * r' := by
        simpa only [Nat.mul_comm 2 r] using Nat.mul_le_mul_left r (by omega : 2 ≤ r')
      have hLarge : C < p := by omega
      obtain ⟨t, htS, _, htSeed, hPath⟩ :=
        OMA.Erdos1052BinaryAncestry.reaches_power_two_root (by omega) hc hp balance hpS hLarge
      have hpBranch : p ∈ branches t := by
        unfold branches
        refine mem_filter.mpr ⟨hpS, hp3, hInternal, ?_, hPath⟩
        exact ⟨r, hrS, r', hr'S, hr7, hrr', hrLarge, hOddPart⟩
      have htRoot : t ∈ occupied := by
        unfold occupied
        exact mem_filter.mpr ⟨htS, htSeed, ⟨p, hpBranch⟩⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨t, htRoot, hpBranch⟩)
  exact (card_le_card hCover).trans ((card_union_le _ _).trans (Nat.add_le_add hSmallCard hRootedCard))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H1_R2_H2_R1
