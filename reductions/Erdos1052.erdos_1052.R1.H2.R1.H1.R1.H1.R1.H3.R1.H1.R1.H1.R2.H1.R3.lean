import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2

/-!
Bound the number of distinct ordinary prime divisors of each component contribution,
and bound the length of ordinary prime chains. An ordinary prime here is a prime above 3.
Every such prime of n divides the contribution of the power of 2, the power of 3,
or the successor of another ordinary prime. A width bound w and a chain length bound D
therefore give at most (3w + 1)^D ordinary primes. Subbarao and Warren's finiteness
theorem for fixed support cardinality, formalized in the first reduction, then applies.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R3

open Finset

-- Starting with the roots, one round also includes the children of the preceding round.
-- A prime missed after D rounds would begin an ascending chain of D+1 primes.
private theorem card_of_bounded_chains (S roots : Finset ℕ) (children : ℕ → Finset ℕ)
    (b w D : ℕ) (roots_in : roots ⊆ S) (roots_bound : roots.card ≤ b)
    (children_in : ∀ p ∈ S, children p ⊆ S)
    (width : ∀ p ∈ S, (children p).card ≤ w)
    (source : ∀ q ∈ S, q ∈ roots ∨ ∃ p ∈ S, q ∈ children p)
    (height : ∀ l : List ℕ, (∀ q ∈ l, q ∈ S) →
      l.IsChain (fun q p => q ∈ children p) → l.length ≤ D) :
    S.card ≤ (b + w + 1) ^ D := by
  classical
  let advance (X : Finset ℕ) := roots ∪ X.biUnion children
  let layer (k : ℕ) := advance^[k] ∅
  have next (k : ℕ) : layer (k + 1) = roots ∪ (layer k).biUnion children :=
    Function.iterate_succ_apply' advance k ∅
  have size (k : ℕ) : layer k ⊆ S ∧ (layer k).card ≤ (b + w + 1) ^ k := by
    induction k with
    | zero => simp [layer]
    | succ k ih =>
      rw [next]
      refine ⟨union_subset roots_in (biUnion_subset.mpr (fun p hp => children_in p (ih.1 hp))), ?_⟩
      have many := card_biUnion_le_card_mul (layer k) children w (fun p hp => width p (ih.1 hp))
      have pos : 0 < (b + w + 1) ^ k := by positivity
      calc
        _ ≤ roots.card + ((layer k).biUnion children).card := card_union_le ..
        _ ≤ b + (b + w + 1) ^ k * w :=
          Nat.add_le_add roots_bound (many.trans (Nat.mul_le_mul_right w ih.2))
        _ ≤ (b + w + 1) ^ k * b + (b + w + 1) ^ k * w := by
          gcongr
          simpa using Nat.mul_le_mul_right b pos
        _ ≤ (b + w + 1) ^ (k + 1) := by rw [pow_succ]; nlinarith
  have missed (k : ℕ) : ∀ q ∈ S, q ∉ layer k → ∃ tail : List ℕ,
      tail.length = k ∧ (∀ p ∈ tail, p ∈ S) ∧
      (q :: tail).IsChain (fun x y => x ∈ children y) := by
    induction k with
    | zero => exact fun q _ _ => ⟨[], rfl, by simp, .singleton q⟩
    | succ k ih =>
      intro q hq outside
      rw [next] at outside
      rcases source q hq with root | ⟨p, hp, edge⟩
      · exact (outside (mem_union_left _ root)).elim
      have prev : p ∉ layer k := fun h => outside (mem_union_right _ (mem_biUnion.mpr ⟨p, h, edge⟩))
      obtain ⟨tail, len, members, chain⟩ := ih p hp prev
      refine ⟨p :: tail, by simp [len], ?_, List.isChain_cons_cons.mpr ⟨edge, chain⟩⟩
      simpa using And.intro hp members
  have covered : S ⊆ layer D := by
    intro q hq
    by_contra outside
    obtain ⟨tail, len, members, chain⟩ := missed D q hq outside
    have bound := height (q :: tail) (by simpa using And.intro hq members) chain
    simp [len] at bound
  exact (card_le_card covered).trans (size D).2

private theorem component_source {n q : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors) : ∃ p ∈ n.primeFactors, q ∣ 1 + p ^ n.factorization p := by
  apply (Nat.prime_of_mem_primeFactors hq).prime.exists_mem_finset_dvd
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul unit]
  exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hq) 2

private theorem edge_growth {q p : ℕ} (hq : Odd q) (hp : Odd p) (dvd : q ∣ p + 1) :
    2 * q ≤ p + 1 := by
  obtain ⟨k, hk⟩ := dvd
  have nonzero : k ≠ 0 := by rintro rfl; simp at hk
  have nonunit : k ≠ 1 := by
    rintro rfl
    obtain ⟨i, hi⟩ := hq
    obtain ⟨j, hj⟩ := hp
    simp only [Nat.mul_one] at hk
    omega
  calc
    2 * q ≤ k * q := Nat.mul_le_mul_right q (by omega)
    _ = p + 1 := by rw [Nat.mul_comm, ← hk]

-- The fixed-cardinality theorem gives a uniform bound by taking the finite union
-- of its fibers and mapping that union through the 2-adic valuation.
private theorem uniform_exponent_of_bounded_support (K : ℕ) :
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≤ K →
      padicValNat 2 n ≤ A := by
  let fiber (k : ℕ) := {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card = k}
  have finite : (⋃ k ∈ range (K + 1), fiber k).Finite :=
    (range (K + 1)).finite_toSet.biUnion (fun k _ => OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k)
  obtain ⟨A, bound⟩ := (finite.image (padicValNat 2)).bddAbove
  refine ⟨A, fun n h hn => bound ⟨n, ?_, rfl⟩⟩
  exact Set.mem_iUnion₂.mpr ⟨n.primeFactors.card, mem_range.mpr (by omega), h, rfl⟩

-- Width counts distinct prime divisors above 3 in each component contribution.
def H1 : Prop :=
  ∃ w : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    5 ∣ n →
    800 < n.factorization 3 →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    ∀ p ∈ n.primeFactors, ((1 + p ^ n.factorization p).primeFactors.filter (fun q => 3 < q)).card ≤ w

-- In an ascending chain, each prime divides the successor of the next prime.
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    5 ∣ n →
    800 < n.factorization 3 →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    ∀ l : List ℕ, (∀ q ∈ l, q ∈ n.primeFactors ∧ 3 < q) →
      l.IsChain (fun q p => q ∣ p + 1 ∧ 2 * q ≤ p + 1) → l.length ≤ D

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2.H1 := by
  classical
  rintro ⟨w, width⟩ ⟨D, depth⟩
  obtain ⟨A, bound⟩ := uniform_exponent_of_bounded_support ((2 * w + w + 1) ^ D + 2)
  refine ⟨A, ?_⟩
  intro n unit repeated five exponent res3 res2
  specialize width n unit repeated five exponent res3 res2
  specialize depth n unit repeated five exponent res3 res2
  have n0 := unit.2.ne'
  let S := n.primeFactors.filter (fun q => 3 < q)
  let factors (p : ℕ) := (1 + p ^ n.factorization p).primeFactors.filter (fun q => 3 < q)
  let roots := S ∩ (factors 2 ∪ factors 3)
  let children (p : ℕ) := S.filter (fun q => q ∣ p + 1)
  have simple {p : ℕ} (hp : p ∈ S) : n.factorization p = 1 := by
    obtain ⟨member, large⟩ := mem_filter.mp hp
    have prime := Nat.prime_of_mem_primeFactors member
    have pos := prime.factorization_pos_of_dvd n0 (Nat.dvd_of_mem_primeFactors member)
    by_contra ne
    have sq := (prime.pow_dvd_iff_le_factorization n0).2 (show 2 ≤ n.factorization p by omega)
    have := (repeated p).mp ⟨prime, by omega, sq⟩
    omega
  have m2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect unit, n0⟩
  have m3 : 3 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have roots_bound : roots.card ≤ 2 * w := by
    calc
      _ ≤ (factors 2 ∪ factors 3).card := card_le_card inter_subset_right
      _ ≤ (factors 2).card + (factors 3).card := card_union_le ..
      _ ≤ 2 * w := by have := width 2 m2; have := width 3 m3; dsimp [factors]; omega
  have factor_mem {q p : ℕ} (hq : q ∈ S) (dvd : q ∣ 1 + p ^ n.factorization p) : q ∈ factors p :=
    mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1, dvd, by positivity⟩, (mem_filter.mp hq).2⟩
  have child_width (p : ℕ) (hp : p ∈ S) : (children p).card ≤ w := by
    apply le_trans (card_le_card (t := factors p) ?_) (width p (mem_filter.mp hp).1)
    intro q hq
    obtain ⟨member, dvd⟩ := mem_filter.mp hq
    apply factor_mem member
    simpa [simple hp, Nat.add_comm] using dvd
  have source (q : ℕ) (hq : q ∈ S) : q ∈ roots ∨ ∃ p ∈ S, q ∈ children p := by
    obtain ⟨p, hp, dvd⟩ := component_source unit (mem_filter.mp hq).1
    by_cases large : 3 < p
    · have ordinary : p ∈ S := mem_filter.mpr ⟨hp, large⟩
      exact Or.inr ⟨p, ordinary, mem_filter.mpr ⟨hq, by simpa [simple ordinary, Nat.add_comm] using dvd⟩⟩
    · have small := (Nat.prime_of_mem_primeFactors hp).two_le
      have cases : p = 2 ∨ p = 3 := by omega
      apply Or.inl
      refine mem_inter.mpr ⟨hq, mem_union.mpr ?_⟩
      rcases cases with rfl | rfl
      · exact Or.inl (factor_mem hq dvd)
      · exact Or.inr (factor_mem hq dvd)
  have odd_mem {p : ℕ} (hp : p ∈ S) : Odd p :=
    (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).odd_of_ne_two
      (by have := (mem_filter.mp hp).2; omega)
  have cardS := card_of_bounded_chains S roots children (2 * w) w D inter_subset_left roots_bound
    (fun _ _ => filter_subset ..) child_width source (by
      intro l members chain
      apply depth l (fun q hq => mem_filter.mp (members q hq))
      apply chain.imp_of_mem_imp
      intro q p hq hp edge
      have dvd := (mem_filter.mp edge).2
      exact ⟨dvd, edge_growth (odd_mem (members q hq)) (odd_mem (members p hp)) dvd⟩)
  apply bound n unit
  have cover : n.primeFactors ⊆ S ∪ {2, 3} := by
    intro p hp
    by_cases large : 3 < p
    · exact mem_union_left _ (mem_filter.mpr ⟨hp, large⟩)
    · have small := (Nat.prime_of_mem_primeFactors hp).two_le
      apply mem_union_right
      simp only [mem_insert, mem_singleton]
      omega
  calc
    _ ≤ (S ∪ {2, 3}).card := card_le_card cover
    _ ≤ S.card + ({2, 3} : Finset ℕ).card := card_union_le ..
    _ ≤ (2 * w + w + 1) ^ D + 2 := by simpa using Nat.add_le_add_right cardS 2

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R3
