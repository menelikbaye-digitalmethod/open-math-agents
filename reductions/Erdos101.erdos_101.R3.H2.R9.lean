import OMAReductions.R_Erdos101_erdos_101_R3
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-!
# Stability at the critical anchor budget in Erdős problem 101

In step R3.H2, every nonanchor lies on two distinct lines through anchor pairs,
and no five points are collinear. We count the slack in the number of distinct
secants and in the incidence bounds on both sides. At the budget `|B|² ≤ 2|T|`,
the combined number of exceptional points and secants is at most `|B|`.
For arbitrary anchor budgets, we prune the nonanchors of high secant degree while retaining
at least half the points and five sixths of the original four-point lines.
The remaining step asks for sparsity at bounded degree.
The two-nonanchor capacity also appears in the grid reduction (upstream PR #41081).
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R9

open EuclideanGeometry
open scoped Classical

private lemma secant_mem {B : Finset ℝ²} {a b : ℝ²} (ha : a ∈ B) (hb : b ∈ B)
    (hab : a ≠ b) : line[ℝ,a,b] ∈ ((B.powersetCard 2).image (fun A : Finset ℝ² => affineSpan ℝ (A : Set ℝ²))) := by
  apply Finset.mem_image.mpr
  refine ⟨{a,b}, Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hab⟩, ?_⟩
  · exact Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
  · rw [Finset.coe_insert, Finset.coe_singleton]

private lemma degree_ge_two {T B : Finset ℝ²} (gen : ∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
    a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
    p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) {p : ℝ²}
    (hp : p ∈ T \ B) :
    2 ≤ (((B.powersetCard 2).image (fun A : Finset ℝ² => affineSpan ℝ (A : Set ℝ²))).filter (fun L => p ∈ L)).card := by
  obtain ⟨ht, hb⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨a, ha, b, hb', c, hc, d, hd, hab, hcd, hne, h₁, h₂⟩ :=
    (gen p ht).resolve_left hb
  conv_lhs => rw [← Finset.card_pair hne]
  apply Finset.card_le_card
  exact Finset.insert_subset_iff.mpr
    ⟨Finset.mem_filter.mpr ⟨secant_mem ha hb' hab, h₁⟩,
      Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨secant_mem hc hd hcd, h₂⟩)⟩

private lemma load_le_two {T B : Finset ℝ²} (sub : B ⊆ T)
    (cap : NonCollinearFor 5 (T : Set ℝ²)) {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ ((B.powersetCard 2).image (fun A : Finset ℝ² => affineSpan ℝ (A : Set ℝ²)))) :
    ((T \ B).filter (fun p => p ∈ L)).card ≤ 2 := by
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hL
  obtain ⟨hAB, htwo⟩ := Finset.mem_powersetCard.mp hA
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp htwo
  simp only [Finset.coe_insert, Finset.coe_singleton]
  let X := (T \ B).filter (fun p => p ∈ line[ℝ,a,b])
  change X.card ≤ 2
  have sep : Disjoint ({a,b} : Finset ℝ²) X := Finset.disjoint_left.mpr fun p hp hx =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2 (hAB hp)
  by_contra! large
  have five : 5 ≤ (({a,b} : Finset ℝ²) ∪ X).card := by
    rw [Finset.card_union_of_disjoint sep, Finset.card_pair hab]
    omega
  obtain ⟨W, hW, size⟩ := Finset.exists_subset_card_eq five
  apply cap (W : Set ℝ²) _ W.finite_toSet (by simpa using size)
  · have col : Collinear ℝ (line[ℝ,a,b] : Set ℝ²) := by
      rw [collinear_iff_of_mem (left_mem_affineSpan_pair ℝ a b)]
      refine ⟨b -ᵥ a, fun x hx => ?_⟩
      obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
      exact ⟨r, by rw [← hr, AffineMap.lineMap_apply]⟩
    apply col.subset
    intro p hp
    rcases Finset.mem_union.mp (hW hp) with hp | hp
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact left_mem_affineSpan_pair ..
      · exact right_mem_affineSpan_pair ..
    · exact (Finset.mem_filter.mp hp).2
  · intro p hp
    rcases Finset.mem_union.mp (hW hp) with hp | hp
    · exact sub (hAB hp)
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1

private lemma secant_count (B : Finset ℝ²) :
    ((B.powersetCard 2).image (fun A : Finset ℝ² => affineSpan ℝ (A : Set ℝ²))).card ≤ B.card.choose 2 := by
  simpa only [Finset.card_powersetCard] using
    (Finset.card_image_le (s := B.powersetCard 2) (f := fun A : Finset ℝ² => affineSpan ℝ (A : Set ℝ²)))

private lemma twice_choose_two (b : ℕ) : 2 * b.choose 2 + b = b ^ 2 := by
  induction b with
  | zero => decide
  | succ b ih => rw [Nat.choose_succ_succ, Nat.choose_one_right]; nlinarith

/-- The excess pair multiplicity, empty nonanchor slots and excess point degrees
account for the entire difference between the pair bound and the number of nonanchors. -/
theorem defect_identity {T B : Finset ℝ²} (sub : B ⊆ T) (cap : NonCollinearFor 5 (T : Set ℝ²))
    (gen : ∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
    a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
    p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) :
    let K := (B.powersetCard 2).image (fun A : Finset ℝ² => affineSpan ℝ (A : Set ℝ²))
    let U := T \ B
    2 * (B.card.choose 2 - K.card) + (∑ L ∈ K, (2 - (U.filter (fun p => p ∈ L)).card)) +
      (∑ p ∈ U, ((K.filter (fun L => p ∈ L)).card - 2)) + 2 * U.card = 2 * B.card.choose 2 := by
  dsimp only
  let K := (B.powersetCard 2).image (fun A : Finset ℝ² => affineSpan ℝ (A : Set ℝ²))
  let U := T \ B
  have pairBound : K.card ≤ B.card.choose 2 := secant_count B
  have lineSum : (∑ L ∈ K, (2 - (U.filter (fun p => p ∈ L)).card)) + (∑ L ∈ K, (U.filter (fun p => p ∈ L)).card) = 2 * K.card := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _L ∈ K, 2 := Finset.sum_congr rfl fun L hL =>
        Nat.sub_add_cancel (load_le_two sub cap hL)
      _ = _ := by simp [mul_comm]
  have pointSum : (∑ p ∈ U, ((K.filter (fun L => p ∈ L)).card - 2)) + 2 * U.card = ∑ p ∈ U, (K.filter (fun L => p ∈ L)).card := by
    rw [show 2 * U.card = ∑ _p ∈ U, 2 by simp [mul_comm], ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p hp => Nat.sub_add_cancel (degree_ge_two gen hp)
  have doubleCount : (∑ p ∈ U, (K.filter (fun L => p ∈ L)).card) = ∑ L ∈ K, (U.filter (fun p => p ∈ L)).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun (p : ℝ²) (L : AffineSubspace ℝ ℝ²) => p ∈ L)
  change 2 * (B.card.choose 2 - K.card) + (∑ L ∈ K, (2 - (U.filter (fun p => p ∈ L)).card)) +
    (∑ p ∈ U, ((K.filter (fun L => p ∈ L)).card - 2)) + 2 * U.card = _
  omega

private lemma count_positive {α : Type*} (s : Finset α) (f : α → ℕ) :
    (s.filter (fun x => 0 < f x)).card ≤ ∑ x ∈ s, f x := by
  classical
  calc
    _ = ∑ _x ∈ s.filter (fun x => 0 < f x), 1 := by simp
    _ ≤ ∑ x ∈ s.filter (fun x => 0 < f x), f x :=
      Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset ..)

/-- At budget two, each exceptional point or secant costs one and each excess
anchor pair spanning an already counted line costs two. The total is at most |B|. -/
theorem critical_stability {T B : Finset ℝ²} (sub : B ⊆ T) (cap : NonCollinearFor 5 (T : Set ℝ²))
    (gen : ∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
    a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
    p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) (budget : B.card ^ 2 ≤ 2 * T.card) :
    let K := (B.powersetCard 2).image (fun A : Finset ℝ² => affineSpan ℝ (A : Set ℝ²))
    let U := T \ B
    2 * (B.card.choose 2 - K.card) + (K.filter (fun L => (U.filter (fun p => p ∈ L)).card < 2)).card +
      (U.filter (fun p => 2 < (K.filter (fun L => p ∈ L)).card)).card ≤ B.card := by
  dsimp only
  let K := (B.powersetCard 2).image (fun A : Finset ℝ² => affineSpan ℝ (A : Set ℝ²))
  have lines := count_positive K (fun L => 2 - ((T \ B).filter (fun p => p ∈ L)).card)
  have points := count_positive (T \ B) (fun p => (K.filter (fun L => p ∈ L)).card - 2)
  simp only [Nat.sub_pos_iff_lt] at lines points
  have identity := defect_identity sub cap gen
  dsimp only at identity
  dsimp only [K] at lines points
  have hU := Finset.card_sdiff_add_card_eq_card sub
  have pairs := twice_choose_two B.card
  omega

/-- For a fixed margin below the critical budget, even the size of the configuration
is bounded. For example, budget one permits at most one point. -/
theorem subcritical_size {T B : Finset ℝ²} (sub : B ⊆ T) (cap : NonCollinearFor 5 (T : Set ℝ²))
    (gen : ∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
    a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
    p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) {k : ℕ} (hk : 0 < k)
    (budget : k * B.card ^ 2 ≤ (2 * k - 1) * T.card) : T.card ≤ k * (2 * k - 1) := by
  have identity := defect_identity sub cap gen
  dsimp only at identity
  have partition := Finset.card_sdiff_add_card_eq_card sub
  have pairs := twice_choose_two B.card
  have capacity : 2 * T.card ≤ B.card ^ 2 + B.card := by omega
  have scale : (2 * k - 1 + 1) * T.card = (2 * k) * T.card :=
    congrArg (fun j : ℕ => j * T.card) (by omega)
  have linear : T.card ≤ k * B.card := by
    nlinarith only [Nat.mul_le_mul_left k capacity, budget, scale]
  have square : B.card ^ 2 ≤ (2 * k - 1) * B.card := by
    apply Nat.le_of_mul_le_mul_left _ hk
    calc
      k * B.card ^ 2 ≤ (2 * k - 1) * T.card := budget
      _ ≤ (2 * k - 1) * (k * B.card) := Nat.mul_le_mul_left _ linear
      _ = _ := by ring
  by_cases empty : B.card = 0
  · rw [empty, Nat.mul_zero] at linear
    exact linear.trans (Nat.zero_le _)
  · rw [sq] at square
    exact linear.trans (Nat.mul_le_mul_left k (Nat.le_of_mul_le_mul_right square (Nat.pos_of_ne_zero empty)))

-- The deletion estimate and its supporting lemmas below are due to @ubuwaits
-- in reductions/Erdos101.erdos_101.R1.lean.
private lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

private lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

private lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

/-- Distinct lines through p use disjoint triples among the other points. -/
private lemma pencil_bound {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {p : ℝ²} (hp : p ∈ S) :
    3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1 := by
  let pencil := A.filter (fun L => p ∈ L)
  let others := fun L : AffineSubspace ℝ ℝ² => (S.filter (fun q => q ∈ L)).erase p
  have hdisj : (pencil : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint others := by
    intro L hL M hM hne
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    obtain ⟨hMA, hpM⟩ := Finset.mem_filter.mp hM
    apply Finset.disjoint_left.mpr
    intro q hqL hqM
    obtain ⟨hqp, hqL'⟩ := Finset.mem_erase.mp hqL
    have hqM' := (Finset.mem_erase.mp hqM).2
    exact hne ((line_through (hA L hLA) hpL (Finset.mem_filter.mp hqL').2 hqp.symm).symm.trans
      (line_through (hA M hMA) hpM (Finset.mem_filter.mp hqM').2 hqp.symm))
  have hcard (L) (hL : L ∈ pencil) : (others L).card = 3 := by
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hpL⟩), four_points (hA L hLA)]
  have hsub : pencil.biUnion others ⊆ S.erase p := by
    intro q hq
    obtain ⟨L, _, hq⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
    exact Finset.mem_erase.mpr ⟨hne, (Finset.mem_filter.mp hmem).1⟩
  calc
    3 * pencil.card = ∑ L ∈ pencil, (others L).card := by
      simp [Finset.sum_congr rfl hcard, mul_comm]
    _ = (pencil.biUnion others).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (S.erase p).card := Finset.card_le_card hsub
    _ = S.card - 1 := Finset.card_erase_of_mem hp

/-- Retaining every point of a four-point line keeps that line in the count. -/
private lemma mem_after_restriction {S T : Finset ℝ²} (hTS : T ⊆ S) {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) (hkeep : ∀ p ∈ S, p ∈ L → p ∈ T) :
    L ∈ linesWithPointsFor 4 (T : Set ℝ²) := by
  obtain ⟨⟨a, ha, b, hb, hab, he⟩, hcard⟩ := hL
  have haL : a ∈ L := he ▸ left_mem_affineSpan_pair ℝ a b
  have hbL : b ∈ L := he ▸ right_mem_affineSpan_pair ℝ a b
  refine ⟨⟨a, hkeep a ha haL, b, hkeep b hb hbL, hab, he⟩, ?_⟩
  have hinter : (L : Set ℝ²) ∩ T = (L : Set ℝ²) ∩ S :=
    Set.ext fun p => ⟨fun h => ⟨h.1, hTS h.2⟩, fun h => ⟨h.1, hkeep p h.2 h.1⟩⟩
  rw [hinter]
  exact hcard

/-- Removing k points destroys at most k times (n−1)/3 four-point lines.
This also controls configurations with a small exceptional set off a curve. -/
private lemma delete_points_bound {S T : Finset ℝ²} (hTS : T ⊆ S) :
    3 * (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
      3 * (linesWithPointsFor 4 (T : Set ℝ²)).ncard + (S \ T).card * (S.card - 1) := by
  let A := (four_lines_finite S).toFinset
  let B := (four_lines_finite T).toFinset
  let through := fun p : ℝ² => A.filter (fun L => p ∈ L)
  have hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
    fun _ hL => (four_lines_finite S).mem_toFinset.mp hL
  have cover : A ⊆ B ∪ (S \ T).biUnion through := by
    intro L hL
    by_cases hkeep : ∀ p ∈ S, p ∈ L → p ∈ T
    · exact Finset.mem_union_left _ ((four_lines_finite T).mem_toFinset.mpr
        (mem_after_restriction hTS (hA L hL) hkeep))
    · push Not at hkeep
      obtain ⟨p, hp, hpL, hdel⟩ := hkeep
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨p, Finset.mem_sdiff.mpr ⟨hp, hdel⟩, Finset.mem_filter.mpr ⟨hL, hpL⟩⟩)
  have hsum : 3 * (∑ p ∈ S \ T, (through p).card) ≤ (S \ T).card * (S.card - 1) := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _p ∈ S \ T, (S.card - 1) :=
        Finset.sum_le_sum fun p hp => pencil_bound hA (Finset.mem_sdiff.mp hp).1
      _ = _ := by simp
  have hcount := (Finset.card_le_card cover).trans
    ((Finset.card_union_le ..).trans (Nat.add_le_add_left (Finset.card_biUnion_le ..) B.card))
  rw [Set.ncard_eq_toFinset_card _ (four_lines_finite S),
    Set.ncard_eq_toFinset_card _ (four_lines_finite T)]
  change 3 * A.card ≤ 3 * B.card + (S \ T).card * (S.card - 1)
  omega


/-- Dense sets admit a large subset with the same anchors and bounded point degrees
in the family of all anchor secants. -/
def H1 : Prop :=
  ∀ (s C : ℕ) (T B : Finset ℝ²),
    let K := (B.powersetCard 2).image (fun A : Finset ℝ² => affineSpan ℝ (A : Set ℝ²))
    0 < s → B ⊆ T → NonCollinearFor 5 (T : Set ℝ²) →
    B.card ^ 2 ≤ C * T.card → T.card ^ 2 ≤ s * (linesWithPointsFor 4 (T : Set ℝ²)).ncard →
    ∃ V : Finset ℝ², B ⊆ V ∧ V ⊆ T ∧ T.card ≤ 2 * V.card ∧
      5 * (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤ 6 * (linesWithPointsFor 4 (V : Set ℝ²)).ncard ∧
      ∀ p ∈ V \ B, (K.filter (fun L => p ∈ L)).card ≤ (C + 1) * (2 * s)

/-- Sparsity restricted to configurations with a fixed upper bound D on the number
of distinct anchor secants through each nonanchor. -/
def H2 : Prop :=
  ∀ s C D : ℕ, 0 < s → ∃ N : ℕ, ∀ T B : Finset ℝ²,
    let K := (B.powersetCard 2).image (fun A : Finset ℝ² => affineSpan ℝ (A : Set ℝ²))
    N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
    a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
    p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) →
    (∀ p ∈ T \ B, (K.filter (fun L => p ∈ L)).card ≤ D) →
    s * (linesWithPointsFor 4 (T : Set ℝ²)).ncard < T.card ^ 2

/-- Deleting only nonanchors of large degree proves the first step without assuming
that the set is anchor-generated. The degree threshold is independent of |T|. -/
theorem bounded_degree_extraction : H1 := by
  intro s C T B
  dsimp only
  intro hs sub cap budget dense
  let U := T \ B
  let K := (B.powersetCard 2).image (fun A : Finset ℝ² => affineSpan ℝ (A : Set ℝ²))
  let D := (C + 1) * (2 * s)
  let X := U.filter (fun p => D < (K.filter (fun L => p ∈ L)).card)
  let V := T \ X
  have inc : (∑ p ∈ U, (K.filter (fun L => p ∈ L)).card) ≤ C * T.card := calc
    _ = ∑ L ∈ K, (U.filter (fun p => p ∈ L)).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun (p : ℝ²) (L : AffineSubspace ℝ ℝ²) => p ∈ L)
    _ ≤ ∑ _L ∈ K, 2 := Finset.sum_le_sum fun L hL => load_le_two sub cap hL
    _ = 2 * K.card := by simp [mul_comm]
    _ ≤ 2 * B.card.choose 2 := Nat.mul_le_mul_left _ (secant_count B)
    _ ≤ B.card ^ 2 := by have := twice_choose_two B.card; omega
    _ ≤ _ := budget
  have few : 2 * s * X.card ≤ T.card := by
    have scaled : (C + 1) * (2 * s * X.card) ≤ (C + 1) * T.card := calc
      _ = ∑ _p ∈ X, D := by simp [D, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ ∑ p ∈ X, (K.filter (fun L => p ∈ L)).card := Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp hp).2.le
      _ ≤ ∑ p ∈ U, (K.filter (fun L => p ∈ L)).card := Finset.sum_le_sum_of_subset (Finset.filter_subset ..)
      _ ≤ _ := inc.trans (Nat.mul_le_mul_right _ (by omega))
    exact Nat.le_of_mul_le_mul_left scaled (by omega)
  have xs : X ⊆ T := (Finset.filter_subset ..).trans Finset.sdiff_subset
  have vs : V ⊆ T := Finset.sdiff_subset
  have part : V.card + X.card = T.card := Finset.card_sdiff_add_card_eq_card xs
  have small : 2 * X.card ≤ T.card :=
    le_trans (by nlinarith [Nat.mul_le_mul_right X.card hs]) few
  have complement : T \ V = X := by
    ext p
    simp only [V, Finset.mem_sdiff]
    constructor
    · rintro ⟨hp, h⟩
      by_contra hn
      exact h ⟨hp, hn⟩
    · intro hp
      exact ⟨xs hp, fun h => h.2 hp⟩
  have loss := delete_points_bound vs
  rw [complement] at loss
  change 3 * (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤ 3 * (linesWithPointsFor 4 (V : Set ℝ²)).ncard + X.card * (T.card - 1) at loss
  refine ⟨V, ?_, vs, by omega, ?_, ?_⟩
  · intro p hp
    exact Finset.mem_sdiff.mpr ⟨sub hp, fun hx =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2 hp⟩
  · have hmul := Nat.mul_le_mul_right T.card few
    have hdrop := Nat.mul_le_mul_left (2 * s) loss
    have hsub := Nat.mul_le_mul_left (2 * s * X.card) (Nat.sub_le T.card 1)
    have retained : s * (5 * (linesWithPointsFor 4 (T : Set ℝ²)).ncard) ≤
        s * (6 * (linesWithPointsFor 4 (V : Set ℝ²)).ncard) := by
      nlinarith only [hmul, hdrop, dense, hsub]
    exact Nat.le_of_mul_le_mul_left retained hs
  · intro p hp
    obtain ⟨hv,hb⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨ht,hx⟩ := Finset.mem_sdiff.mp hv
    exact le_of_not_gt fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ht,hb⟩,h⟩)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3.H2 := by
  intro extract sparse s C hs
  obtain ⟨N, bound⟩ := sparse (2 * s) (2 * C) ((C + 1) * (2 * s)) (by omega)
  refine ⟨2 * N, ?_⟩
  intro T B hN cap sub budget gen
  by_contra! dense
  obtain ⟨V, bv, vt, size, mass, degreeBound⟩ := extract s C T B hs sub cap budget dense
  have nv : N ≤ V.card := by omega
  have cheap : B.card ^ 2 ≤ (2 * C) * V.card := by
    nlinarith only [budget, Nat.mul_le_mul_left C size]
  have low := bound V B nv (NonCollinearFor.subset (Finset.coe_subset.mpr vt) cap)
    bv cheap (fun p hp => gen p (vt hp)) degreeBound
  have vsmall : V.card ^ 2 ≤ T.card ^ 2 := Nat.pow_le_pow_left (Finset.card_le_card vt) 2
  nlinarith only [Nat.mul_le_mul_left s mass, Nat.mul_le_mul_left 5 dense, low, vsmall]

end OMA.R_Erdos101_erdos_101_R3_H2_R9
