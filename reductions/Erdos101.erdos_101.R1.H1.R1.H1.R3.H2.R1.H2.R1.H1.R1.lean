import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R1_H2_R1
import Mathlib

/-!
Each marked point has two designated anchor secants. Each of these can
contain at most one other off-anchor mark. Randomly keep candidate marks,
then discard candidates whose secants contain another candidate. This
preserves at least one out of 512 triples; each surviving designated
secant contains only its own mark in the selected set. Distinguish ordinary
anchor secants from three-anchor lines with distinct external marks.
-/
-- Credit: @romius
namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R1_H2_R1_H1_R1
open Finset EuclideanGeometry MvPolynomial
open scoped Classical

/-- Choose bits so that at least a 2^(-m) fraction of finite partial
assignments, each specifying at most m bits, hold simultaneously. -/
theorem choose_bits {ι α : Type*} (A : Finset ι) (K : Finset α) (req yes : ι → Finset α)
    (m : ℕ) (within : ∀ i ∈ A, req i ⊆ K) (subset : ∀ i ∈ A, yes i ⊆ req i)
    (size : ∀ i ∈ A, (req i).card ≤ m) :
    ∃ U ⊆ K, A.card ≤ 2^m*(A.filter (fun i => U ∩ req i = yes i)).card := by
  classical
  let sat := fun i (U : Finset α) => U ∩ req i = yes i
  let k := min m K.card
  have count (i : ι) (hi : i ∈ A) :
      2^(K.card-k) ≤ (K.powerset.bipartiteAbove sat i).card := by
    let top := K \ (req i \ yes i)
    have sub : yes i ⊆ top := by
      intro x hx
      exact mem_sdiff.mpr ⟨within i hi (subset i hi hx), fun bad => (mem_sdiff.mp bad).2 hx⟩
    have incl : Icc (yes i) top ⊆ K.powerset.bipartiteAbove sat i := by
      intro U hU
      obtain ⟨l, r⟩ := mem_Icc.mp hU
      change U ∈ K.powerset.filter (fun V => sat i V)
      refine mem_filter.mpr ⟨mem_powerset.mpr (r.trans sdiff_subset), ?_⟩
      change U ∩ req i = yes i
      ext x
      constructor
      · intro hx
        obtain ⟨u, rq⟩ := mem_inter.mp hx
        by_contra bad
        exact (mem_sdiff.mp (r u)).2 (mem_sdiff.mpr ⟨rq, bad⟩)
      · intro hx; exact mem_inter.mpr ⟨l hx, subset i hi hx⟩
    have bounded := card_le_card (within i hi)
    have small := card_le_card (subset i hi)
    have diff : top.card-(yes i).card = K.card-(req i).card := by
      rw [show top = K \ (req i \ yes i) from rfl,
        card_sdiff_of_subset (sdiff_subset.trans (within i hi)), card_sdiff_of_subset (subset i hi)]
      omega
    have card := card_le_card incl
    rw [card_Icc_finset sub, diff] at card
    exact (Nat.pow_le_pow_right (by decide : 0<2) (Nat.sub_le_sub_left (le_min (size i hi) bounded) _)).trans card
  obtain ⟨U, mU, best⟩ := exists_max_image K.powerset (fun U => (A.bipartiteBelow sat U).card)
    ⟨∅, mem_powerset.mpr (empty_subset _)⟩
  have total := card_nsmul_le_card_nsmul sat count (fun V hV => best V hV)
  change A.card*2^(K.card-k) ≤ K.powerset.card*(A.bipartiteBelow sat U).card at total
  rw [card_powerset, show K.card = K.card-k+k from (Nat.sub_add_cancel (min_le_right _ _)).symm] at total
  have kn : K.card-k+k-k = K.card-k := Nat.add_sub_cancel _ _
  rw [kn, pow_add] at total
  have final : A.card ≤ 2^k*(A.bipartiteBelow sat U).card := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (K.card-k))
    calc
      2^(K.card-k)*A.card = A.card*2^(K.card-k) := Nat.mul_comm _ _
      _ ≤ _ := total
      _ = _ := Nat.mul_assoc _ _ _
  exact ⟨U, mem_powerset.mp mU, final.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
    (by decide : 0<2) (min_le_left _ _)))⟩

/-- Each point forbids at most two others. If no point of a triple forbids a
member of its own triple, a single conflict-free set retains 1/512 of the
triples. Forbidden pairs need not be symmetric. -/
theorem isolate_triples {ι α : Type*} (A : Finset ι) (X : Finset α)
    (points : ι → Finset α) (other : α → Finset α)
    (belongs : ∀ i ∈ A, points i ⊆ X) (three : ∀ i ∈ A, (points i).card ≤ 3)
    (within : ∀ p ∈ X, other p ⊆ X) (two : ∀ p ∈ X, (other p).card ≤ 2)
    (separate : ∀ i ∈ A, ∀ p ∈ points i, Disjoint (points i) (other p)) :
    ∃ Z ⊆ X, (∀ p ∈ Z, Disjoint Z (other p)) ∧
      ∃ T ⊆ A, (∀ i ∈ T, points i ⊆ Z) ∧ A.card ≤ 512 * T.card := by
  classical
  let block := fun i => (points i).biUnion other
  let req := fun i => points i ∪ block i
  have range (i) (hi : i ∈ A) : req i ⊆ X := by
    apply union_subset (belongs i hi)
    intro x hx
    obtain ⟨p, hp, px⟩ := mem_biUnion.mp hx
    exact within p (belongs i hi hp) px
  have sizes (i) (hi : i ∈ A) : (req i).card ≤ 9 := calc
    (req i).card ≤ (points i).card + (block i).card := card_union_le ..
    _ ≤ (points i).card + ∑ p ∈ points i, (other p).card :=
      Nat.add_le_add_left card_biUnion_le _
    _ ≤ (points i).card + ∑ _p ∈ points i, 2 :=
      Nat.add_le_add_left (sum_le_sum (fun p hp => two p (belongs i hi hp))) _
    _ ≤ 9 := by simp; have := three i hi; omega
  obtain ⟨U, uX, wins⟩ := choose_bits A X req points 9 range
    (fun _ _ => subset_union_left) sizes
  let Z := U.filter (fun p => Disjoint U (other p))
  have zU : Z ⊆ U := filter_subset _ _
  refine ⟨Z, zU.trans uX, fun p hp => (mem_filter.mp hp).2.mono_left
    (show (Z : Set α) ⊆ (U : Set α) from zU), ?_⟩
  refine ⟨A.filter (fun i => points i ⊆ Z), filter_subset _ _, fun i hi => (mem_filter.mp hi).2, ?_⟩
  apply wins.trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro i hi
  obtain ⟨iA, agree⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨iA, ?_⟩
  intro p hp
  have pU : p ∈ U := (mem_inter.mp (agree.symm ▸ hp)).1
  refine mem_filter.mpr ⟨pU, disjoint_left.mpr ?_⟩
  intro q qU pq
  have qb : q ∈ block i := mem_biUnion.mpr ⟨p, hp, pq⟩
  have qr : q ∈ req i := mem_union_right _ qb
  have qi : q ∈ points i := agree ▸ mem_inter.mpr ⟨qU, qr⟩
  exact disjoint_left.mp (separate i iA p hp) qi pq

open OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3
  (line_eq_of_span off_anchor_line_card_le_two pencil_three_bound)

private lemma exact_three {S : Finset ℝ²} {a b c : ℝ²}
    (card : S.card = 3) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ({a, b, c} : Finset ℝ²) = S := by
  classical
  apply eq_of_subset_of_card_le
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · rw [card]
    simp [ab, ac, bc]

lemma one_pair {B : Finset ℝ²} {p a b c d : ℝ²} (hp : p ∉ B)
    (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B) (hd : d ∈ B)
    (different : line[ℝ, a, b] ≠ line[ℝ, c, d])
    (u : p ∈ line[ℝ, a, b]) (v : p ∈ line[ℝ, c, d]) :
    ∃ s : Finset (AffineSubspace ℝ ℝ²), s.card = 2 ∧
      ∀ M ∈ s, p ∈ M ∧ ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ M = line[ℝ, a, b] := by
  classical
  have distinct {x y : ℝ²} (hx : x ∈ B) (h : p ∈ line[ℝ, x, y]) : x ≠ y := by
    rintro rfl
    have eq : p = x := by simpa only [Set.pair_eq_singleton, AffineSubspace.mem_affineSpan_singleton] using h
    exact hp (eq ▸ hx)
  refine ⟨{line[ℝ, a, b], line[ℝ, c, d]}, by simp [different], ?_⟩
  intro M hM
  rcases mem_insert.mp hM with rfl | last
  · exact ⟨u, a, ha, b, hb, distinct ha u, rfl⟩
  · have eq := mem_singleton.mp last
    subst M
    exact ⟨v, c, hc, d, hd, distinct hc v, rfl⟩

/-- Choose a single pair at each covered point, using the three-point
condition to pass from the original linewise witnesses to all its points. -/
lemma choose_secants {W B : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (three : ∀ L ∈ A, (W.filter (fun p => p ∈ L)).card = 3)
    (witness : ∀ L ∈ A, (∀ q ∈ B, q ∉ L) ∧
    (∀ p ∈ W, ∀ q ∈ W, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) ∧
    ∃ p₁ ∈ W \ B, ∃ p₂ ∈ W \ B, ∃ p₃ ∈ W \ B,
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ L = line[ℝ, p₁, p₂] ∧ p₃ ∈ L ∧
      ∃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ : ℝ²,
        ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} : Finset ℝ²) ⊆ B ∧
        ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} : Finset ℝ²).card = 12 ∧
        line[ℝ, a₁, b₁] ≠ line[ℝ, c₁, d₁] ∧ p₁ ∈ line[ℝ, a₁, b₁] ∧ p₁ ∈ line[ℝ, c₁, d₁] ∧
        line[ℝ, a₂, b₂] ≠ line[ℝ, c₂, d₂] ∧ p₂ ∈ line[ℝ, a₂, b₂] ∧ p₂ ∈ line[ℝ, c₂, d₂] ∧
        line[ℝ, a₃, b₃] ≠ line[ℝ, c₃, d₃] ∧ p₃ ∈ line[ℝ, a₃, b₃] ∧ p₃ ∈ line[ℝ, c₃, d₃]) :
    (∀ L ∈ A, (∃ a b : ℝ², L = line[ℝ, a, b]) ∧ (∀ q ∈ B, q ∉ L) ∧
       ∀ p ∈ W, ∀ q ∈ W, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) ∧
    ∃ sec : ℝ² → Finset (AffineSubspace ℝ ℝ²),
      ∀ p ∈ A.biUnion (fun L => W.filter (fun q => q ∈ L)),
      p ∈ W \ B ∧ (sec p).card = 2 ∧ ∀ M ∈ sec p, p ∈ M ∧ ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ M = line[ℝ, a, b] := by
  classical
  constructor
  · intro L hL
    obtain ⟨avoid, vert, p₁, _, p₂, _, _, _, _, _, _, eq, _⟩ := witness L hL
    exact ⟨⟨p₁, p₂, eq⟩, avoid, vert⟩
  let X := A.biUnion (fun L => W.filter (fun q => q ∈ L))
  have localPair (p : ℝ²) (hp : p ∈ X) : p ∈ W \ B ∧
      ∃ s : Finset (AffineSubspace ℝ ℝ²), s.card = 2 ∧ ∀ M ∈ s, p ∈ M ∧ ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ M = line[ℝ, a, b] := by
    obtain ⟨L, hL, pL⟩ := mem_biUnion.mp hp
    obtain ⟨_, _, p₁, h₁, p₂, h₂, p₃, h₃, ne₁₂, ne₁₃, ne₂₃, eL, p₃L,
      a, b, c, d, e, f, g, h, i, j, k, l, anchors, _, d₁, u₁, v₁, d₂, u₂, v₂, d₃, u₃, v₃⟩ := witness L hL
    have p₁L : p₁ ∈ L := eL ▸ left_mem_affineSpan_pair ℝ p₁ p₂
    have p₂L : p₂ ∈ L := eL ▸ right_mem_affineSpan_pair ℝ p₁ p₂
    have covered := exact_three (three L hL)
      (mem_filter.mpr ⟨(mem_sdiff.mp h₁).1, p₁L⟩)
      (mem_filter.mpr ⟨(mem_sdiff.mp h₂).1, p₂L⟩)
      (mem_filter.mpr ⟨(mem_sdiff.mp h₃).1, p₃L⟩) ne₁₂ ne₁₃ ne₂₃
    have member : p ∈ ({p₁, p₂, p₃} : Finset ℝ²) := covered ▸ pL
    simp only [mem_insert, mem_singleton] at member
    rcases member with rfl|rfl|rfl
    · exact ⟨h₁, one_pair (mem_sdiff.mp h₁).2
        (anchors (by simp)) (anchors (by simp)) (anchors (by simp)) (anchors (by simp)) d₁ u₁ v₁⟩
    · exact ⟨h₂, one_pair (mem_sdiff.mp h₂).2
        (anchors (by simp)) (anchors (by simp)) (anchors (by simp)) (anchors (by simp)) d₂ u₂ v₂⟩
    · exact ⟨h₃, one_pair (mem_sdiff.mp h₃).2
        (anchors (by simp)) (anchors (by simp)) (anchors (by simp)) (anchors (by simp)) d₃ u₃ v₃⟩
  let sec := fun p : ℝ² => if hp : p ∈ X then (localPair p hp).2.choose else ∅
  refine ⟨sec, fun p hp => ?_⟩
  have mem : p ∈ X := hp
  simpa only [sec, dif_pos mem] using And.intro (localPair p mem).1 (localPair p mem).2.choose_spec

/- Isolate both chosen anchor secants at every surviving mark. A distinguished
secant with two anchors can forbid at most one other off-anchor point. -/
set_option maxHeartbeats 1200000 in
theorem isolate_geometry {W B X : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hBW : B ⊆ W) (hNC : NonCollinearFor 5 (W : Set ℝ²))
    (sec : ℝ² → Finset (AffineSubspace ℝ ℝ²))
    (lines : ∀ L ∈ A, (∃ a b : ℝ², L = line[ℝ, a, b]) ∧ ∀ q ∈ B, q ∉ L)
    (three : ∀ L ∈ A, (W.filter (fun p => p ∈ L)).card = 3)
    (covered : ∀ L ∈ A, W.filter (fun p => p ∈ L) ⊆ X)
    (marks : ∀ p ∈ X, p ∈ W \ B ∧ (sec p).card = 2 ∧ ∀ M ∈ sec p, p ∈ M ∧ ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ M = line[ℝ, a, b]) :
    ∃ Z ⊆ X, (∀ p ∈ Z, ∀ M ∈ sec p, ∀ q ∈ Z, q ∈ M → q = p) ∧
      ∃ T ⊆ A, (∀ L ∈ T, W.filter (fun p => p ∈ L) ⊆ Z) ∧ A.card ≤ 512 * T.card := by
  classical
  let points := fun L : AffineSubspace ℝ ℝ² => W.filter (fun p => p ∈ L)
  let side := fun (p : ℝ²) (M : AffineSubspace ℝ ℝ²) => (X.filter (fun q => q ∈ M)).erase p
  let other := fun p => (sec p).biUnion (side p)
  have subsetX (p : ℝ²) (_hp : p ∈ X) : other p ⊆ X := by
    intro q hq
    obtain ⟨M, _, hqM⟩ := mem_biUnion.mp hq
    exact (mem_filter.mp (mem_erase.mp hqM).2).1
  have atMostOne (p : ℝ²) (hp : p ∈ X) (M) (hM : M ∈ sec p) : (side p M).card ≤ 1 := by
    obtain ⟨pM, a, aB, b, bB, ab, rfl⟩ := (marks p hp).2.2 M hM
    have sub : X.filter (fun q => q ∈ line[ℝ, a, b]) ⊆ (W \ B).filter (fun q => q ∈ line[ℝ, a, b]) := by
      intro q hq
      obtain ⟨qX, qM⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨(marks q qX).1, qM⟩
    have bound := (card_le_card sub).trans (off_anchor_line_card_le_two hBW hNC aB bB ab)
    have mem : p ∈ X.filter (fun q => q ∈ line[ℝ, a, b]) := mem_filter.mpr ⟨hp, pM⟩
    have count := card_erase_add_one mem
    dsimp only [side]
    omega
  have two (p : ℝ²) (hp : p ∈ X) : (other p).card ≤ 2 := calc
    (other p).card ≤ ∑ M ∈ sec p, (side p M).card := card_biUnion_le
    _ ≤ ∑ _M ∈ sec p, 1 := sum_le_sum (atMostOne p hp)
    _ = 2 := by simp [(marks p hp).2.1]
  have separate (L) (hL : L ∈ A) (p) (hp : p ∈ points L) : Disjoint (points L) (other p) := by
    apply disjoint_left.mpr
    intro q hq otherq
    obtain ⟨M, hM, qside⟩ := mem_biUnion.mp otherq
    obtain ⟨qp, qmem⟩ := mem_erase.mp qside
    obtain ⟨pM, a, aB, b, _, _, Mab⟩ := (marks p (covered L hL hp)).2.2 M hM
    have eqM := line_eq_of_span ⟨a, b, Mab⟩ (mem_filter.mp qmem).2 pM qp
    have eqL := line_eq_of_span (lines L hL).1 (mem_filter.mp hq).2 (mem_filter.mp hp).2 qp
    have aM : a ∈ M := Mab ▸ left_mem_affineSpan_pair ℝ a b
    exact (lines L hL).2 a aB (eqL ▸ eqM.symm ▸ aM)
  obtain ⟨Z, zX, privateZ, T, tA, tZ, count⟩ := isolate_triples A X points other covered
    (fun L hL => (three L hL).le) subsetX two separate
  refine ⟨Z, zX, ?_, T, tA, tZ, count⟩
  intro p hp M Mp q hq qM
  by_contra ne
  have sideq : q ∈ side p M := mem_erase.mpr ⟨ne, mem_filter.mpr ⟨zX hq, qM⟩⟩
  exact disjoint_left.mp (privateZ p hp) hq (mem_biUnion.mpr ⟨M, Mp, sideq⟩)

/- Store the original twelve distinct anchors as three consecutive
four-element blocks; each of the three marks uses one of these blocks. -/
set_option maxRecDepth 3000 in
set_option maxHeartbeats 1800000 in
lemma certificates {W B : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (three : ∀ L ∈ A, (W.filter (fun p => p ∈ L)).card = 3)
    (witness : ∀ L ∈ A, (∀ q ∈ B, q ∉ L) ∧
    (∀ p ∈ W, ∀ q ∈ W, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) ∧
    ∃ p₁ ∈ W \ B, ∃ p₂ ∈ W \ B, ∃ p₃ ∈ W \ B,
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ L = line[ℝ, p₁, p₂] ∧ p₃ ∈ L ∧
      ∃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ : ℝ²,
        ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} : Finset ℝ²) ⊆ B ∧
        ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} : Finset ℝ²).card = 12 ∧
        line[ℝ, a₁, b₁] ≠ line[ℝ, c₁, d₁] ∧ p₁ ∈ line[ℝ, a₁, b₁] ∧ p₁ ∈ line[ℝ, c₁, d₁] ∧
        line[ℝ, a₂, b₂] ≠ line[ℝ, c₂, d₂] ∧ p₂ ∈ line[ℝ, a₂, b₂] ∧ p₂ ∈ line[ℝ, c₂, d₂] ∧
        line[ℝ, a₃, b₃] ≠ line[ℝ, c₃, d₃] ∧ p₃ ∈ line[ℝ, a₃, b₃] ∧ p₃ ∈ line[ℝ, c₃, d₃]) :
    ∀ L ∈ A, ∃ f : Fin 12 → ℝ², (univ.image f).card = 12 ∧ (∀ i, f i ∈ B) ∧
      ∀ p ∈ W.filter (fun q => q ∈ L), ∃ i ∈ ({0, 4, 8} : Finset (Fin 12)),
        line[ℝ, f i, f (i+1)] ≠ line[ℝ, f (i+2), f (i+3)] ∧
        p ∈ line[ℝ, f i, f (i+1)] ∧ p ∈ line[ℝ, f (i+2), f (i+3)] := by
  classical
  intro L hL
  obtain ⟨_, _, p₁, h₁, p₂, h₂, p₃, h₃, ne₁₂, ne₁₃, ne₂₃, eL, p₃L,
    a, b, c, d, e, f, g, h, i, j, k, l, anchors, anchorCard, d₁, u₁, v₁, d₂, u₂, v₂, d₃, u₃, v₃⟩ := witness L hL
  have p₁L : p₁ ∈ L := eL ▸ left_mem_affineSpan_pair ℝ p₁ p₂
  have p₂L : p₂ ∈ L := eL ▸ right_mem_affineSpan_pair ℝ p₁ p₂
  have covered := exact_three (three L hL)
    (mem_filter.mpr ⟨(mem_sdiff.mp h₁).1, p₁L⟩)
    (mem_filter.mpr ⟨(mem_sdiff.mp h₂).1, p₂L⟩)
    (mem_filter.mpr ⟨(mem_sdiff.mp h₃).1, p₃L⟩) ne₁₂ ne₁₃ ne₂₃
  let v : Fin 12 → ℝ² := ![a, b, c, d, e, f, g, h, i, j, k, l]
  refine ⟨v, ?_, ?_, ?_⟩
  · have allIndices : (univ : Finset (Fin 12)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} := by decide
    rw [allIndices]
    simp only [image_insert, image_singleton]
    exact anchorCard
  · intro t
    fin_cases t <;> apply anchors <;> simp [v]
  · intro p hp
    have member : p ∈ ({p₁, p₂, p₃} : Finset ℝ²) := covered ▸ hp
    simp only [mem_insert, mem_singleton] at member
    rcases member with rfl|rfl|rfl
    · exact ⟨0, by decide, d₁, u₁, v₁⟩
    · exact ⟨4, by decide, d₂, u₂, v₂⟩
    · exact ⟨8, by decide, d₃, u₃, v₃⟩

/-- If each retained triple touches a three-anchor secant, these secants
form an injectively marked family. The pencil bound gives its size. -/
lemma rich_cover {W B Z : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (sec : ℝ² → Finset (AffineSubspace ℝ ℝ²))
    (zW : Z ⊆ W)
    (lines : ∀ L ∈ A, (∃ a b : ℝ², L = line[ℝ, a, b]) ∧ 3 ≤ (W.filter (fun p => p ∈ L)).card)
    (onSec : ∀ p ∈ Z, ∀ M ∈ sec p, p ∈ M)
    (uniqueMark : ∀ p ∈ Z, ∀ M ∈ sec p, ∀ q ∈ Z, q ∈ M → q = p)
    (hit : ∀ L ∈ A, ∃ p ∈ Z, p ∈ L ∧ ∃ M ∈ sec p, 3 ≤ (B.filter (fun q => q ∈ M)).card) :
    ∃ R ⊆ Z, ∃ f : ℝ² → AffineSubspace ℝ ℝ², (R : Set ℝ²).InjOn f ∧
      (∀ p ∈ R, f p ∈ sec p ∧ 3 ≤ (B.filter (fun q => q ∈ f p)).card) ∧
      (∀ L ∈ A, ∃ p ∈ R, p ∈ L) ∧ 2 * A.card ≤ R.card*(W.card-1) := by
  classical
  let R := Z.filter (fun p => ∃ M ∈ sec p, 3 ≤ (B.filter (fun q => q ∈ M)).card)
  have rZ : R ⊆ Z := filter_subset _ _
  have witness (p : ℝ²) (hp : p ∈ R) : ∃ M ∈ sec p, 3 ≤ (B.filter (fun q => q ∈ M)).card :=
    (mem_filter.mp hp).2
  let f := fun p : ℝ² => if hp : p ∈ R then (witness p hp).choose else ⊥
  have hf (p : ℝ²) (hp : p ∈ R) : f p ∈ sec p ∧ 3 ≤ (B.filter (fun q => q ∈ f p)).card := by
    simpa only [f, dif_pos hp] using (witness p hp).choose_spec
  have covers (L) (hL : L ∈ A) : ∃ p ∈ R, p ∈ L := by
    obtain ⟨p, pZ, pL, M, Mp, n⟩ := hit L hL
    exact ⟨p, mem_filter.mpr ⟨pZ, M, Mp, n⟩, pL⟩
  refine ⟨R, rZ, f, ?_, hf, covers, ?_⟩
  · intro p hp q hq same
    have qM : q ∈ f p := same ▸ onSec q (rZ hq) (f q) (hf q hq).1
    exact (uniqueMark p (rZ hp) (f p) (hf p hp).1 q (rZ hq) qM).symm
  · let edge := fun (L : AffineSubspace ℝ ℝ²) (p : ℝ²) => p ∈ L
    have lower (L) (hL : L ∈ A) : 1 ≤ (R.bipartiteAbove edge L).card := by
      obtain ⟨p, hp, pL⟩ := covers L hL
      apply card_pos.mpr
      exact ⟨p, mem_filter.mpr ⟨hp, pL⟩⟩
    have upper (p) (hp : p ∈ R) : (A.bipartiteBelow edge p).card ≤ (W.card-1)/2 := by
      have b := pencil_three_bound lines (zW (rZ hp))
      change (A.filter (fun L => p ∈ L)).card ≤ (W.card-1)/2
      omega
    have bound := card_nsmul_le_card_nsmul edge lower upper
    change A.card*1 ≤ R.card*((W.card-1)/2) at bound
    rw [Nat.mul_one] at bound
    calc 2 * A.card ≤ 2 * (R.card*((W.card-1)/2)) := Nat.mul_le_mul_left _ bound
         _ = R.card*(((W.card-1)/2)*2) := by ring
         _ ≤ R.card*(W.card-1) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

/-- All six designated lines on each retained triple are ordinary lines of the anchors. -/
def H1 : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∀ η : ℝ, 0 < η → η < 1/6 → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
  ∀ W B : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
  B ⊆ W → 12 ≤ B.card → (B.card : ℝ)^2 ≤ (C : ℝ)*W.card →
  ∀ (Z : Finset ℝ²) (sec : ℝ² → Finset (AffineSubspace ℝ ℝ²)), Z ⊆ W \ B →
  (∀ p ∈ Z, (sec p).card = 2 ∧ ∀ M ∈ sec p, p ∈ M ∧ ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ M = line[ℝ, a, b]) →
  (∀ p ∈ Z, ∀ M ∈ sec p, ∀ q ∈ Z, q ∈ M → q = p) →
  ∀ A : Finset (AffineSubspace ℝ ℝ²), η*(W.card : ℝ)^2 ≤ A.card →
  (∀ L ∈ A, (∃ a b : ℝ², L = line[ℝ, a, b]) ∧ (∀ q ∈ B, q ∉ L) ∧
      (∀ p ∈ W, ∀ q ∈ W, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) ∧
      (W.filter (fun p => p ∈ L)).card = 3 ∧ W.filter (fun p => p ∈ L) ⊆ Z ∧
      ∃ f : Fin 12 → ℝ², (univ.image f).card = 12 ∧ (∀ i, f i ∈ B) ∧
      ∀ p ∈ W.filter (fun q => q ∈ L), ∃ i ∈ ({0, 4, 8} : Finset (Fin 12)),
        line[ℝ, f i, f (i+1)] ≠ line[ℝ, f (i+2), f (i+3)] ∧
        p ∈ line[ℝ, f i, f (i+1)] ∧ p ∈ line[ℝ, f (i+2), f (i+3)]) →
  (∀ L ∈ A, ∀ p ∈ W.filter (fun q => q ∈ L), ∀ M ∈ sec p, (B.filter (fun q => q ∈ M)).card ≤ 2) →
  ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
    c*(W.card : ℝ) ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

/-- Each retained triple meets an injectively marked three-anchor line, with a quantitative lower bound on the number of marks. -/
def H2 : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∀ η : ℝ, 0 < η → η < 1/6 → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
  ∀ W B : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
  B ⊆ W → 12 ≤ B.card → (B.card : ℝ)^2 ≤ (C : ℝ)*W.card →
  ∀ (Z : Finset ℝ²) (sec : ℝ² → Finset (AffineSubspace ℝ ℝ²)), Z ⊆ W \ B →
  (∀ p ∈ Z, (sec p).card = 2 ∧ ∀ M ∈ sec p, p ∈ M ∧ ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ M = line[ℝ, a, b]) →
  (∀ p ∈ Z, ∀ M ∈ sec p, ∀ q ∈ Z, q ∈ M → q = p) →
  ∀ A : Finset (AffineSubspace ℝ ℝ²), η*(W.card : ℝ)^2 ≤ A.card →
  (∀ L ∈ A, (∃ a b : ℝ², L = line[ℝ, a, b]) ∧ (∀ q ∈ B, q ∉ L) ∧
      (∀ p ∈ W, ∀ q ∈ W, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) ∧
      (W.filter (fun p => p ∈ L)).card = 3 ∧ W.filter (fun p => p ∈ L) ⊆ Z ∧
      ∃ f : Fin 12 → ℝ², (univ.image f).card = 12 ∧ (∀ i, f i ∈ B) ∧
      ∀ p ∈ W.filter (fun q => q ∈ L), ∃ i ∈ ({0, 4, 8} : Finset (Fin 12)),
        line[ℝ, f i, f (i+1)] ≠ line[ℝ, f (i+2), f (i+3)] ∧
        p ∈ line[ℝ, f i, f (i+1)] ∧ p ∈ line[ℝ, f (i+2), f (i+3)]) →
  (∃ R ⊆ Z, ∃ f : ℝ² → AffineSubspace ℝ ℝ², (R : Set ℝ²).InjOn f ∧
      (∀ p ∈ R, f p ∈ sec p ∧ 3 ≤ (B.filter (fun q => q ∈ f p)).card) ∧
      (∀ L ∈ A, ∃ p ∈ R, p ∈ L) ∧ 2 * A.card ≤ R.card*(W.card-1)) →
  ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
    c*(W.card : ℝ) ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R1_H2_R1.H1 := by
  classical
  intro ordinary rich C cpos η ηpos ηsmall
  have δpos : 0 < η/1024 := by positivity
  have δsmall : η/1024 < 1/6 := by linarith
  obtain ⟨d₁, c₁, c₁pos, N₁, first⟩ := ordinary C cpos (η/1024) δpos δsmall
  obtain ⟨d₂, c₂, c₂pos, N₂, second⟩ := rich C cpos (η/1024) δpos δsmall
  refine ⟨max d₁ d₂, min c₁ c₂, lt_min c₁pos c₂pos, max N₁ N₂, ?_⟩
  intro W B nW cap BW bsize bbound A density three witness
  obtain ⟨shape, sec, marks⟩ := choose_secants three witness
  have cert := certificates three witness
  let X := A.biUnion (fun L => W.filter (fun p => p ∈ L))
  have covered (L) (hL : L ∈ A) : W.filter (fun p => p ∈ L) ⊆ X :=
    fun p hp => mem_biUnion.mpr ⟨L, hL, hp⟩
  obtain ⟨Z, zX, uniqueMark, S, sA, sZ, pack⟩ := isolate_geometry BW cap sec
    (fun L hL => ⟨(shape L hL).1, (shape L hL).2.1⟩) three covered marks
  have zOut : Z ⊆ W \ B := fun p hp => (marks p (zX hp)).1
  have secZ := fun p (hp : p ∈ Z) => (marks p (zX hp)).2
  have cfg (L) (hL : L ∈ S) : (∃ a b : ℝ², L = line[ℝ, a, b]) ∧ (∀ q ∈ B, q ∉ L) ∧
      (∀ p ∈ W, ∀ q ∈ W, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) ∧
      (W.filter (fun p => p ∈ L)).card = 3 ∧ W.filter (fun p => p ∈ L) ⊆ Z ∧
      ∃ f : Fin 12 → ℝ², (univ.image f).card = 12 ∧ (∀ i, f i ∈ B) ∧
      ∀ p ∈ W.filter (fun q => q ∈ L), ∃ i ∈ ({0, 4, 8} : Finset (Fin 12)),
        line[ℝ, f i, f (i+1)] ≠ line[ℝ, f (i+2), f (i+3)] ∧
        p ∈ line[ℝ, f i, f (i+1)] ∧ p ∈ line[ℝ, f (i+2), f (i+3)] := by
    have h := shape L (sA hL)
    exact ⟨h.1, h.2.1, h.2.2, three L (sA hL), sZ L hL, cert L (sA hL)⟩
  let good := fun L : AffineSubspace ℝ ℝ² => ∀ p ∈ W.filter (fun q => q ∈ L), ∀ M ∈ sec p, (B.filter (fun q => q ∈ M)).card ≤ 2
  let G := S.filter good
  let T := S.filter (fun L => ¬good L)
  have gS : G ⊆ S := filter_subset _ _
  have tS : T ⊆ S := filter_subset _ _
  have parts : G.card+T.card = S.card := card_filter_add_card_filter_not good
  have packR : (A.card : ℝ) ≤ 512 * (S.card : ℝ) := by exact_mod_cast pack
  have partsR : (G.card : ℝ)+(T.card : ℝ) = S.card := by exact_mod_cast parts
  have dense : (η/1024)*(W.card : ℝ)^2 ≤ G.card ∨ (η/1024)*(W.card : ℝ)^2 ≤ T.card := by
    by_contra! bad
    obtain ⟨g, t⟩ := bad
    linarith only [density, packR, partsR, g, t]
  rcases dense with g|t
  · obtain ⟨F, nz, deg, many⟩ := first W B ((Nat.le_max_left _ _).trans nW) cap BW bsize bbound
      Z sec zOut secZ uniqueMark G g (fun L hL => cfg L (gS hL)) (fun L hL => (mem_filter.mp hL).2)
    refine ⟨F, nz, deg.trans (Nat.le_max_left _ _), ?_⟩
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg W.card)).trans many
  · have hit (L) (hL : L ∈ T) : ∃ p ∈ Z, p ∈ L ∧ ∃ M ∈ sec p, 3 ≤ (B.filter (fun q => q ∈ M)).card := by
      have bad : ¬good L := (mem_filter.mp hL).2
      change ¬(∀ p ∈ W.filter (fun q => q ∈ L), ∀ M ∈ sec p, (B.filter (fun q => q ∈ M)).card ≤ 2) at bad
      push Not at bad
      obtain ⟨p, hp, M, hM, n⟩ := bad
      exact ⟨p, sZ L (tS hL) hp, (mem_filter.mp hp).2, M, hM, n⟩
    have r := rich_cover (A:=T) (B:=B) sec (zOut.trans sdiff_subset)
      (fun L hL => ⟨(shape L (sA (tS hL))).1, (three L (sA (tS hL))).ge⟩)
      (fun p hp M hM => ((secZ p hp).2 M hM).1) uniqueMark hit
    obtain ⟨F, nz, deg, many⟩ := second W B ((Nat.le_max_right _ _).trans nW) cap BW bsize bbound
      Z sec zOut secZ uniqueMark T t (fun L hL => cfg L (tS hL)) r
    refine ⟨F, nz, deg.trans (Nat.le_max_right _ _), ?_⟩
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg W.card)).trans many

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R1_H2_R1_H1_R1
