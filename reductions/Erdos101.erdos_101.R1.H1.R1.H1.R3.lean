import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1

/-!
# Anchor-generated extraction and twelve-anchor-disjoint curve capture

We reduce the unmarked three-point-line capture problem `Erdos101.erdos_101.R1.H1.R1.H1`
via an anchor-generation pipeline, completely independent of 3-partite core pruning.

Unconditionally proved below:
1. Pair-packing density transfer (`six_mul_card_le`): any family `A` of lines each
   containing at least three points of `U` satisfies `6 * |A| ≤ |U| * (|U| - 1)`, which
   eliminates the ambient set `S` and forces `√(6 δ) * |S| ≤ |U|`.
2. Anchor-meeting elimination (`anchor_meeting_bound`): in an anchor-generated subset
   `W` with anchor set `B ⊆ W` (`|B|^2 ≤ C |W|`), at most `|B| * |W|` three-point lines
   meet `B`.
3. Shared-anchor elimination (`shared_anchor_bound`): for every point `p ∈ W \ B` with
   two defining anchor-lines from `B`, its four anchors are pairwise distinct, every
   anchor `x ∈ B` belongs to the anchor set of at most `2 * |B|` points of `W \ B` (by
   `NonCollinearFor 5 W`), and consequently at most `4 * |B|^3` lines outside `B` have
   any two points sharing an anchor.

Hence all but `O_C(|W|^{3/2})` surviving three-point lines avoid `B` and have three
distinct points whose twelve generating anchors in `B` are pairwise distinct.
The two hypotheses separate (H1) extracting a dense anchor-generated subconfiguration
from (H2) bounded-degree curve capture for twelve-anchor-disjoint three-point lines.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Extracting a positive-fraction anchor-generated subconfiguration retaining
quadratically many three-point lines from a dense planar three-point-line family. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ρ η : ℝ, 0 < ρ ∧ 0 < η ∧ ∃ C N : ℕ,
    ∀ U : Finset ℝ², N ≤ U.card → NonCollinearFor 5 (U : Set ℝ²) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²), δ * (U.card : ℝ)^2 ≤ A.card →
      (∀ L ∈ A, (∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ L = line[ℝ, a, b]) ∧
        3 ≤ (U.filter (fun p => p ∈ L)).card) →
      ∃ W B : Finset ℝ², W ⊆ U ∧ B ⊆ W ∧
        ρ * (U.card : ℝ) ≤ W.card ∧ (B.card : ℝ)^2 ≤ (C : ℝ) * W.card ∧
        ∃ A' : Finset (AffineSubspace ℝ ℝ²), A' ⊆ A ∧ η * (W.card : ℝ)^2 ≤ A'.card ∧
          (∀ L ∈ A', 3 ≤ (W.filter (fun p => p ∈ L)).card) ∧
          ∀ p ∈ W, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
            a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
            p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]

/-- Bounded-degree curve capture when a dense family of three-point lines avoids the
anchor set B and every surviving line has three points whose twelve generating anchors
in B are pairwise distinct. -/
def H2 : Prop :=
  ∀ C : ℕ, ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ W B : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
    B ⊆ W → (B.card : ℝ)^2 ≤ (C : ℝ) * W.card →
    ∀ A : Finset (AffineSubspace ℝ ℝ²), η * (W.card : ℝ)^2 ≤ A.card →
      (∀ L ∈ A, (∀ q ∈ B, q ∉ L) ∧
        ∃ p₁ ∈ W \ B, ∃ p₂ ∈ W \ B, ∃ p₃ ∈ W \ B,
          p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧
          L = line[ℝ, p₁, p₂] ∧ p₃ ∈ L ∧
          ∃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ : ℝ²,
            ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} : Finset ℝ²) ⊆ B ∧
            ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} : Finset ℝ²).card = 12 ∧
            line[ℝ, a₁, b₁] ≠ line[ℝ, c₁, d₁] ∧ p₁ ∈ line[ℝ, a₁, b₁] ∧ p₁ ∈ line[ℝ, c₁, d₁] ∧
            line[ℝ, a₂, b₂] ≠ line[ℝ, c₂, d₂] ∧ p₂ ∈ line[ℝ, a₂, b₂] ∧ p₂ ∈ line[ℝ, c₂, d₂] ∧
            line[ℝ, a₃, b₃] ≠ line[ℝ, c₃, d₃] ∧ p₃ ∈ line[ℝ, a₃, b₃] ∧ p₃ ∈ line[ℝ, c₃, d₃]) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c * (W.card : ℝ) ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

/-- Two distinct points on a spanned line uniquely determine that line. -/
lemma line_eq_of_span {L : AffineSubspace ℝ ℝ²}
    (hL : ∃ a b : ℝ², L = line[ℝ, a, b]) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨a, b, rfl⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

/-- Distinct three-point lines through a point p ∈ W cover disjoint sets of at least
two other points in W. -/
lemma pencil_three_bound {W : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, (∃ a b : ℝ², L = line[ℝ, a, b]) ∧ 3 ≤ (W.filter (fun q => q ∈ L)).card)
    {p : ℝ²} (hp : p ∈ W) :
    2 * (A.filter (fun L => p ∈ L)).card ≤ W.card - 1 := by
  let pencil := A.filter (fun L => p ∈ L)
  let others := fun L : AffineSubspace ℝ ℝ² => (W.filter (fun q => q ∈ L)).erase p
  have hdisj : (pencil : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint others := by
    intro L hL M hM hne
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    obtain ⟨hMA, hpM⟩ := Finset.mem_filter.mp hM
    apply Finset.disjoint_left.mpr
    intro q hqL hqM
    obtain ⟨hqp, hqL'⟩ := Finset.mem_erase.mp hqL
    have hqM' := (Finset.mem_erase.mp hqM).2
    exact hne ((line_eq_of_span (hA L hLA).1 hpL (Finset.mem_filter.mp hqL').2 hqp.symm).symm.trans
      (line_eq_of_span (hA M hMA).1 hpM (Finset.mem_filter.mp hqM').2 hqp.symm))
  have hcard (L) (hL : L ∈ pencil) : 2 ≤ (others L).card := by
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    have h3 : 3 ≤ (W.filter (fun q => q ∈ L)).card := (hA L hLA).2
    have hmem : p ∈ W.filter (fun q => q ∈ L) := Finset.mem_filter.mpr ⟨hp, hpL⟩
    change 2 ≤ ((W.filter (fun q => q ∈ L)).erase p).card
    rw [Finset.card_erase_of_mem hmem]
    omega
  have hsub : pencil.biUnion others ⊆ W.erase p := by
    intro q hq
    obtain ⟨L, _, hq⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
    exact Finset.mem_erase.mpr ⟨hne, (Finset.mem_filter.mp hmem).1⟩
  calc
    2 * pencil.card = ∑ _L ∈ pencil, 2 := by simp [mul_comm]
    _ ≤ ∑ L ∈ pencil, (others L).card := Finset.sum_le_sum hcard
    _ = (pencil.biUnion others).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (W.erase p).card := Finset.card_le_card hsub
    _ = W.card - 1 := Finset.card_erase_of_mem hp

/-- Pair packing for three-point lines: 6 * |A| ≤ |U| * (|U| - 1). -/
lemma six_mul_card_le {U : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, (∃ a b : ℝ², L = line[ℝ, a, b]) ∧ 3 ≤ (U.filter (fun p => p ∈ L)).card) :
    6 * A.card ≤ U.card * (U.card - 1) := by
  have hcount : (∑ L ∈ A, (U.filter (fun p => p ∈ L)).card) =
      ∑ p ∈ U, (A.filter (fun L => p ∈ L)).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun L p => p ∈ L)
  have hs : 3 * A.card ≤ ∑ L ∈ A, (U.filter (fun p => p ∈ L)).card := by
    calc
      3 * A.card = ∑ _L ∈ A, 3 := by simp [mul_comm]
      _ ≤ ∑ L ∈ A, (U.filter (fun p => p ∈ L)).card := Finset.sum_le_sum fun L hL => (hA L hL).2
  calc
    6 * A.card = 2 * (3 * A.card) := by ring
    _ ≤ 2 * ∑ p ∈ U, (A.filter (fun L => p ∈ L)).card := by rw [← hcount]; exact Nat.mul_le_mul_left 2 hs
    _ = ∑ p ∈ U, 2 * (A.filter (fun L => p ∈ L)).card := Finset.mul_sum ..
    _ ≤ ∑ _p ∈ U, (U.card - 1) := Finset.sum_le_sum fun p hp => pencil_three_bound hA hp
    _ = U.card * (U.card - 1) := by simp

/-- Lines meeting the anchor set B number at most |B| * |W|. -/
lemma anchor_meeting_bound {W B : Finset ℝ²} (hBW : B ⊆ W)
    {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, (∃ a b : ℝ², L = line[ℝ, a, b]) ∧ 3 ≤ (W.filter (fun p => p ∈ L)).card) :
    (A.filter (fun L => ∃ q ∈ B, q ∈ L)).card ≤ B.card * W.card := by
  have hsub : A.filter (fun L => ∃ q ∈ B, q ∈ L) ⊆ B.biUnion (fun q => A.filter (fun L => q ∈ L)) := by
    intro L hL
    obtain ⟨hLA, q, hqB, hqL⟩ := Finset.mem_filter.mp hL
    exact Finset.mem_biUnion.mpr ⟨q, hqB, Finset.mem_filter.mpr ⟨hLA, hqL⟩⟩
  calc
    _ ≤ (B.biUnion (fun q => A.filter (fun L => q ∈ L))).card := Finset.card_le_card hsub
    _ ≤ ∑ q ∈ B, (A.filter (fun L => q ∈ L)).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ B, W.card := Finset.sum_le_sum fun q hq => by
      have hp := pencil_three_bound hA (hBW hq)
      omega
    _ = B.card * W.card := by simp

/-- Any anchor line line[ℝ, x, y] (x, y ∈ B, x ≠ y) contains at most two points of W \ B
under NonCollinearFor 5 W. -/
lemma off_anchor_line_card_le_two {W B : Finset ℝ²} (hBW : B ⊆ W)
    (hcap : NonCollinearFor 5 (W : Set ℝ²)) {x y : ℝ²} (hx : x ∈ B) (hy : y ∈ B) (hxy : x ≠ y) :
    ((W \ B).filter (fun p => p ∈ line[ℝ, x, y])).card ≤ 2 := by
  set K := (W \ B).filter (fun p => p ∈ line[ℝ, x, y])
  by_contra! hgt
  have hxK : x ∉ K := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hx
  have hyK : y ∉ K := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hy
  have h5 : 5 ≤ (insert x (insert y K)).card := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxK]), Finset.card_insert_of_notMem hyK]
    omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h5
  have hTW : (T : Set ℝ²) ⊆ (W : Set ℝ²) := by
    intro p hp
    have hp' := hTsub hp
    simp only [Finset.mem_insert] at hp'
    rcases hp' with rfl | rfl | hpK
    · exact hBW hx
    · exact hBW hy
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hpK).1).1
  have hTcol : Collinear ℝ (T : Set ℝ²) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨x, x -ᵥ y, ?_⟩
    intro p hp
    have hpL : p ∈ line[ℝ, x, y] := by
      have hp' := hTsub hp
      simp only [Finset.mem_insert] at hp'
      rcases hp' with hpx | hpy | hpK
      · rw [hpx]; exact left_mem_affineSpan_pair ℝ x y
      · rw [hpy]; exact right_mem_affineSpan_pair ℝ x y
      · exact (Finset.mem_filter.mp hpK).2
    have hv' : p -ᵥ x ∈ Submodule.span ℝ ({x -ᵥ y} : Set ℝ²) := by
      simpa only [vectorSpan_pair] using
        vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan hpL (left_mem_affineSpan_pair ℝ x y)
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hv'
    exact ⟨r, by rw [hr, vsub_vadd]⟩
  exact hcap (T : Set ℝ²) hTW T.finite_toSet (by simpa using hTcard) hTcol

/-- For any point p ∉ B at the intersection of two distinct anchor lines line[ℝ, a, b]
and line[ℝ, c, d] with a, b, c, d ∈ B, the four anchors are pairwise distinct. -/
lemma four_anchors_distinct {B : Finset ℝ²} {p a b c d : ℝ²}
    (hpB : p ∉ B) (ha : a ∈ B) (hb : b ∈ B) (_hc : c ∈ B) (_hd : d ∈ B)
    (hab : a ≠ b) (hcd : c ≠ d) (hline : line[ℝ, a, b] ≠ line[ℝ, c, d])
    (hp1 : p ∈ line[ℝ, a, b]) (hp2 : p ∈ line[ℝ, c, d]) :
    ({a, b, c, d} : Finset ℝ²).card = 4 := by
  have hdisj : ∀ u ∈ ({a, b} : Finset ℝ²), u ∉ ({c, d} : Finset ℝ²) := by
    intro u hu1 hu2
    have huB : u ∈ B := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu1
      rcases hu1 with hua | hub
      · rw [hua]; exact ha
      · rw [hub]; exact hb
    have hpu : p ≠ u := fun h => hpB (h ▸ huB)
    have huL1 : u ∈ line[ℝ, a, b] := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu1
      rcases hu1 with hua | hub
      · rw [hua]; exact left_mem_affineSpan_pair ℝ a b
      · rw [hub]; exact right_mem_affineSpan_pair ℝ a b
    have huL2 : u ∈ line[ℝ, c, d] := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu2
      rcases hu2 with huc | hud
      · rw [huc]; exact left_mem_affineSpan_pair ℝ c d
      · rw [hud]; exact right_mem_affineSpan_pair ℝ c d
    exact hline ((affineSpan_pair_eq_of_mem_of_mem_of_ne hp1 huL1 hpu).symm.trans
      (affineSpan_pair_eq_of_mem_of_mem_of_ne hp2 huL2 hpu))
  have hac : a ≠ c := fun h => hdisj a (by simp) (by simp [h])
  have had : a ≠ d := fun h => hdisj a (by simp) (by simp [h])
  have hbc : b ≠ c := fun h => hdisj b (by simp) (by simp [h])
  have hbd : b ≠ d := fun h => hdisj b (by simp) (by simp [h])
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
    Finset.card_insert_of_notMem (by simp [hbc, hbd]),
    Finset.card_insert_of_notMem (by simp [hcd]),
    Finset.card_singleton]

/-- Shared-anchor elimination: given a choice of four generating anchors in B for each
point of W \ B, at most 4 * |B|^3 lines in A (disjoint from B) contain two distinct
points of W \ B whose anchor sets intersect. -/
lemma shared_anchor_bound {W B : Finset ℝ²} (hBW : B ⊆ W)
    (hcap : NonCollinearFor 5 (W : Set ℝ²))
    (anc : ℝ² → ℝ² × ℝ² × ℝ² × ℝ²)
    (hanc : ∀ p ∈ W \ B,
      (anc p).1 ∈ B ∧ (anc p).2.1 ∈ B ∧ (anc p).2.2.1 ∈ B ∧ (anc p).2.2.2 ∈ B ∧
      (anc p).1 ≠ (anc p).2.1 ∧ (anc p).2.2.1 ≠ (anc p).2.2.2 ∧
      p ∈ line[ℝ, (anc p).1, (anc p).2.1] ∧ p ∈ line[ℝ, (anc p).2.2.1, (anc p).2.2.2])
    {A₁ : Finset (AffineSubspace ℝ ℝ²)}
    (hA₁ : ∀ L ∈ A₁, ∃ a b : ℝ², L = line[ℝ, a, b]) :
    (A₁.filter (fun L => ∃ p ∈ W \ B, ∃ q ∈ W \ B, p ≠ q ∧ p ∈ L ∧ q ∈ L ∧
      ¬ Disjoint ({(anc p).1, (anc p).2.1, (anc p).2.2.1, (anc p).2.2.2} : Finset ℝ²)
        ({(anc q).1, (anc q).2.1, (anc q).2.2.1, (anc q).2.2.2} : Finset ℝ²))).card ≤
      4 * B.card ^ 3 := by
  let aset (p : ℝ²) : Finset ℝ² := {(anc p).1, (anc p).2.1, (anc p).2.2.1, (anc p).2.2.2}
  let N (x : ℝ²) : Finset ℝ² := (W \ B).filter (fun p => x ∈ aset p)
  have hN_card (x : ℝ²) (hx : x ∈ B) : (N x).card ≤ 2 * B.card := by
    have hsub : N x ⊆ (B.erase x).biUnion (fun y => (W \ B).filter (fun p => p ∈ line[ℝ, x, y])) := by
      intro p hp
      obtain ⟨hpWB, hxp⟩ := Finset.mem_filter.mp hp
      obtain ⟨ha, hb, hc, hd, hab, hcd, hp1, hp2⟩ := hanc p hpWB
      simp only [aset, Finset.mem_insert, Finset.mem_singleton] at hxp
      rcases hxp with rfl | rfl | rfl | rfl
      · exact Finset.mem_biUnion.mpr ⟨(anc p).2.1, Finset.mem_erase.mpr ⟨hab.symm, hb⟩,
          Finset.mem_filter.mpr ⟨hpWB, hp1⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨(anc p).1, Finset.mem_erase.mpr ⟨hab, ha⟩,
          Finset.mem_filter.mpr ⟨hpWB, by simpa only [Set.pair_comm] using hp1⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨(anc p).2.2.2, Finset.mem_erase.mpr ⟨hcd.symm, hd⟩,
          Finset.mem_filter.mpr ⟨hpWB, hp2⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨(anc p).2.2.1, Finset.mem_erase.mpr ⟨hcd, hc⟩,
          Finset.mem_filter.mpr ⟨hpWB, by simpa only [Set.pair_comm] using hp2⟩⟩
    calc
      (N x).card ≤ ((B.erase x).biUnion (fun y => (W \ B).filter (fun p => p ∈ line[ℝ, x, y]))).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ y ∈ B.erase x, ((W \ B).filter (fun p => p ∈ line[ℝ, x, y])).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ B.erase x, 2 := Finset.sum_le_sum fun y hy =>
        off_anchor_line_card_le_two hBW hcap hx (Finset.mem_erase.mp hy).2 (Finset.mem_erase.mp hy).1.symm
      _ = 2 * (B.erase x).card := by simp [mul_comm]
      _ ≤ 2 * B.card := Nat.mul_le_mul_left 2 (Finset.card_erase_le)
  let Bad := A₁.filter (fun L => ∃ p ∈ W \ B, ∃ q ∈ W \ B, p ≠ q ∧ p ∈ L ∧ q ∈ L ∧
    ¬ Disjoint (aset p) (aset q))
  have hBad_sub : Bad ⊆ B.biUnion (fun x => (N x ×ˢ N x).image (fun pq => line[ℝ, pq.1, pq.2])) := by
    intro L hL
    obtain ⟨hLA₁, p, hpWB, q, hqWB, hpq, hpL, hqL, hnd⟩ := Finset.mem_filter.mp hL
    obtain ⟨x, hxp, hxq⟩ := Finset.not_disjoint_iff.mp hnd
    have hxB : x ∈ B := by
      obtain ⟨ha, hb, hc, hd, _⟩ := hanc p hpWB
      simp only [aset, Finset.mem_insert, Finset.mem_singleton] at hxp
      rcases hxp with rfl | rfl | rfl | rfl <;> assumption
    refine Finset.mem_biUnion.mpr ⟨x, hxB, Finset.mem_image.mpr ⟨(p, q), ?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hpWB, hxp⟩, Finset.mem_filter.mpr ⟨hqWB, hxq⟩⟩
    · exact line_eq_of_span (hA₁ L hLA₁) hpL hqL hpq
  calc
    Bad.card ≤ (B.biUnion (fun x => (N x ×ˢ N x).image (fun pq => line[ℝ, pq.1, pq.2]))).card :=
      Finset.card_le_card hBad_sub
    _ ≤ ∑ x ∈ B, ((N x ×ˢ N x).image (fun pq => line[ℝ, pq.1, pq.2])).card := Finset.card_biUnion_le
    _ ≤ ∑ x ∈ B, (N x ×ˢ N x).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ = ∑ x ∈ B, (N x).card * (N x).card := Finset.sum_congr rfl fun _ _ => Finset.card_product _ _
    _ ≤ ∑ _x ∈ B, (2 * B.card) * (2 * B.card) := Finset.sum_le_sum fun x hx =>
      Nat.mul_le_mul (hN_card x hx) (hN_card x hx)
    _ = 4 * B.card ^ 3 := by simp; ring

/-- Extracting three distinct elements from a Finset of cardinality at least 3. -/
lemma exists_three_distinct {α : Type*} {s : Finset α} (hs : 3 ≤ s.card) :
    ∃ p₁ ∈ s, ∃ p₂ ∈ s, ∃ p₃ ∈ s, p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ := by
  obtain ⟨p₁, hp₁⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have h2 : 2 ≤ (s.erase p₁).card := by rw [Finset.card_erase_of_mem hp₁]; omega
  obtain ⟨p₂, hp₂⟩ := Finset.card_pos.mp (by omega : 0 < (s.erase p₁).card)
  have h3 : 1 ≤ ((s.erase p₁).erase p₂).card := by rw [Finset.card_erase_of_mem hp₂]; omega
  obtain ⟨p₃, hp₃⟩ := Finset.card_pos.mp (by omega : 0 < ((s.erase p₁).erase p₂).card)
  obtain ⟨h21, hp₂s⟩ := Finset.mem_erase.mp hp₂
  obtain ⟨h32, hp₃'⟩ := Finset.mem_erase.mp hp₃
  obtain ⟨h31, hp₃s⟩ := Finset.mem_erase.mp hp₃'
  exact ⟨p₁, hp₁, p₂, hp₂s, p₃, hp₃s, h21.symm, h31.symm, h32.symm⟩

/-- Disjoint union of three 4-element Finsets has cardinality 12. -/
lemma card_twelve_union {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ : ℝ²}
    (h1 : ({a₁, b₁, c₁, d₁} : Finset ℝ²).card = 4)
    (h2 : ({a₂, b₂, c₂, d₂} : Finset ℝ²).card = 4)
    (h3 : ({a₃, b₃, c₃, d₃} : Finset ℝ²).card = 4)
    (hd12 : Disjoint ({a₁, b₁, c₁, d₁} : Finset ℝ²) ({a₂, b₂, c₂, d₂} : Finset ℝ²))
    (hd13 : Disjoint ({a₁, b₁, c₁, d₁} : Finset ℝ²) ({a₃, b₃, c₃, d₃} : Finset ℝ²))
    (hd23 : Disjoint ({a₂, b₂, c₂, d₂} : Finset ℝ²) ({a₃, b₃, c₃, d₃} : Finset ℝ²)) :
    ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} : Finset ℝ²).card = 12 := by
  let s1 : Finset ℝ² := {a₁, b₁, c₁, d₁}
  let s2 : Finset ℝ² := {a₂, b₂, c₂, d₂}
  let s3 : Finset ℝ² := {a₃, b₃, c₃, d₃}
  have heq : ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} : Finset ℝ²) = (s1 ∪ s2) ∪ s3 := by
    ext x
    simp only [s1, s2, s3, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc]
  rw [heq, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
    Finset.card_union_of_disjoint hd12, h1, h2, h3]

lemma le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra! hlt
  have : b ^ 2 < a ^ 2 := by nlinarith
  linarith

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1.H1 := by
  intro hextract hcapture δ hδ
  obtain ⟨ρ, η, hρ, hη, C, N₁, hH1⟩ := hextract δ hδ
  obtain ⟨d, c, hc, N₂, hH2⟩ := hcapture C (η / 2) (half_pos hη)
  -- Choose M_W large enough so |B| * |W| + 4 * |B|^3 ≤ (η / 2) * |W|^2 whenever |W| ≥ M_W.
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt ((C : ℝ) / (η / 4)^2)
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt (16 * (C : ℝ)^3 / (η / 4)^2)
  let M_W : ℕ := max N₂ (max M₁ (max M₂ 1))
  -- Choose M_U large enough so |U| ≥ N₁ and ρ * |U| ≥ M_W.
  obtain ⟨M_U0, hM_U0⟩ := exists_nat_gt ((M_W : ℝ) / ρ)
  let M_U : ℕ := max N₁ M_U0
  -- Choose N large enough so |S| ≥ N and 6 * δ * |S|^2 ≤ |U|^2 forces |U| ≥ M_U.
  obtain ⟨N, hN⟩ := exists_nat_gt ((M_U : ℝ) / Real.sqrt (6 * δ))
  refine ⟨d, c * ρ * Real.sqrt (6 * δ), by positivity, max N 1, ?_⟩
  intro S U hSN hUS hScap A hAdense hAlines
  have hSpos : (0 : ℝ) < S.card := by
    have : 1 ≤ S.card := (le_max_right N 1).trans hSN
    exact_mod_cast (show 0 < S.card by omega)
  have hUspan : ∀ L ∈ A, (∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ L = line[ℝ, a, b]) ∧
      3 ≤ (U.filter (fun p => p ∈ L)).card := by
    intro L hL
    obtain ⟨hL4, h3⟩ := hAlines L hL
    refine ⟨?_, h3⟩
    obtain ⟨p₁, hp₁, p₂, hp₂, _, _, h12, _, _⟩ := exists_three_distinct h3
    obtain ⟨hp₁U, hp₁L⟩ := Finset.mem_filter.mp hp₁
    obtain ⟨hp₂U, hp₂L⟩ := Finset.mem_filter.mp hp₂
    exact ⟨p₁, hp₁U, p₂, hp₂U, h12,
      (OMA.R_Erdos101_erdos_101_R1.line_through hL4 hp₁L hp₂L h12).symm⟩
  -- Step 1: Pair packing transfers density from S to U.
  have hpack : 6 * A.card ≤ U.card * (U.card - 1) :=
    six_mul_card_le fun L hL => by
      obtain ⟨⟨a, _, b, _, _, hEq⟩, h3⟩ := hUspan L hL
      exact ⟨⟨a, b, hEq⟩, h3⟩
  have hUsq : (6 * δ) * (S.card : ℝ)^2 ≤ (U.card : ℝ)^2 := by
    have h1 : (6 * A.card : ℝ) ≤ (U.card : ℝ) * (U.card : ℝ) := by
      have hle : U.card * (U.card - 1) ≤ U.card * U.card := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      exact_mod_cast hpack.trans hle
    nlinarith [hAdense]
  have hUlower : Real.sqrt (6 * δ) * (S.card : ℝ) ≤ (U.card : ℝ) := by
    have hsq1 : (Real.sqrt (6 * δ) * (S.card : ℝ))^2 ≤ (U.card : ℝ)^2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact hUsq
    nlinarith [sq_nonneg ((U.card : ℝ) - Real.sqrt (6 * δ) * (S.card : ℝ)),
      Real.sqrt_nonneg (6 * δ), Nat.cast_nonneg (α := ℝ) U.card]
  have hU_ge_MU : M_U ≤ U.card := by
    have h1 : (M_U : ℝ) < Real.sqrt (6 * δ) * (N : ℝ) := by
      have hs : 0 < Real.sqrt (6 * δ) := Real.sqrt_pos.mpr (by positivity)
      exact (div_lt_iff₀ hs).mp hN |>.trans_eq (mul_comm _ _)
    have h2 : (N : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast (le_max_left N 1).trans hSN
    have h3 : (M_U : ℝ) < (U.card : ℝ) := by
      have hs : 0 ≤ Real.sqrt (6 * δ) := Real.sqrt_nonneg _
      nlinarith
    exact_mod_cast h3.le
  have hU_ge_N1 : N₁ ≤ U.card := (le_max_left N₁ M_U0).trans hU_ge_MU
  have hUcap : NonCollinearFor 5 (U : Set ℝ²) :=
    NonCollinearFor.subset (Finset.coe_subset.mpr hUS) hScap
  have hA_Udense : δ * (U.card : ℝ)^2 ≤ (A.card : ℝ) := by
    have hUScard : (U.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_le_card hUS
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hUScard 2) hδ.le).trans hAdense
  -- Step 2: Apply H1 to extract anchor-generated subconfiguration (W, B, A').
  obtain ⟨W, B, hWU, hBW, hWsize, hBsize, A', hA'A, hA'dense, hA'3, hgen⟩ :=
    hH1 U hU_ge_N1 hUcap A hA_Udense hUspan
  have hW_ge_MW : M_W ≤ W.card := by
    have h1 : (M_W : ℝ) < ρ * (M_U0 : ℝ) := by
      exact ((div_lt_iff₀ hρ).mp hM_U0).trans_eq (mul_comm _ _)
    have h2 : (M_U0 : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast (le_max_right N₁ M_U0).trans hU_ge_MU
    have h3 : (M_W : ℝ) < (W.card : ℝ) := by nlinarith
    exact_mod_cast h3.le
  have hW_ge_N2 : N₂ ≤ W.card := (le_max_left N₂ _).trans hW_ge_MW
  have hWpos : (0 : ℝ) < W.card := by
    have : 1 ≤ W.card := ((le_max_right M₂ 1).trans ((le_max_right M₁ _).trans (le_max_right N₂ _))).trans hW_ge_MW
    exact_mod_cast (show 0 < W.card by omega)
  have hWcap : NonCollinearFor 5 (W : Set ℝ²) :=
    NonCollinearFor.subset (Finset.coe_subset.mpr hWU) hUcap
  -- Step 3: Choose a canonical anchor quadruple for each p ∈ W \ B.
  have hgen_wb (p : ℝ²) (hp : p ∈ W \ B) :
      ∃ q : ℝ² × ℝ² × ℝ² × ℝ²,
        q.1 ∈ B ∧ q.2.1 ∈ B ∧ q.2.2.1 ∈ B ∧ q.2.2.2 ∈ B ∧
        q.1 ≠ q.2.1 ∧ q.2.2.1 ≠ q.2.2.2 ∧
        line[ℝ, q.1, q.2.1] ≠ line[ℝ, q.2.2.1, q.2.2.2] ∧
        p ∈ line[ℝ, q.1, q.2.1] ∧ p ∈ line[ℝ, q.2.2.1, q.2.2.2] := by
    obtain ⟨hpW, hpB⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hline, hp1, hp2⟩ := (hgen p hpW).resolve_left hpB
    exact ⟨(a, b, c, d), ha, hb, hc, hd, hab, hcd, hline, hp1, hp2⟩
  let anc (p : ℝ²) : ℝ² × ℝ² × ℝ² × ℝ² :=
    if hp : p ∈ W \ B then (hgen_wb p hp).choose else (0, 0, 0, 0)
  have hanc_spec (p : ℝ²) (hp : p ∈ W \ B) :
      (anc p).1 ∈ B ∧ (anc p).2.1 ∈ B ∧ (anc p).2.2.1 ∈ B ∧ (anc p).2.2.2 ∈ B ∧
      (anc p).1 ≠ (anc p).2.1 ∧ (anc p).2.2.1 ≠ (anc p).2.2.2 ∧
      line[ℝ, (anc p).1, (anc p).2.1] ≠ line[ℝ, (anc p).2.2.1, (anc p).2.2.2] ∧
      p ∈ line[ℝ, (anc p).1, (anc p).2.1] ∧ p ∈ line[ℝ, (anc p).2.2.1, (anc p).2.2.2] := by
    simpa only [anc, dif_pos hp] using (hgen_wb p hp).choose_spec
  -- Step 4: Eliminate anchor-meeting lines and shared-anchor lines.
  have hA'span : ∀ L ∈ A', (∃ a b : ℝ², L = line[ℝ, a, b]) ∧ 3 ≤ (W.filter (fun p => p ∈ L)).card := by
    intro L hL
    obtain ⟨⟨a, _, b, _, _, hEq⟩, _⟩ := hUspan L (hA'A hL)
    exact ⟨⟨a, b, hEq⟩, hA'3 L hL⟩
  let A₁ := A'.filter (fun L => ∀ q ∈ B, q ∉ L)
  let A_hit := A'.filter (fun L => ∃ q ∈ B, q ∈ L)
  have hHit : A_hit.card ≤ B.card * W.card := anchor_meeting_bound hBW hA'span
  let A_sh := A₁.filter (fun L => ∃ p ∈ W \ B, ∃ q ∈ W \ B, p ≠ q ∧ p ∈ L ∧ q ∈ L ∧
    ¬ Disjoint ({(anc p).1, (anc p).2.1, (anc p).2.2.1, (anc p).2.2.2} : Finset ℝ²)
      ({(anc q).1, (anc q).2.1, (anc q).2.2.1, (anc q).2.2.2} : Finset ℝ²))
  have hSh : A_sh.card ≤ 4 * B.card ^ 3 :=
    shared_anchor_bound hBW hWcap anc (fun p hp => by
      obtain ⟨h1, h2, h3, h4, h5, h6, _, h8, h9⟩ := hanc_spec p hp
      exact ⟨h1, h2, h3, h4, h5, h6, h8, h9⟩)
      (fun L hL => (hA'span L (Finset.mem_filter.mp hL).1).1)
  let A₂ := A₁ \ A_sh
  have hcover : A' ⊆ A_hit ∪ A_sh ∪ A₂ := by
    intro L hL
    by_cases hhit : ∃ q ∈ B, q ∈ L
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, hhit⟩))
    · have hL1 : L ∈ A₁ := Finset.mem_filter.mpr ⟨hL, by push Not at hhit; exact hhit⟩
      by_cases hsh : L ∈ A_sh
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hsh)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hL1, hsh⟩)
  have hcard_split : A'.card ≤ A_hit.card + A_sh.card + A₂.card :=
    (Finset.card_le_card hcover).trans ((Finset.card_union_le ..).trans
      (Nat.add_le_add_right (Finset.card_union_le ..) _))
  -- Step 5: Show A_hit and A_sh are each ≤ (η / 4) * |W|^2, so A₂ has ≥ (η / 2) * |W|^2 lines.
  have hη4_pos : 0 < η / 4 := by linarith only [hη]
  have hη4_sq_pos : 0 < (η / 4) ^ 2 := sq_pos_of_pos hη4_pos
  have hHit_real : (A_hit.card : ℝ) ≤ (η / 4) * (W.card : ℝ)^2 := by
    have hM1W : (M₁ : ℝ) ≤ (W.card : ℝ) := by
      exact_mod_cast ((le_max_left M₁ _).trans (le_max_right N₂ _)).trans hW_ge_MW
    have hC_le : (C : ℝ) ≤ (η / 4)^2 * (W.card : ℝ) := by
      have h1 : (C : ℝ) < (η / 4)^2 * (M₁ : ℝ) :=
        ((div_lt_iff₀ hη4_sq_pos).mp hM₁).trans_eq (mul_comm _ _)
      exact h1.le.trans (mul_le_mul_of_nonneg_left hM1W hη4_sq_pos.le)
    have hB_le : (B.card : ℝ) ≤ (η / 4) * (W.card : ℝ) := by
      have hsq : (B.card : ℝ)^2 ≤ ((η / 4) * (W.card : ℝ))^2 := by
        calc
          (B.card : ℝ)^2 ≤ (C : ℝ) * (W.card : ℝ) := hBsize
          _ ≤ ((η / 4)^2 * (W.card : ℝ)) * (W.card : ℝ) :=
            mul_le_mul_of_nonneg_right hC_le hWpos.le
          _ = ((η / 4) * (W.card : ℝ))^2 := by ring
      exact le_of_sq_le_sq_nonneg (mul_nonneg hη4_pos.le hWpos.le) hsq
    have hHit' : (A_hit.card : ℝ) ≤ (B.card : ℝ) * (W.card : ℝ) := by exact_mod_cast hHit
    calc
      (A_hit.card : ℝ) ≤ (B.card : ℝ) * (W.card : ℝ) := hHit'
      _ ≤ ((η / 4) * (W.card : ℝ)) * (W.card : ℝ) := mul_le_mul_of_nonneg_right hB_le hWpos.le
      _ = (η / 4) * (W.card : ℝ)^2 := by ring
  have hSh_real : (A_sh.card : ℝ) ≤ (η / 4) * (W.card : ℝ)^2 := by
    have hM2W : (M₂ : ℝ) ≤ (W.card : ℝ) := by
      exact_mod_cast ((le_max_left M₂ 1).trans ((le_max_right M₁ _).trans (le_max_right N₂ _))).trans hW_ge_MW
    have hC3_le : 16 * (C : ℝ)^3 ≤ (η / 4)^2 * (W.card : ℝ) := by
      have h1 : 16 * (C : ℝ)^3 < (η / 4)^2 * (M₂ : ℝ) :=
        ((div_lt_iff₀ hη4_sq_pos).mp hM₂).trans_eq (mul_comm _ _)
      exact h1.le.trans (mul_le_mul_of_nonneg_left hM2W hη4_sq_pos.le)
    have hB6 : (4 * (B.card : ℝ)^3)^2 ≤ ((η / 4) * (W.card : ℝ)^2)^2 := by
      have hBcub : ((B.card : ℝ)^2)^3 ≤ ((C : ℝ) * (W.card : ℝ))^3 :=
        pow_le_pow_left₀ (sq_nonneg _) hBsize 3
      calc
        (4 * (B.card : ℝ)^3)^2 = 16 * ((B.card : ℝ)^2)^3 := by ring
        _ ≤ 16 * ((C : ℝ) * (W.card : ℝ))^3 := by linarith only [hBcub]
        _ = (16 * (C : ℝ)^3) * (W.card : ℝ)^3 := by ring
        _ ≤ ((η / 4)^2 * (W.card : ℝ)) * (W.card : ℝ)^3 :=
          mul_le_mul_of_nonneg_right hC3_le (pow_nonneg hWpos.le 3)
        _ = ((η / 4) * (W.card : ℝ)^2)^2 := by ring
    have h4B3 : 4 * (B.card : ℝ)^3 ≤ (η / 4) * (W.card : ℝ)^2 :=
      le_of_sq_le_sq_nonneg (mul_nonneg hη4_pos.le (sq_nonneg _)) hB6
    have hSh' : (A_sh.card : ℝ) ≤ 4 * (B.card : ℝ)^3 := by exact_mod_cast hSh
    exact hSh'.trans h4B3
  have hA2dense : (η / 2) * (W.card : ℝ)^2 ≤ (A₂.card : ℝ) := by
    have hcs : (A'.card : ℝ) ≤ (A_hit.card : ℝ) + (A_sh.card : ℝ) + (A₂.card : ℝ) := by
      exact_mod_cast hcard_split
    linarith only [hA'dense, hHit_real, hSh_real, hcs]
  -- Step 6: Every line in A₂ has three points in W \ B with twelve pairwise distinct anchors.
  have hA2spec : ∀ L ∈ A₂, (∀ q ∈ B, q ∉ L) ∧
      ∃ p₁ ∈ W \ B, ∃ p₂ ∈ W \ B, ∃ p₃ ∈ W \ B,
        p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧
        L = line[ℝ, p₁, p₂] ∧ p₃ ∈ L ∧
        ∃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ : ℝ²,
          ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} : Finset ℝ²) ⊆ B ∧
          ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} : Finset ℝ²).card = 12 ∧
          line[ℝ, a₁, b₁] ≠ line[ℝ, c₁, d₁] ∧ p₁ ∈ line[ℝ, a₁, b₁] ∧ p₁ ∈ line[ℝ, c₁, d₁] ∧
          line[ℝ, a₂, b₂] ≠ line[ℝ, c₂, d₂] ∧ p₂ ∈ line[ℝ, a₂, b₂] ∧ p₂ ∈ line[ℝ, c₂, d₂] ∧
          line[ℝ, a₃, b₃] ≠ line[ℝ, c₃, d₃] ∧ p₃ ∈ line[ℝ, a₃, b₃] ∧ p₃ ∈ line[ℝ, c₃, d₃] := by
    intro L hL
    obtain ⟨hL1, hnotsh⟩ := Finset.mem_sdiff.mp hL
    obtain ⟨hLA', hdisjB⟩ := Finset.mem_filter.mp hL1
    refine ⟨hdisjB, ?_⟩
    have h3wb : 3 ≤ ((W \ B).filter (fun p => p ∈ L)).card := by
      have heq : (W \ B).filter (fun p => p ∈ L) = W.filter (fun p => p ∈ L) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_sdiff]
        exact ⟨fun ⟨⟨hpW, _⟩, hpL⟩ => ⟨hpW, hpL⟩,
          fun ⟨hpW, hpL⟩ => ⟨⟨hpW, fun hpB => hdisjB p hpB hpL⟩, hpL⟩⟩
      rw [heq]
      exact hA'3 L hLA'
    obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23⟩ := exists_three_distinct h3wb
    obtain ⟨hp₁WB, hp₁L⟩ := Finset.mem_filter.mp hp₁
    obtain ⟨hp₂WB, hp₂L⟩ := Finset.mem_filter.mp hp₂
    obtain ⟨hp₃WB, hp₃L⟩ := Finset.mem_filter.mp hp₃
    have hLeq : L = line[ℝ, p₁, p₂] := (line_eq_of_span (hA'span L hLA').1 hp₁L hp₂L h12).symm
    obtain ⟨ha1, hb1, hc1, hd1, hab1, hcd1, hln1, h1m1, h1m2⟩ := hanc_spec p₁ hp₁WB
    obtain ⟨ha2, hb2, hc2, hd2, hab2, hcd2, hln2, h2m1, h2m2⟩ := hanc_spec p₂ hp₂WB
    obtain ⟨ha3, hb3, hc3, hd3, hab3, hcd3, hln3, h3m1, h3m2⟩ := hanc_spec p₃ hp₃WB
    have hpair_disj : ∀ p ∈ W \ B, ∀ q ∈ W \ B, p ≠ q → p ∈ L → q ∈ L →
        Disjoint ({(anc p).1, (anc p).2.1, (anc p).2.2.1, (anc p).2.2.2} : Finset ℝ²)
          ({(anc q).1, (anc q).2.1, (anc q).2.2.1, (anc q).2.2.2} : Finset ℝ²) := by
      intro p hp q hq hpq hpL hqL
      by_contra hnd
      exact hnotsh (Finset.mem_filter.mpr ⟨hL1, p, hp, q, hq, hpq, hpL, hqL, hnd⟩)
    refine ⟨p₁, hp₁WB, p₂, hp₂WB, p₃, hp₃WB, h12, h13, h23, hLeq, hp₃L,
      (anc p₁).1, (anc p₁).2.1, (anc p₁).2.2.1, (anc p₁).2.2.2,
      (anc p₂).1, (anc p₂).2.1, (anc p₂).2.2.1, (anc p₂).2.2.2,
      (anc p₃).1, (anc p₃).2.1, (anc p₃).2.2.1, (anc p₃).2.2.2, ?_, ?_,
      hln1, h1m1, h1m2, hln2, h2m1, h2m2, hln3, h3m1, h3m2⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        assumption
    · exact card_twelve_union
        (four_anchors_distinct (Finset.mem_sdiff.mp hp₁WB).2 ha1 hb1 hc1 hd1 hab1 hcd1 hln1 h1m1 h1m2)
        (four_anchors_distinct (Finset.mem_sdiff.mp hp₂WB).2 ha2 hb2 hc2 hd2 hab2 hcd2 hln2 h2m1 h2m2)
        (four_anchors_distinct (Finset.mem_sdiff.mp hp₃WB).2 ha3 hb3 hc3 hd3 hab3 hcd3 hln3 h3m1 h3m2)
        (hpair_disj p₁ hp₁WB p₂ hp₂WB h12 hp₁L hp₂L)
        (hpair_disj p₁ hp₁WB p₃ hp₃WB h13 hp₁L hp₃L)
        (hpair_disj p₂ hp₂WB p₃ hp₃WB h23 hp₂L hp₃L)
  -- Step 7: Apply H2 and lift the captured subset from W back to U.
  obtain ⟨F, hF, hFdeg, hFcap⟩ := hH2 W B hW_ge_N2 hWcap hBW hBsize A₂ hA2dense hA2spec
  refine ⟨F, hF, hFdeg, ?_⟩
  have hsub_cap : (W.filter (fun p => eval (fun i => p i) F = 0)).card ≤
      (U.filter (fun p => eval (fun i => p i) F = 0)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ hWU)
  have hsub_real : ((W.filter (fun p => eval (fun i => p i) F = 0)).card : ℝ) ≤
      ((U.filter (fun p => eval (fun i => p i) F = 0)).card : ℝ) := by exact_mod_cast hsub_cap
  calc
    c * ρ * Real.sqrt (6 * δ) * (S.card : ℝ)
        = c * (ρ * (Real.sqrt (6 * δ) * (S.card : ℝ))) := by ring
    _ ≤ c * (ρ * (U.card : ℝ)) := by
      apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hUlower hρ.le) hc.le
    _ ≤ c * (W.card : ℝ) := mul_le_mul_of_nonneg_left hWsize hc.le
    _ ≤ ((W.filter (fun p => eval (fun i => p i) F = 0)).card : ℝ) := hFcap
    _ ≤ ((U.filter (fun p => eval (fun i => p i) F = 0)).card : ℝ) := hsub_real

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3
