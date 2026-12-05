import OMAReductions.R_Erdos101_erdos_101_R3

-- Reduction Erdos101.erdos_101.R3.H2.R8 of step Erdos101.erdos_101.R3.H2
-- Credit: @joshuadc11
-- uses note #195742
-- uses note #196959
-- uses note #197127

/-!
# Padding to fixed anchor budget C = 3 and 16-role general-position extraction

Reduces `Erdos101.erdos_101.R3.H2` to:
1. Geometric padding (`H1`): extending any nonempty one-round configuration `(T, B)`
   to `(S, A)` with `|A| = 6|B|`, `|S| = |T| + choose(5|B| + 1, 2)`, preserving
   no-five-collinear, one-step anchor generation, and at least as many four-point lines.
2. Fixed-budget 16-role general-position sparsity (`H2`): bounding four-point lines
   at the single anchor budget `C = 3` (`|B|^2 ≤ 3|T|`) when every surviving line
   avoids `B`, uses 16 role-colored anchors `0..15`, and satisfies pairwise witness
   general position (no anchor of one point lies on any anchor-join of another).
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R8

open EuclideanGeometry
open scoped Classical

/-- Pad the cardinalities of a nonempty one-round set while preserving the
no-five condition and at least as many four-point lines. -/
def H1 : Prop :=
  ∀ T B : Finset ℝ², 0 < T.card → NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
      p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    ∃ S A : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) ∧ A ⊆ S ∧
      (∀ p ∈ S, p ∈ A ∨ ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) ∧
      A.card = 6 * B.card ∧ S.card = T.card + (5 * B.card + 1).choose 2 ∧
      (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤ (linesWithPointsFor 4 (S : Set ℝ²)).ncard

/-- Uniform four-point line sparsity at fixed anchor budget `C = 3` for anchor-free
lines whose four points have 16 role-colored witnesses in pairwise general position. -/
def H2 : Prop :=
  ∀ s : ℕ, 0 < s → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ 3 * T.card →
    ∀ W : ℝ² → Fin 4 → ℝ²,
    (∀ p ∈ T \ B, (∀ i, W p i ∈ B) ∧ W p 0 ≠ W p 1 ∧ W p 2 ≠ W p 3 ∧
      line[ℝ, W p 0, W p 1] ≠ line[ℝ, W p 2, W p 3] ∧
      p ∈ line[ℝ, W p 0, W p 1] ∧ p ∈ line[ℝ, W p 2, W p 3]) →
    ∀ c : ℝ² → Fin 16, ∀ L4 : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ L4, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧ (∀ a ∈ B, a ∉ L) ∧
      (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q → p ∈ L → q ∈ L →
        ∀ i j k, W p i ≠ W p j → W q k ∉ line[ℝ, W p i, W p j]) ∧
      ∃ p : Fin 4 → ℝ², Function.Injective p ∧
        (∀ i, p i ∈ T \ B ∧ p i ∈ L) ∧
        ∀ i j, c (W (p i) j) = ⟨4 * i.1 + j.1, by omega⟩) →
    s * L4.card < T.card ^ 2

lemma padding_bounds {b n C : ℕ} (cheap : b ^ 2 ≤ C * n) :
    (6 * b) ^ 2 ≤ 3 * (n + (5 * b + 1).choose 2) ∧
    n + (5 * b + 1).choose 2 ≤ (1 + 15 * C) * n := by
  have twice : (5 * b + 1) * (5 * b) = (5 * b + 1).choose 2 * 2 := by
    simpa using Nat.add_one_mul_choose_eq (5 * b) 1
  have self : b ≤ b ^ 2 := Nat.le_self_pow (by decide) _
  constructor <;> nlinarith

lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

lemma line_cap_four {S : Finset ℝ²} (hnc : NonCollinearFor 5 (S : Set ℝ²))
    (a b : ℝ²) : (S.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨W, hWS, hW5⟩ := Finset.exists_subset_card_eq
    (show 5 ≤ (S.filter (fun p => p ∈ line[ℝ, a, b])).card by omega)
  have hWsub : (W : Set ℝ²) ⊆ (S : Set ℝ²) := fun x hx =>
    (Finset.mem_filter.mp (hWS hx)).1
  have hW_sub_L : (W : Set ℝ²) ⊆ (line[ℝ, a, b] : Set ℝ²) := fun x hx =>
    (Finset.mem_filter.mp (hWS hx)).2
  have hLcol : Collinear ℝ (line[ℝ, a, b] : Set ℝ²) := by
    rw [collinear_iff_of_mem (left_mem_affineSpan_pair ℝ a b)]
    refine ⟨b -ᵥ a, fun x hx => ?_⟩
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
    exact ⟨r, by rw [← hr, AffineMap.lineMap_apply]⟩
  exact hnc (W : Set ℝ²) hWsub W.finite_toSet
    (by rw [Set.ncard_coe_finset]; exact hW5) (hLcol.subset hW_sub_L)

lemma pencil_bound {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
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

lemma anchor_meeting_lines_bound {T B : Finset ℝ²} (hBT : B ⊆ T) :
    let A := (four_lines_finite T).toFinset
    3 * (A.filter (fun L => ∃ b ∈ B, b ∈ L)).card ≤ B.card * T.card := by
  intro A
  have hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²) := fun L hL =>
    (Set.Finite.mem_toFinset _).mp hL
  have hcover : A.filter (fun L => ∃ b ∈ B, b ∈ L) ⊆
      B.biUnion (fun b => A.filter (fun L => b ∈ L)) := by
    intro L hL
    obtain ⟨hLA, b, hbB, hbL⟩ := Finset.mem_filter.mp hL
    exact Finset.mem_biUnion.mpr ⟨b, hbB, Finset.mem_filter.mpr ⟨hLA, hbL⟩⟩
  have hle : (A.filter (fun L => ∃ b ∈ B, b ∈ L)).card ≤
      ∑ b ∈ B, (A.filter (fun L => b ∈ L)).card :=
    (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  calc 3 * (A.filter (fun L => ∃ b ∈ B, b ∈ L)).card
      ≤ 3 * ∑ b ∈ B, (A.filter (fun L => b ∈ L)).card := Nat.mul_le_mul_left 3 hle
    _ = ∑ b ∈ B, 3 * (A.filter (fun L => b ∈ L)).card := by rw [Finset.mul_sum]
    _ ≤ ∑ _b ∈ B, T.card := Finset.sum_le_sum fun b hb =>
        (pencil_bound hA (hBT hb)).trans (Nat.sub_le _ _)
    _ = B.card * T.card := by simp

/-- Counting lines carrying a pair `p, q` where an anchor of `q` lies in `D p`. -/
lemma forbidden_lines_le
    (T B : Finset ℝ²) (D visible : ℝ² → Finset ℝ²)
    (bad : Finset (AffineSubspace ℝ ℝ²)) (K : ℕ)
    (hD : ∀ p ∈ T, (D p).card ≤ K)
    (hvis : ∀ a ∈ B, (visible a).card ≤ 4 * B.card)
    (hcover : ∀ L ∈ bad, ∃ p ∈ T, ∃ a ∈ D p, a ∈ B ∧
      ∃ q ∈ visible a, line[ℝ, p, q] = L) :
    bad.card ≤ T.card * (K * (4 * B.card)) := by
  let hits (p a : ℝ²) := (visible a).image (fun q => line[ℝ, p, q])
  let hitsAt (p : ℝ²) := ((D p).filter (fun a => a ∈ B)).biUnion (hits p)
  have hsub : bad ⊆ T.biUnion hitsAt := by
    intro L hL
    obtain ⟨p, hp, a, ha, haB, q, hq, heq⟩ := hcover L hL
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_biUnion.mpr
      ⟨a, Finset.mem_filter.mpr ⟨ha, haB⟩, Finset.mem_image.mpr ⟨q, hq, heq⟩⟩⟩
  apply (Finset.card_le_card hsub).trans
  apply Finset.card_biUnion_le_card_mul
  intro p hp
  calc
    (hitsAt p).card ≤ ((D p).filter (fun a => a ∈ B)).card * (4 * B.card) := by
      apply Finset.card_biUnion_le_card_mul
      intro a ha
      exact Finset.card_image_le.trans (hvis a (Finset.mem_filter.mp ha).2)
    _ ≤ K * (4 * B.card) := Nat.mul_le_mul_right _ <|
      (Finset.card_le_card (Finset.filter_subset _ _)).trans (hD p hp)

/-- Global coloring realizing prescribed injective role slots on at least a `1 / |I|^|I|` fraction. -/
lemma exists_anchor_roles {V L I : Type*} [Fintype V] [Fintype L] [Fintype I]
    [Nonempty I] (w : L → I ↪ V) :
    ∃ (c : V → I) (G : Finset L), (∀ l ∈ G, ∀ i, c (w l i) = i) ∧
      Fintype.card L ≤ Fintype.card I ^ Fintype.card I * G.card := by
  let Col := V → I
  let Good (c : Col) := {l : L // ∀ i, c (w l i) = i}
  let paint (l : L) (c : Col) : Col := fun v =>
    if h : ∃ i, w l i = v then Classical.choose h else c v
  have painted (l : L) (c : Col) (i : I) : paint l c (w l i) = i := by
    have h : ∃ j, w l j = w l i := ⟨i, rfl⟩
    change (if h' : ∃ j, w l j = w l i then Classical.choose h' else c (w l i)) = i
    rw [dif_pos h]
    exact (w l).injective (Classical.choose_spec h)
  let Code := (Σ c : Col, Good c) × (I → I)
  let encode : L × Col → Code := fun ⟨l, c⟩ =>
    (⟨paint l c, ⟨l, painted l c⟩⟩, fun i => c (w l i))
  have hinj : Function.Injective encode := by
    rintro ⟨l, c⟩ ⟨l', c'⟩ h
    have hl : l = l' := congrArg (fun z : Code => z.1.2.1) h
    subst l'
    have hp : paint l c = paint l c' := congrArg (fun z : Code => z.1.1) h
    have hv : (fun i => c (w l i)) = (fun i => c' (w l i)) :=
      congrArg (fun z : Code => z.2) h
    apply congrArg (Prod.mk l)
    funext v
    by_cases hmem : ∃ i, w l i = v
    · obtain ⟨i, rfl⟩ := hmem
      exact congrFun hv i
    · simpa [paint, hmem] using congrFun hp v
  have counted : Fintype.card L * Fintype.card Col ≤
      (∑ c : Col, Fintype.card (Good c)) * Fintype.card I ^ Fintype.card I := by
    simpa only [Code, Fintype.card_prod, Fintype.card_sigma,
      Fintype.card_fun] using Fintype.card_le_of_injective encode hinj
  have colors_nonempty : (Finset.univ : Finset Col).Nonempty :=
    ⟨fun _ => Classical.choice ‹Nonempty I›, Finset.mem_univ _⟩
  obtain ⟨c, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun c : Col => Fintype.card (Good c)) colors_nonempty
  have hsum : (∑ _d : Col, Fintype.card (Good _d)) ≤
      Fintype.card Col * Fintype.card (Good c) := calc
    _ ≤ ∑ _d : Col, Fintype.card (Good c) := Finset.sum_le_sum hmax
    _ = _ := by simp [Finset.sum_const]
  have all := counted.trans (Nat.mul_le_mul_right (Fintype.card I ^ Fintype.card I) hsum)
  have drop : Fintype.card Col * Fintype.card L ≤
      Fintype.card Col * (Fintype.card I ^ Fintype.card I * Fintype.card (Good c)) := by
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using all
  have hpos : 0 < Fintype.card Col :=
    Fintype.card_pos_iff.mpr ⟨fun _ => Classical.choice ‹Nonempty I›⟩
  refine ⟨c, Finset.univ.filter (fun l : L => ∀ i, c (w l i) = i),
    fun l hl => (Finset.mem_filter.mp hl).2, ?_⟩
  simpa only [Good, Fintype.card_subtype] using Nat.le_of_mul_le_mul_left drop hpos

lemma witness_injective {A : Finset ℝ²} {p : ℝ²} (hp : p ∉ A)
    {w : Fin 4 → ℝ²} (hwA : ∀ i, w i ∈ A)
    (h01 : w 0 ≠ w 1) (h23 : w 2 ≠ w 3)
    (hneq : line[ℝ, w 0, w 1] ≠ line[ℝ, w 2, w 3])
    (hp1 : p ∈ line[ℝ, w 0, w 1]) (hp2 : p ∈ line[ℝ, w 2, w 3]) :
    Function.Injective w := by
  have cross : ∀ i j : Fin 4, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) → w i ≠ w j := by
    intro i j hi hj heq
    have hmem1 : w i ∈ line[ℝ, w 0, w 1] := by
      rcases hi with rfl | rfl
      · exact left_mem_affineSpan_pair ℝ (w 0) (w 1)
      · exact right_mem_affineSpan_pair ℝ (w 0) (w 1)
    have hmem2 : w i ∈ line[ℝ, w 2, w 3] := by
      rw [heq]
      rcases hj with rfl | rfl
      · exact left_mem_affineSpan_pair ℝ (w 2) (w 3)
      · exact right_mem_affineSpan_pair ℝ (w 2) (w 3)
    have hpa : p ≠ w i := fun h => hp (h ▸ hwA i)
    have e1 := affineSpan_pair_eq_of_mem_of_mem_of_ne hp1 hmem1 hpa
    have e2 := affineSpan_pair_eq_of_mem_of_mem_of_ne hp2 hmem2 hpa
    exact hneq (e1.symm.trans e2)
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first
    | rfl
    | exact absurd hij h01
    | exact absurd hij h01.symm
    | exact absurd hij h23
    | exact absurd hij h23.symm
    | exact absurd hij (cross _ _ (by decide) (by decide))
    | exact absurd hij.symm (cross _ _ (by decide) (by decide))

lemma extract_clean_lines {S A : Finset ℝ²} (sub' : A ⊆ S) (cap' : NonCollinearFor 5 (S : Set ℝ²))
    (W : ℝ² → Fin 4 → ℝ²)
    (hW : ∀ p ∈ S \ A, (∀ i, W p i ∈ A) ∧ W p 0 ≠ W p 1 ∧ W p 2 ≠ W p 3 ∧
      line[ℝ, W p 0, W p 1] ≠ line[ℝ, W p 2, W p 3] ∧
      p ∈ line[ℝ, W p 0, W p 1] ∧ p ∈ line[ℝ, W p 2, W p 3]) :
    ∃ clean : Finset (AffineSubspace ℝ ℝ²),
      (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ 257 * (S.card * A.card) + clean.card ∧
      ∀ L ∈ clean, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ (∀ a ∈ A, a ∉ L) ∧
        ∀ p ∈ S \ A, ∀ q ∈ S \ A, p ≠ q → p ∈ L → q ∈ L →
          ∀ i j k, W p i ≠ W p j → W q k ∉ line[ℝ, W p i, W p j] := by
  let allFour := (four_lines_finite S).toFinset
  let meetA := allFour.filter (fun L => ∃ a ∈ A, a ∈ L)
  let noA := allFour \ meetA
  let bad := noA.filter (fun L => ∃ p ∈ S \ A, ∃ q ∈ S \ A, p ≠ q ∧ p ∈ L ∧ q ∈ L ∧
    ∃ i j k : Fin 4, W p i ≠ W p j ∧ W q k ∈ line[ℝ, W p i, W p j])
  let clean := noA \ bad
  have hmeet_le : meetA.card ≤ S.card * A.card := by
    have hm := anchor_meeting_lines_bound sub'
    change 3 * meetA.card ≤ A.card * S.card at hm
    rw [Nat.mul_comm A.card S.card] at hm
    omega
  let D_fn : ℝ² → Finset ℝ² := fun p =>
    ((Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun ij => W p ij.1 ≠ W p ij.2)).biUnion
      (fun ij => A.filter (fun a => a ∈ line[ℝ, W p ij.1, W p ij.2]))
  let visible : ℝ² → Finset ℝ² := fun a =>
    (S \ A).filter (fun q => ∃ k : Fin 4, W q k = a)
  have hD_card : ∀ p ∈ S, (D_fn p).card ≤ 64 := by
    intro p _
    calc (D_fn p).card
        ≤ ((Finset.univ : Finset (Fin 4 × Fin 4)).filter
            (fun ij => W p ij.1 ≠ W p ij.2)).card * 4 := by
          apply Finset.card_biUnion_le_card_mul
          intro ij _
          exact (Finset.card_le_card (Finset.filter_subset_filter _ sub')).trans
            (line_cap_four cap' (W p ij.1) (W p ij.2))
      _ ≤ 16 * 4 := by
          apply Nat.mul_le_mul_right 4
          exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
      _ = 64 := by norm_num
  have hvis_card : ∀ a ∈ A, (visible a).card ≤ 4 * A.card := by
    intro a _
    have hsub : visible a ⊆ A.biUnion (fun b => S.filter (fun q => q ∈ line[ℝ, a, b])) := by
      intro q hq
      obtain ⟨hqSA, k, hqk⟩ := Finset.mem_filter.mp hq
      have hWq := hW q hqSA
      have hqS := (Finset.mem_sdiff.mp hqSA).1
      fin_cases k
      · exact Finset.mem_biUnion.mpr ⟨W q 1, hWq.1 1,
          Finset.mem_filter.mpr ⟨hqS, by rw [← hqk]; exact hWq.2.2.2.2.1⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨W q 0, hWq.1 0,
          Finset.mem_filter.mpr ⟨hqS, by rw [← hqk, Set.pair_comm]; exact hWq.2.2.2.2.1⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨W q 3, hWq.1 3,
          Finset.mem_filter.mpr ⟨hqS, by rw [← hqk]; exact hWq.2.2.2.2.2⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨W q 2, hWq.1 2,
          Finset.mem_filter.mpr ⟨hqS, by rw [← hqk, Set.pair_comm]; exact hWq.2.2.2.2.2⟩⟩
    calc (visible a).card
        ≤ (A.biUnion (fun b => S.filter (fun q => q ∈ line[ℝ, a, b]))).card :=
          Finset.card_le_card hsub
      _ ≤ A.card * 4 := by
          apply Finset.card_biUnion_le_card_mul
          intro b _
          exact line_cap_four cap' a b
      _ = 4 * A.card := Nat.mul_comm _ _
  have hbad_cover : ∀ L ∈ bad, ∃ p ∈ S, ∃ a ∈ D_fn p, a ∈ A ∧
      ∃ q ∈ visible a, line[ℝ, p, q] = L := by
    intro L hL
    obtain ⟨hLnoA, p, hpSA, q, hqSA, hpq, hpL, hqL, i, j, k, hij, hmem⟩ :=
      Finset.mem_filter.mp hL
    have hL4 : L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      (four_lines_finite S).mem_toFinset.mp (Finset.mem_sdiff.mp hLnoA).1
    refine ⟨p, (Finset.mem_sdiff.mp hpSA).1, W q k, ?_, (hW q hqSA).1 k, q, ?_, ?_⟩
    · exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩,
        Finset.mem_filter.mpr ⟨(hW q hqSA).1 k, hmem⟩⟩
    · exact Finset.mem_filter.mpr ⟨hqSA, k, rfl⟩
    · exact line_through hL4 hpL hqL hpq
  have hbad_le : bad.card ≤ 256 * (S.card * A.card) := by
    have hb := forbidden_lines_le S A D_fn visible bad 64 hD_card hvis_card hbad_cover
    linarith
  have h1 : allFour.card = meetA.card + noA.card := by
    have hsub1 : meetA ⊆ allFour := Finset.filter_subset _ _
    rw [← Finset.card_sdiff_add_card_eq_card hsub1]
    exact Nat.add_comm _ _
  have h2 : noA.card = bad.card + clean.card := by
    have hsub2 : bad ⊆ noA := Finset.filter_subset _ _
    rw [← Finset.card_sdiff_add_card_eq_card hsub2]
    exact Nat.add_comm _ _
  refine ⟨clean, ?_, ?_⟩
  · rw [Set.ncard_eq_toFinset_card _ (four_lines_finite S)]
    change allFour.card ≤ _
    omega
  · intro L hL
    have hLnoA := (Finset.mem_sdiff.mp hL).1
    have hLall := (Finset.mem_sdiff.mp hLnoA).1
    refine ⟨(four_lines_finite S).mem_toFinset.mp hLall, ?_, ?_⟩
    · intro a ha haL
      exact (Finset.mem_sdiff.mp hLnoA).2 (Finset.mem_filter.mpr ⟨hLall, a, ha, haL⟩)
    · intro p hp q hq hpq hpL hqL i j k hij hmem
      exact (Finset.mem_sdiff.mp hL).2
        (Finset.mem_filter.mpr ⟨hLnoA, p, hp, q, hq, hpq, hpL, hqL, i, j, k, hij, hmem⟩)

lemma role_coloring_bridge {S A : Finset ℝ²} {W : ℝ² → Fin 4 → ℝ²}
    (hW : ∀ p ∈ S \ A, (∀ i, W p i ∈ A) ∧ W p 0 ≠ W p 1 ∧ W p 2 ≠ W p 3 ∧
      line[ℝ, W p 0, W p 1] ≠ line[ℝ, W p 2, W p 3] ∧
      p ∈ line[ℝ, W p 0, W p 1] ∧ p ∈ line[ℝ, W p 2, W p 3])
    {clean : Finset (AffineSubspace ℝ ℝ²)}
    (hclean : ∀ L ∈ clean, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ (∀ a ∈ A, a ∉ L) ∧
      ∀ p ∈ S \ A, ∀ q ∈ S \ A, p ≠ q → p ∈ L → q ∈ L →
        ∀ i j k, W p i ≠ W p j → W q k ∉ line[ℝ, W p i, W p j]) :
    ∃ (c : ℝ² → Fin 16) (L4 : Finset (AffineSubspace ℝ ℝ²)),
      clean.card ≤ 16 ^ 16 * L4.card ∧
      ∀ L ∈ L4, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ (∀ a ∈ A, a ∉ L) ∧
        (∀ p ∈ S \ A, ∀ q ∈ S \ A, p ≠ q → p ∈ L → q ∈ L →
          ∀ i j k, W p i ≠ W p j → W q k ∉ line[ℝ, W p i, W p j]) ∧
        ∃ p : Fin 4 → ℝ², Function.Injective p ∧
          (∀ i, p i ∈ S \ A ∧ p i ∈ L) ∧
          ∀ i j, c (W (p i) j) = ⟨4 * i.1 + j.1, by omega⟩ := by
  have hclean_pts : ∀ L ∈ clean, ((S \ A).filter (fun p => p ∈ L)).card = 4 := by
    intro L hL
    have heq : (S \ A).filter (fun p => p ∈ L) = S.filter (fun p => p ∈ L) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      exact ⟨fun ⟨⟨hpS, _⟩, hpL⟩ => ⟨hpS, hpL⟩,
        fun ⟨hpS, hpL⟩ => ⟨⟨hpS, fun hpA => (hclean L hL).2.1 p hpA hpL⟩, hpL⟩⟩
    rw [heq]
    exact four_points (hclean L hL).1
  let pOf : ↥clean → Fin 4 → ℝ² := fun l i =>
    (((S \ A).filter (fun p => p ∈ l.1)).equivFinOfCardEq (hclean_pts l.1 l.2)).symm i
  have hpOf_inj : ∀ l : ↥clean, Function.Injective (pOf l) := fun l =>
    Subtype.coe_injective.comp
      (((S \ A).filter (fun p => p ∈ l.1)).equivFinOfCardEq (hclean_pts l.1 l.2)).symm.injective
  have hpOf_mem : ∀ l : ↥clean, ∀ i : Fin 4, pOf l i ∈ S \ A ∧ pOf l i ∈ l.1 := fun l i =>
    Finset.mem_filter.mp
      ((((S \ A).filter (fun p => p ∈ l.1)).equivFinOfCardEq (hclean_pts l.1 l.2)).symm i |>.2)
  let w : ↥clean → Fin 16 ↪ ↥A := fun l =>
    ⟨fun m => ⟨W (pOf l ⟨m.1 / 4, by omega⟩) ⟨m.1 % 4, by omega⟩,
      (hW _ (hpOf_mem l _).1).1 _⟩, by
      intro m₁ m₂ hm
      have hval : W (pOf l ⟨m₁.1 / 4, by omega⟩) ⟨m₁.1 % 4, by omega⟩ =
          W (pOf l ⟨m₂.1 / 4, by omega⟩) ⟨m₂.1 % 4, by omega⟩ :=
        congrArg Subtype.val hm
      have hi_eq : (⟨m₁.1 / 4, by omega⟩ : Fin 4) = ⟨m₂.1 / 4, by omega⟩ := by
        by_contra hne
        have hpne : pOf l ⟨m₁.1 / 4, by omega⟩ ≠ pOf l ⟨m₂.1 / 4, by omega⟩ :=
          fun h => hne (hpOf_inj l h)
        have hWp := hW _ (hpOf_mem l ⟨m₁.1 / 4, by omega⟩).1
        have hnobad := (hclean l.1 l.2).2.2 (pOf l ⟨m₁.1 / 4, by omega⟩) (hpOf_mem l _).1
          (pOf l ⟨m₂.1 / 4, by omega⟩) (hpOf_mem l _).1 hpne
          (hpOf_mem l _).2 (hpOf_mem l _).2
        have hmod : m₁.1 % 4 = 0 ∨ m₁.1 % 4 = 1 ∨ m₁.1 % 4 = 2 ∨ m₁.1 % 4 = 3 := by omega
        rcases hmod with h0 | h1 | h2 | h3
        · have hf : (⟨m₁.1 % 4, by omega⟩ : Fin 4) = 0 := Fin.ext h0
          rw [hf] at hval
          exact hnobad 0 1 ⟨m₂.1 % 4, by omega⟩ hWp.2.1
            (by rw [← hval]; exact left_mem_affineSpan_pair ℝ _ _)
        · have hf : (⟨m₁.1 % 4, by omega⟩ : Fin 4) = 1 := Fin.ext h1
          rw [hf] at hval
          exact hnobad 0 1 ⟨m₂.1 % 4, by omega⟩ hWp.2.1
            (by rw [← hval]; exact right_mem_affineSpan_pair ℝ _ _)
        · have hf : (⟨m₁.1 % 4, by omega⟩ : Fin 4) = 2 := Fin.ext h2
          rw [hf] at hval
          exact hnobad 2 3 ⟨m₂.1 % 4, by omega⟩ hWp.2.2.1
            (by rw [← hval]; exact left_mem_affineSpan_pair ℝ _ _)
        · have hf : (⟨m₁.1 % 4, by omega⟩ : Fin 4) = 3 := Fin.ext h3
          rw [hf] at hval
          exact hnobad 2 3 ⟨m₂.1 % 4, by omega⟩ hWp.2.2.1
            (by rw [← hval]; exact right_mem_affineSpan_pair ℝ _ _)
      rw [hi_eq] at hval
      have hWp₂ := hW _ (hpOf_mem l ⟨m₂.1 / 4, by omega⟩).1
      have hinjW := witness_injective (Finset.mem_sdiff.mp (hpOf_mem l ⟨m₂.1 / 4, by omega⟩).1).2
        hWp₂.1 hWp₂.2.1 hWp₂.2.2.1 hWp₂.2.2.2.1 hWp₂.2.2.2.2.1 hWp₂.2.2.2.2.2
      have hj_eq := hinjW hval
      have hd : m₁.1 / 4 = m₂.1 / 4 := congrArg Fin.val hi_eq
      have hm' : m₁.1 % 4 = m₂.1 % 4 := congrArg Fin.val hj_eq
      exact Fin.ext (by omega)⟩
  obtain ⟨c₀, G, hG, hc₀⟩ := exists_anchor_roles w
  let c : ℝ² → Fin 16 := fun x => if hx : x ∈ A then c₀ ⟨x, hx⟩ else 0
  let L4 : Finset (AffineSubspace ℝ ℝ²) :=
    clean.filter (fun L => ∃ p : Fin 4 → ℝ², Function.Injective p ∧
      (∀ i, p i ∈ S \ A ∧ p i ∈ L) ∧
      ∀ i j : Fin 4, c (W (p i) j) = ⟨4 * i.1 + j.1, by omega⟩)
  refine ⟨c, L4, ?_, ?_⟩
  · have hM_eq : Fintype.card (Fin 16) ^ Fintype.card (Fin 16) = 16 ^ 16 := by
      rw [Fintype.card_fin]
    rw [Fintype.card_coe, hM_eq] at hc₀
    have hsub_G : G.image (fun l : ↥clean => l.1) ⊆ L4 := by
      intro L hL
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hL
      refine Finset.mem_filter.mpr ⟨l.2, pOf l, hpOf_inj l, hpOf_mem l, ?_⟩
      intro i j
      let m : Fin 16 := ⟨4 * i.1 + j.1, by omega⟩
      have hm := hG l hl m
      have hi : (⟨m.1 / 4, by omega⟩ : Fin 4) = i := Fin.ext (by dsimp [m]; omega)
      have hj : (⟨m.1 % 4, by omega⟩ : Fin 4) = j := Fin.ext (by dsimp [m]; omega)
      have hA_mem : W (pOf l i) j ∈ A := (hW _ (hpOf_mem l i).1).1 j
      dsimp only [c]
      rw [dif_pos hA_mem]
      have hw_eq : w l m = ⟨W (pOf l i) j, hA_mem⟩ := by
        apply Subtype.ext
        change W (pOf l ⟨m.1 / 4, _⟩) ⟨m.1 % 4, _⟩ = W (pOf l i) j
        rw [hi, hj]
      rw [← hw_eq]
      exact hm
    have hcard_G : G.card ≤ L4.card := by
      rw [← Finset.card_image_of_injective G Subtype.coe_injective]
      exact Finset.card_le_card hsub_G
    exact hc₀.trans (Nat.mul_le_mul_left (16 ^ 16) hcard_G)
  · intro L hL
    obtain ⟨hcL, hrest⟩ := Finset.mem_filter.mp hL
    have h := hclean L hcL
    exact ⟨h.1, h.2.1, h.2.2, hrest⟩

lemma final_arithmetic {D M s nS nA nT t4T t4S cleanc l4c : ℕ}
    (hS_pos : 0 < nS)
    (small : nA ^ 2 ≤ 3 * nS) (upper : nS ≤ D * nT)
    (hbig : (2 * 257 * D ^ 2 * s) ^ 2 * 3 < nS)
    (hall_le : t4S ≤ 257 * (nS * nA) + cleanc)
    (hclean_le : cleanc ≤ M * l4c)
    (strict : (2 * M * D ^ 2 * s) * l4c < nS ^ 2)
    (keep : t4T ≤ t4S) :
    s * t4T < nT ^ 2 := by
  have hclean_strict : 2 * D ^ 2 * s * cleanc < nS ^ 2 := by
    have hmul := Nat.mul_le_mul_left (2 * D ^ 2 * s) hclean_le
    have heq : 2 * D ^ 2 * s * (M * l4c) = (2 * M * D ^ 2 * s) * l4c := by ring
    omega
  have h257_strict : 2 * D ^ 2 * s * (257 * (nS * nA)) < nS ^ 2 := by
    have hS3 : 0 < nS ^ 3 := Nat.pow_pos hS_pos
    have hsq : (2 * D ^ 2 * s * (257 * (nS * nA))) ^ 2 < (nS ^ 2) ^ 2 := by
      calc (2 * D ^ 2 * s * (257 * (nS * nA))) ^ 2
          = (2 * 257 * D ^ 2 * s) ^ 2 * nS ^ 2 * nA ^ 2 := by ring
        _ ≤ (2 * 257 * D ^ 2 * s) ^ 2 * nS ^ 2 * (3 * nS) :=
            Nat.mul_le_mul_left _ small
        _ = ((2 * 257 * D ^ 2 * s) ^ 2 * 3) * nS ^ 3 := by ring
        _ < nS * nS ^ 3 := Nat.mul_lt_mul_of_pos_right hbig hS3
        _ = (nS ^ 2) ^ 2 := by ring
    nlinarith only [hsq]
  have hall_strict : D ^ 2 * s * t4S < nS ^ 2 := by
    have hmul : 2 * D ^ 2 * s * t4S ≤
        2 * D ^ 2 * s * (257 * (nS * nA)) + 2 * D ^ 2 * s * cleanc := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ hall_le
    have hmul2 : 2 * (D ^ 2 * s * t4S) = 2 * D ^ 2 * s * t4S := by ring
    omega
  by_contra! bad_contra
  have hle := Nat.mul_le_mul_left (D ^ 2 * s) keep
  have sq : nS ^ 2 ≤ D ^ 2 * nT ^ 2 := by
    simpa only [mul_pow] using Nat.pow_le_pow_left upper 2
  have scaled : D ^ 2 * nT ^ 2 ≤ (D ^ 2 * s) * t4T := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (D ^ 2) bad_contra
  exact hall_strict.not_ge (sq.trans (scaled.trans hle))

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3.H2 := by
  intro pad sparse s C hs
  let D := 1 + 15 * C
  let s' := 2 * (16 ^ 16) * D ^ 2 * s
  have hs' : 0 < s' := by dsimp [s', D]; positivity
  obtain ⟨N₂, bound⟩ := sparse s' hs'
  refine ⟨max 1 (max N₂ ((2 * 257 * D ^ 2 * s) ^ 2 * 3 + 1)), ?_⟩
  intro T B hN cap sub cheap gen
  have hTpos : 0 < T.card := by omega
  obtain ⟨S, A, cap', sub', gen', hA, hS, keep⟩ := pad T B hTpos cap sub gen
  have size := padding_bounds cheap
  have small : A.card ^ 2 ≤ 3 * S.card := by rw [hA, hS]; exact size.1
  have upper : S.card ≤ D * T.card := by rw [hS]; exact size.2
  have hTS_le : T.card ≤ S.card := by rw [hS]; omega
  have hN₂ : N₂ ≤ S.card := (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN).trans hTS_le
  have hbig : (2 * 257 * D ^ 2 * s) ^ 2 * 3 < S.card := by
    have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
    omega
  have hexW : ∀ p ∈ S \ A, ∃ w : Fin 4 → ℝ², (∀ i, w i ∈ A) ∧ w 0 ≠ w 1 ∧ w 2 ≠ w 3 ∧
      line[ℝ, w 0, w 1] ≠ line[ℝ, w 2, w 3] ∧
      p ∈ line[ℝ, w 0, w 1] ∧ p ∈ line[ℝ, w 2, w 3] := by
    intro p hp
    rcases (gen' p (Finset.mem_sdiff.mp hp).1).resolve_left (Finset.mem_sdiff.mp hp).2 with
      ⟨a, haA, b, hbA, c, hcA, d, hdA, hab, hcd, hline, hp1, hp2⟩
    refine ⟨![a, b, c, d], fun i => by fin_cases i <;> assumption, hab, hcd, hline, hp1, hp2⟩
  let W : ℝ² → Fin 4 → ℝ² := fun p =>
    if hp : p ∈ S \ A then (hexW p hp).choose else fun _ => 0
  have hW : ∀ p ∈ S \ A, (∀ i, W p i ∈ A) ∧ W p 0 ≠ W p 1 ∧ W p 2 ≠ W p 3 ∧
      line[ℝ, W p 0, W p 1] ≠ line[ℝ, W p 2, W p 3] ∧
      p ∈ line[ℝ, W p 0, W p 1] ∧ p ∈ line[ℝ, W p 2, W p 3] := by
    intro p hp
    have h := (hexW p hp).choose_spec
    have hWeq : W p = (hexW p hp).choose := by dsimp only [W]; rw [dif_pos hp]
    simpa only [hWeq] using h
  obtain ⟨clean, hall_le, hclean⟩ := extract_clean_lines sub' cap' W hW
  obtain ⟨c, L4, hclean_le_L4, hL4_spec⟩ := role_coloring_bridge hW hclean
  have strict := bound S A hN₂ cap' sub' small W hW c L4 hL4_spec
  have hS_pos : 0 < S.card := by omega
  exact final_arithmetic (M := 16 ^ 16) hS_pos small upper hbig hall_le hclean_le_L4 strict keep

end OMA.R_Erdos101_erdos_101_R3_H2_R8
