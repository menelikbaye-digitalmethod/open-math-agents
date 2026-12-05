import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1

/-!
# Anchor-disjoint extraction and reciprocal affine co-weight lifting

We reduce `Erdos101.erdos_101.R2.H1.R1.H1` via anchor-generated sixteen-anchor-disjoint
reduction combined with reciprocal affine-linear co-weight lifting, completely independent
of `.R1` (two gain-graph cycle conditions) and `.R2` (tripartite extraction + explicit
`(h, s)` scalar equations).

Unconditionally proved below:
1. Anchor-meeting (`≤ |B| * |W|`) and shared-anchor (`≤ 4 * |B|^3`) elimination on any
   anchor-generated subset `(W, B)` (`|B|^2 ≤ C |W|`): all but `O_C(|W|^{3/2})` four-point
   lines of `W` avoid `B` and have four points whose sixteen generating anchors in `B`
   are pairwise distinct.
2. Subset monotonicity of four-point lines under `NonCollinearFor 5`
   (`four_lines_mono_of_nonCollinearFive`): every four-point line of `W ⊆ S` remains a
   four-point line of `S`.
3. Reciprocal affine co-weight lifting (`homogeneous_of_reciprocal_weight`): replacing
   `(h, s)` by the reciprocal co-weight `u = h⁻¹` eliminates the center ratio function `s`
   entirely. Whenever `u : ℝ² → ℝˣ` is affine-linear along every collinear triple
   `z = (1 - t) x + t y` of `T` (`u z = (1 - t) u x + t u y`) and satisfies cross-pair
   center-ratio constancy (`e₁.1 = e₂.1 → t₁ u(y₁) u(z₂) = t₂ u(y₂) u(z₁)`), we construct
   `h := u⁻¹` and `s : ℝ² → ℝˣ`, prove `s x ≠ 1` on `S`, and verify the homogeneous
   relation `X(z) = (1 - s(x)) • X(x) + s(x) • X(y)` in `ℝ × ℝ²`.

This splits `Erdos101.erdos_101.R2.H1.R1.H1` cleanly into:
- `H1`: anchor-generated dense subset extraction (preserving four-point-line density).
- `H2`: reciprocal affine co-weight extraction on sixteen-anchor-disjoint four-point lines.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

/-- Extracting a positive-fraction anchor-generated subset retaining quadratically many
four-point lines from any dense four-point-line planar configuration. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ C N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      δ * (S.card : ℝ)^2 ≤ (linesWithPointsFor 4 (S : Set ℝ²)).ncard →
      ∃ W B : Finset ℝ², W ⊆ S ∧ B ⊆ W ∧
        η * (S.card : ℝ) ≤ W.card ∧ (B.card : ℝ)^2 ≤ (C : ℝ) * W.card ∧
        η * (W.card : ℝ)^2 ≤ (linesWithPointsFor 4 (W : Set ℝ²)).ncard ∧
        ∀ p ∈ W, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
          a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
          p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]

/-- On a dense family of sixteen-anchor-disjoint four-point lines, extract a dense
line-injective `ExplicitDisjoint` family of collinear triples with an affine-linear
reciprocal co-weight `u` satisfying cross-pair center-ratio constancy (eliminating `s`). -/
def H2 : Prop :=
  ∀ C : ℕ, ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ,
    ∀ W B : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
      B ⊆ W → (B.card : ℝ)^2 ≤ (C : ℝ) * W.card →
      ∀ A : Finset (AffineSubspace ℝ ℝ²), η * (W.card : ℝ)^2 ≤ A.card →
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧ (∀ q ∈ B, q ∉ L) ∧
          ∃ p₁ ∈ W \ B, ∃ p₂ ∈ W \ B, ∃ p₃ ∈ W \ B, ∃ p₄ ∈ W \ B,
            ({p₁, p₂, p₃, p₄} : Finset ℝ²).card = 4 ∧
            p₁ ∈ L ∧ p₂ ∈ L ∧ p₃ ∈ L ∧ p₄ ∈ L ∧
            ∃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ a₄ b₄ c₄ d₄ : ℝ²,
              ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄} : Finset ℝ²) ⊆ B ∧
              ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄} : Finset ℝ²).card = 16 ∧
              line[ℝ, a₁, b₁] ≠ line[ℝ, c₁, d₁] ∧ p₁ ∈ line[ℝ, a₁, b₁] ∧ p₁ ∈ line[ℝ, c₁, d₁] ∧
              line[ℝ, a₂, b₂] ≠ line[ℝ, c₂, d₂] ∧ p₂ ∈ line[ℝ, a₂, b₂] ∧ p₂ ∈ line[ℝ, c₂, d₂] ∧
              line[ℝ, a₃, b₃] ≠ line[ℝ, c₃, d₃] ∧ p₃ ∈ line[ℝ, a₃, b₃] ∧ p₃ ∈ line[ℝ, c₃, d₃] ∧
              line[ℝ, a₄, b₄] ≠ line[ℝ, c₄, d₄] ∧ p₄ ∈ line[ℝ, a₄, b₄] ∧ p₄ ∈ line[ℝ, c₄, d₄]) →
        ∃ T : Finset (W × W × W), ExplicitDisjoint T ∧ ρ * (W.card : ℝ)^2 ≤ T.card ∧
          (T : Set (W × W × W)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
          (∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
            line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ A) ∧
          ∃ u : ℝ² → ℝˣ, ∃ t : (W × W × W) → ℝ,
            (∀ e ∈ T, (e.2.2 : ℝ²) = (1 - t e) • (e.1 : ℝ²) + (t e) • (e.2.1 : ℝ²) ∧
              (u (e.2.2 : ℝ²) : ℝ) = (1 - t e) * (u (e.1 : ℝ²) : ℝ) + (t e) * (u (e.2.1 : ℝ²) : ℝ)) ∧
            (∀ e₁ ∈ T, ∀ e₂ ∈ T, e₁.1 = e₂.1 →
              t e₁ * (u (e₁.2.1 : ℝ²) : ℝ) * (u (e₂.2.2 : ℝ²) : ℝ) =
                t e₂ * (u (e₂.2.1 : ℝ²) : ℝ) * (u (e₁.2.2 : ℝ²) : ℝ))

lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p; simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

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
    have h4 : (S.filter (fun q => q ∈ L)).card = 4 := four_points (hA L hLA)
    have hmem : p ∈ S.filter (fun q => q ∈ L) := Finset.mem_filter.mpr ⟨hp, hpL⟩
    change ((S.filter (fun q => q ∈ L)).erase p).card = 3
    rw [Finset.card_erase_of_mem hmem, h4]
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

lemma collinear_line_pair (x y : ℝ²) : Collinear ℝ (line[ℝ, x, y] : Set ℝ²) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨x, x -ᵥ y, fun p hpL => ?_⟩
  have hv' : p -ᵥ x ∈ Submodule.span ℝ ({x -ᵥ y} : Set ℝ²) := by
    simpa only [vectorSpan_pair] using
      vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan hpL (left_mem_affineSpan_pair ℝ x y)
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hv'
  exact ⟨r, by rw [hr, vsub_vadd]⟩

/-- Under NonCollinearFor 5 S, every four-point line of W ⊆ S is also a four-point line of S. -/
lemma four_lines_mono_of_nonCollinearFive {S W : Finset ℝ²} (hWS : W ⊆ S)
    (hcap : NonCollinearFor 5 (S : Set ℝ²)) {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (W : Set ℝ²)) :
    L ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
  obtain ⟨⟨a, ha, b, hb, hab, rfl⟩, hcard⟩ := hL
  refine ⟨⟨a, hWS ha, b, hWS hb, hab, rfl⟩, ?_⟩
  have hfinS : ((line[ℝ, a, b] : Set ℝ²) ∩ S).Finite := S.finite_toSet.subset Set.inter_subset_right
  have hge4 : 4 ≤ ((line[ℝ, a, b] : Set ℝ²) ∩ S).ncard := by
    rw [← hcard]
    exact Set.ncard_le_ncard (Set.inter_subset_inter_right _ (Finset.coe_subset.mpr hWS)) hfinS
  have hle4 : ((line[ℝ, a, b] : Set ℝ²) ∩ S).ncard ≤ 4 := by
    by_contra! hgt
    obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq
      (show 5 ≤ (S.filter (fun p => p ∈ line[ℝ, a, b])).card by
        have heq : ((S.filter (fun p => p ∈ line[ℝ, a, b]) : Finset ℝ²) : Set ℝ²) =
            (line[ℝ, a, b] : Set ℝ²) ∩ S := by ext p; simp [and_comm]
        rw [← Set.ncard_coe_finset, heq]
        omega)
    exact hcap (U : Set ℝ²) (Finset.coe_subset.mpr (hUsub.trans (Finset.filter_subset ..)))
      U.finite_toSet (by simpa using hUcard)
      (Collinear.subset (fun p hp => (Finset.mem_filter.mp (hUsub hp)).2) (collinear_line_pair a b))
  omega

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
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq h5
  have hUW : (U : Set ℝ²) ⊆ (W : Set ℝ²) := by
    intro p hp
    have hp' := hUsub hp
    simp only [Finset.mem_insert] at hp'
    rcases hp' with hpx | hpy | hpK
    · rw [hpx]; exact hBW hx
    · rw [hpy]; exact hBW hy
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hpK).1).1
  have hUcol : Collinear ℝ (U : Set ℝ²) := by
    refine Collinear.subset (s₂ := (line[ℝ, x, y] : Set ℝ²)) ?_ (collinear_line_pair x y)
    intro p hp
    have hp' := hUsub hp
    simp only [Finset.mem_insert] at hp'
    rcases hp' with hpx | hpy | hpK
    · rw [hpx]; exact left_mem_affineSpan_pair ℝ x y
    · rw [hpy]; exact right_mem_affineSpan_pair ℝ x y
    · exact (Finset.mem_filter.mp hpK).2
  exact hcap (U : Set ℝ²) hUW U.finite_toSet (by simpa using hUcard) hUcol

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

lemma anchor_meeting_bound_four {W B : Finset ℝ²} (hBW : B ⊆ W)
    {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (W : Set ℝ²)) :
    (A.filter (fun L => ∃ q ∈ B, q ∈ L)).card ≤ B.card * W.card := by
  have hsub : A.filter (fun L => ∃ q ∈ B, q ∈ L) ⊆ B.biUnion (fun q => A.filter (fun L => q ∈ L)) := by
    intro L hL
    obtain ⟨hLA, q, hqB, hqL⟩ := Finset.mem_filter.mp hL
    exact Finset.mem_biUnion.mpr ⟨q, hqB, Finset.mem_filter.mpr ⟨hLA, hqL⟩⟩
  calc
    _ ≤ (B.biUnion (fun q => A.filter (fun L => q ∈ L))).card := Finset.card_le_card hsub
    _ ≤ ∑ q ∈ B, (A.filter (fun L => q ∈ L)).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ B, W.card := Finset.sum_le_sum fun q hq => by
      have hp := pencil_bound hA (hBW hq)
      omega
    _ = B.card * W.card := by simp

lemma shared_anchor_bound_four {W B : Finset ℝ²} (hBW : B ⊆ W)
    (hcap : NonCollinearFor 5 (W : Set ℝ²))
    (anc : ℝ² → ℝ² × ℝ² × ℝ² × ℝ²)
    (hanc : ∀ p ∈ W \ B,
      (anc p).1 ∈ B ∧ (anc p).2.1 ∈ B ∧ (anc p).2.2.1 ∈ B ∧ (anc p).2.2.2 ∈ B ∧
      (anc p).1 ≠ (anc p).2.1 ∧ (anc p).2.2.1 ≠ (anc p).2.2.2 ∧
      p ∈ line[ℝ, (anc p).1, (anc p).2.1] ∧ p ∈ line[ℝ, (anc p).2.2.1, (anc p).2.2.2])
    {A₁ : Finset (AffineSubspace ℝ ℝ²)}
    (hA₁ : ∀ L ∈ A₁, L ∈ linesWithPointsFor 4 (W : Set ℝ²)) :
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
      _ ≤ 2 * B.card := Nat.mul_le_mul_left 2 Finset.card_erase_le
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
    · exact line_through (hA₁ L hLA₁) hpL hqL hpq
  calc
    Bad.card ≤ (B.biUnion (fun x => (N x ×ˢ N x).image (fun pq => line[ℝ, pq.1, pq.2]))).card :=
      Finset.card_le_card hBad_sub
    _ ≤ ∑ x ∈ B, ((N x ×ˢ N x).image (fun pq => line[ℝ, pq.1, pq.2])).card := Finset.card_biUnion_le
    _ ≤ ∑ x ∈ B, (N x ×ˢ N x).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ = ∑ x ∈ B, (N x).card * (N x).card := Finset.sum_congr rfl fun _ _ => Finset.card_product _ _
    _ ≤ ∑ _x ∈ B, (2 * B.card) * (2 * B.card) := Finset.sum_le_sum fun x hx =>
      Nat.mul_le_mul (hN_card x hx) (hN_card x hx)
    _ = 4 * B.card ^ 3 := by simp; ring

lemma exists_four_distinct {s : Finset ℝ²} (hs : s.card = 4) :
    ∃ p₁ ∈ s, ∃ p₂ ∈ s, ∃ p₃ ∈ s, ∃ p₄ ∈ s,
      ({p₁, p₂, p₃, p₄} : Finset ℝ²).card = 4 ∧
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₁ ≠ p₄ ∧ p₂ ≠ p₃ ∧ p₂ ≠ p₄ ∧ p₃ ≠ p₄ := by
  obtain ⟨p₁, hp₁⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have h2 : (s.erase p₁).card = 3 := by rw [Finset.card_erase_of_mem hp₁]; omega
  obtain ⟨p₂, hp₂⟩ := Finset.card_pos.mp (by omega : 0 < (s.erase p₁).card)
  have h3 : ((s.erase p₁).erase p₂).card = 2 := by rw [Finset.card_erase_of_mem hp₂]; omega
  obtain ⟨p₃, hp₃⟩ := Finset.card_pos.mp (by omega : 0 < ((s.erase p₁).erase p₂).card)
  have h4 : (((s.erase p₁).erase p₂).erase p₃).card = 1 := by rw [Finset.card_erase_of_mem hp₃]; omega
  obtain ⟨p₄, hp₄⟩ := Finset.card_pos.mp (by omega : 0 < (((s.erase p₁).erase p₂).erase p₃).card)
  obtain ⟨h21, hp₂s⟩ := Finset.mem_erase.mp hp₂
  obtain ⟨h32, hp₃'⟩ := Finset.mem_erase.mp hp₃
  obtain ⟨h31, hp₃s⟩ := Finset.mem_erase.mp hp₃'
  obtain ⟨h43, hp₄'⟩ := Finset.mem_erase.mp hp₄
  obtain ⟨h42, hp₄''⟩ := Finset.mem_erase.mp hp₄'
  obtain ⟨h41, hp₄s⟩ := Finset.mem_erase.mp hp₄''
  refine ⟨p₁, hp₁, p₂, hp₂s, p₃, hp₃s, p₄, hp₄s, ?_,
    h21.symm, h31.symm, h41.symm, h32.symm, h42.symm, h43.symm⟩
  rw [Finset.card_insert_of_notMem (by simp [h21.symm, h31.symm, h41.symm]),
    Finset.card_insert_of_notMem (by simp [h32.symm, h42.symm]),
    Finset.card_insert_of_notMem (by simp [h43.symm]),
    Finset.card_singleton]

lemma card_sixteen_union {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ a₄ b₄ c₄ d₄ : ℝ²}
    (h1 : ({a₁, b₁, c₁, d₁} : Finset ℝ²).card = 4)
    (h2 : ({a₂, b₂, c₂, d₂} : Finset ℝ²).card = 4)
    (h3 : ({a₃, b₃, c₃, d₃} : Finset ℝ²).card = 4)
    (h4 : ({a₄, b₄, c₄, d₄} : Finset ℝ²).card = 4)
    (hd12 : Disjoint ({a₁, b₁, c₁, d₁} : Finset ℝ²) ({a₂, b₂, c₂, d₂} : Finset ℝ²))
    (hd13 : Disjoint ({a₁, b₁, c₁, d₁} : Finset ℝ²) ({a₃, b₃, c₃, d₃} : Finset ℝ²))
    (hd14 : Disjoint ({a₁, b₁, c₁, d₁} : Finset ℝ²) ({a₄, b₄, c₄, d₄} : Finset ℝ²))
    (hd23 : Disjoint ({a₂, b₂, c₂, d₂} : Finset ℝ²) ({a₃, b₃, c₃, d₃} : Finset ℝ²))
    (hd24 : Disjoint ({a₂, b₂, c₂, d₂} : Finset ℝ²) ({a₄, b₄, c₄, d₄} : Finset ℝ²))
    (hd34 : Disjoint ({a₃, b₃, c₃, d₃} : Finset ℝ²) ({a₄, b₄, c₄, d₄} : Finset ℝ²)) :
    ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄} : Finset ℝ²).card = 16 := by
  let s1 : Finset ℝ² := {a₁, b₁, c₁, d₁}
  let s2 : Finset ℝ² := {a₂, b₂, c₂, d₂}
  let s3 : Finset ℝ² := {a₃, b₃, c₃, d₃}
  let s4 : Finset ℝ² := {a₄, b₄, c₄, d₄}
  have heq : ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄} : Finset ℝ²) =
      ((s1 ∪ s2) ∪ s3) ∪ s4 := by
    ext x
    simp only [s1, s2, s3, s4, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc]
  have hd12_3 : Disjoint (s1 ∪ s2) s3 := Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩
  have hd123_4 : Disjoint ((s1 ∪ s2) ∪ s3) s4 :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd14, hd24⟩, hd34⟩
  rw [heq, Finset.card_union_of_disjoint hd123_4, Finset.card_union_of_disjoint hd12_3,
    Finset.card_union_of_disjoint hd12, h1, h2, h3, h4]

lemma le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra! hlt
  have : b ^ 2 < a ^ 2 := by nlinarith
  linarith

/-- Reciprocal affine co-weight lifting: constructs `h := u⁻¹` and `s : ℝ² → ℝˣ` with
`s x ≠ 1` on `S`, verifying the homogeneous relation `X(z) = (1 - s(x)) • X(x) + s(x) • X(y)`. -/
lemma homogeneous_of_reciprocal_weight {S : Finset ℝ²} {T : Finset (S × S × S)}
    (hdist : ∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2)
    (u : ℝ² → ℝˣ) (t : (S × S × S) → ℝ)
    (haff : ∀ e ∈ T, (e.2.2 : ℝ²) = (1 - t e) • (e.1 : ℝ²) + (t e) • (e.2.1 : ℝ²) ∧
      (u (e.2.2 : ℝ²) : ℝ) = (1 - t e) * (u (e.1 : ℝ²) : ℝ) + (t e) * (u (e.2.1 : ℝ²) : ℝ))
    (hconst : ∀ e₁ ∈ T, ∀ e₂ ∈ T, e₁.1 = e₂.1 →
      t e₁ * (u (e₁.2.1 : ℝ²) : ℝ) * (u (e₂.2.2 : ℝ²) : ℝ) =
        t e₂ * (u (e₂.2.1 : ℝ²) : ℝ) * (u (e₁.2.2 : ℝ²) : ℝ)) :
    ∃ h s : ℝ² → ℝˣ, (∀ x ∈ S, s x ≠ 1) ∧
      let X (x : S) : ℝ × ℝ² := ((h x : ℝ), (h x : ℝ) • (x : ℝ²))
      ∀ e ∈ T, X e.2.2 = (1 - (s e.1 : ℝ)) • X e.1 + (s e.1 : ℝ) • X e.2.1 := by
  let ratio (e : S × S × S) : ℝ := t e * (u (e.2.1 : ℝ²) : ℝ) / (u (e.2.2 : ℝ²) : ℝ)
  have ht_ne0 (e : S × S × S) (he : e ∈ T) : t e ≠ 0 := by
    intro h0
    have hv := (haff e he).1
    rw [h0, sub_zero, one_smul, zero_smul, add_zero] at hv
    exact (hdist e he).2.1 (Subtype.ext hv.symm)
  have ht_ne1 (e : S × S × S) (he : e ∈ T) : t e ≠ 1 := by
    intro h1
    have hv := (haff e he).1
    rw [h1, sub_self, zero_smul, one_smul, zero_add] at hv
    exact (hdist e he).2.2 (Subtype.ext hv.symm)
  have hratio_ne0 (e : S × S × S) (he : e ∈ T) : ratio e ≠ 0 :=
    div_ne_zero (mul_ne_zero (ht_ne0 e he) (u _).ne_zero) (u _).ne_zero
  have hratio_ne1 (e : S × S × S) (he : e ∈ T) : ratio e ≠ 1 := by
    intro h1
    have hmul : t e * (u (e.2.1 : ℝ²) : ℝ) = (u (e.2.2 : ℝ²) : ℝ) :=
      (div_eq_one_iff_eq (u _).ne_zero).mp h1
    have hlin := (haff e he).2
    have h0 : (1 - t e) * (u (e.1 : ℝ²) : ℝ) = 0 := by linarith only [hmul, hlin]
    rcases mul_eq_zero.mp h0 with h1t | hu0
    · exact ht_ne1 e he (by linarith only [h1t])
    · exact (u _).ne_zero hu0
  let h : ℝ² → ℝˣ := fun p => (u p)⁻¹
  let s : ℝ² → ℝˣ := fun p =>
    if hex : ∃ e ∈ T, (e.1 : ℝ²) = p then
      Units.mk0 (ratio hex.choose) (hratio_ne0 hex.choose hex.choose_spec.1)
    else
      Units.mk0 (-1 : ℝ) (by norm_num)
  refine ⟨h, s, ?_, ?_⟩
  · intro x _
    dsimp only [s]
    split_ifs with hex
    · intro h1
      have hval : ratio hex.choose = 1 := by
        simpa using congrArg Units.val h1
      exact hratio_ne1 hex.choose hex.choose_spec.1 hval
    · intro h1
      have hval : (-1 : ℝ) = 1 := by simpa using congrArg Units.val h1
      linarith
  · intro X e he
    have hex : ∃ e' ∈ T, (e'.1 : ℝ²) = (e.1 : ℝ²) := ⟨e, he, rfl⟩
    have hs_eq : (s (e.1 : ℝ²) : ℝ) = ratio e := by
      dsimp only [s]
      rw [dif_pos hex]
      change ratio hex.choose = ratio e
      have he0_mem : hex.choose ∈ T := hex.choose_spec.1
      have he0_fst : hex.choose.1 = e.1 := Subtype.ext hex.choose_spec.2
      have hcr := hconst hex.choose he0_mem e he he0_fst
      dsimp only [ratio]
      have hu1 : (u (hex.choose.2.2 : ℝ²) : ℝ) ≠ 0 := (u _).ne_zero
      have hu2 : (u (e.2.2 : ℝ²) : ℝ) ≠ 0 := (u _).ne_zero
      field_simp [hu1, hu2]
      linear_combination hcr
    have hux : (u (e.1 : ℝ²) : ℝ) ≠ 0 := (u _).ne_zero
    have huy : (u (e.2.1 : ℝ²) : ℝ) ≠ 0 := (u _).ne_zero
    have huz : (u (e.2.2 : ℝ²) : ℝ) ≠ 0 := (u _).ne_zero
    have hlin : (u (e.2.2 : ℝ²) : ℝ) = (1 - t e) * (u (e.1 : ℝ²) : ℝ) + t e * (u (e.2.1 : ℝ²) : ℝ) :=
      (haff e he).2
    have hc1 : (1 - (s (e.1 : ℝ²) : ℝ)) * (h (e.1 : ℝ²) : ℝ) = (1 - t e) * (h (e.2.2 : ℝ²) : ℝ) := by
      rw [hs_eq]
      dsimp only [h, ratio]
      simp only [Units.val_inv_eq_inv_val]
      field_simp [hux, huz]
      linarith only [hlin]
    have hc2 : (s (e.1 : ℝ²) : ℝ) * (h (e.2.1 : ℝ²) : ℝ) = t e * (h (e.2.2 : ℝ²) : ℝ) := by
      rw [hs_eq]
      dsimp only [h, ratio]
      simp only [Units.val_inv_eq_inv_val]
      field_simp [huy, huz]
    apply Prod.ext
    · change (h (e.2.2 : ℝ²) : ℝ) =
        (1 - (s (e.1 : ℝ²) : ℝ)) * (h (e.1 : ℝ²) : ℝ) + (s (e.1 : ℝ²) : ℝ) * (h (e.2.1 : ℝ²) : ℝ)
      rw [hc1, hc2]
      ring
    · change (h (e.2.2 : ℝ²) : ℝ) • (e.2.2 : ℝ²) =
        (1 - (s (e.1 : ℝ²) : ℝ)) • ((h (e.1 : ℝ²) : ℝ) • (e.1 : ℝ²)) +
          (s (e.1 : ℝ²) : ℝ) • ((h (e.2.1 : ℝ²) : ℝ) • (e.2.1 : ℝ²))
      rw [smul_smul, smul_smul, hc1, hc2, (haff e he).1, smul_add, smul_smul, smul_smul]
      congr 1 <;> ring_nf

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R1.H1 := by
  intro hextract hweight δ hδ
  obtain ⟨η, hη, C, N₁, hH1⟩ := hextract δ hδ
  obtain ⟨ρ, hρ, N₂, hH2⟩ := hweight C (η / 2) (half_pos hη)
  have hη4_pos : 0 < η / 4 := by linarith only [hη]
  have hη4_sq_pos : 0 < (η / 4) ^ 2 := sq_pos_of_pos hη4_pos
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt ((C : ℝ) / (η / 4) ^ 2)
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt (16 * (C : ℝ) ^ 3 / (η / 4) ^ 2)
  let M_W : ℕ := max N₂ (max M₁ (max M₂ 1))
  obtain ⟨N_S0, hN_S0⟩ := exists_nat_gt ((M_W : ℝ) / η)
  refine ⟨ρ * η ^ 2, mul_pos hρ (sq_pos_of_pos hη), max N₁ N_S0, ?_⟩
  intro S hSN hScap hSdense
  obtain ⟨W, B, hWS, hBW, hWsize, hBsize, hWdense, hgen⟩ :=
    hH1 S ((le_max_left N₁ N_S0).trans hSN) hScap hSdense
  have hW_ge_MW : M_W ≤ W.card := by
    have hNS0_le : (N_S0 : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast (le_max_right N₁ N_S0).trans hSN
    have hMW_lt : (M_W : ℝ) < η * (N_S0 : ℝ) :=
      ((div_lt_iff₀ hη).mp hN_S0).trans_eq (mul_comm _ _)
    have hMW_le : (M_W : ℝ) ≤ (W.card : ℝ) :=
      (hMW_lt.le.trans (mul_le_mul_of_nonneg_left hNS0_le hη.le)).trans hWsize
    exact_mod_cast hMW_le
  have hWpos : (0 : ℝ) < W.card := by
    have : 1 ≤ W.card := ((le_max_right M₂ 1).trans ((le_max_right M₁ _).trans (le_max_right N₂ _))).trans hW_ge_MW
    exact_mod_cast (show 0 < W.card by omega)
  have hWcap : NonCollinearFor 5 (W : Set ℝ²) :=
    NonCollinearFor.subset (Finset.coe_subset.mpr hWS) hScap
  -- Choose canonical anchor quadruples on W \ B and prune anchor-meeting & shared-anchor lines.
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
  let A_all := (four_lines_finite W).toFinset
  have hA_all_mem (L) : L ∈ A_all ↔ L ∈ linesWithPointsFor 4 (W : Set ℝ²) :=
    (four_lines_finite W).mem_toFinset
  have hA_all_card : η * (W.card : ℝ) ^ 2 ≤ (A_all.card : ℝ) := by
    rw [← Set.ncard_eq_toFinset_card _ (four_lines_finite W)]
    exact hWdense
  let A₁ := A_all.filter (fun L => ∀ q ∈ B, q ∉ L)
  let A_hit := A_all.filter (fun L => ∃ q ∈ B, q ∈ L)
  have hHit : A_hit.card ≤ B.card * W.card :=
    anchor_meeting_bound_four hBW fun L hL => (hA_all_mem L).mp hL
  let A_sh := A₁.filter (fun L => ∃ p ∈ W \ B, ∃ q ∈ W \ B, p ≠ q ∧ p ∈ L ∧ q ∈ L ∧
    ¬ Disjoint ({(anc p).1, (anc p).2.1, (anc p).2.2.1, (anc p).2.2.2} : Finset ℝ²)
      ({(anc q).1, (anc q).2.1, (anc q).2.2.1, (anc q).2.2.2} : Finset ℝ²))
  have hSh : A_sh.card ≤ 4 * B.card ^ 3 :=
    shared_anchor_bound_four hBW hWcap anc (fun p hp => by
      obtain ⟨h1, h2, h3, h4, h5, h6, _, h8, h9⟩ := hanc_spec p hp
      exact ⟨h1, h2, h3, h4, h5, h6, h8, h9⟩)
      (fun L hL => (hA_all_mem L).mp (Finset.mem_filter.mp hL).1)
  let A₂ := A₁ \ A_sh
  have hcover : A_all ⊆ A_hit ∪ A_sh ∪ A₂ := by
    intro L hL
    by_cases hhit : ∃ q ∈ B, q ∈ L
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, hhit⟩))
    · have hL1 : L ∈ A₁ := Finset.mem_filter.mpr ⟨hL, by push Not at hhit; exact hhit⟩
      by_cases hsh : L ∈ A_sh
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hsh)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hL1, hsh⟩)
  have hcard_split : A_all.card ≤ A_hit.card + A_sh.card + A₂.card :=
    (Finset.card_le_card hcover).trans ((Finset.card_union_le ..).trans
      (Nat.add_le_add_right (Finset.card_union_le ..) _))
  have hHit_real : (A_hit.card : ℝ) ≤ (η / 4) * (W.card : ℝ) ^ 2 := by
    have hM1W : (M₁ : ℝ) ≤ (W.card : ℝ) := by
      exact_mod_cast ((le_max_left M₁ _).trans (le_max_right N₂ _)).trans hW_ge_MW
    have hC_le : (C : ℝ) ≤ (η / 4) ^ 2 * (W.card : ℝ) := by
      have h1 : (C : ℝ) < (η / 4) ^ 2 * (M₁ : ℝ) :=
        ((div_lt_iff₀ hη4_sq_pos).mp hM₁).trans_eq (mul_comm _ _)
      exact h1.le.trans (mul_le_mul_of_nonneg_left hM1W hη4_sq_pos.le)
    have hB_le : (B.card : ℝ) ≤ (η / 4) * (W.card : ℝ) := by
      have hsq : (B.card : ℝ) ^ 2 ≤ ((η / 4) * (W.card : ℝ)) ^ 2 := by
        calc
          (B.card : ℝ) ^ 2 ≤ (C : ℝ) * (W.card : ℝ) := hBsize
          _ ≤ ((η / 4) ^ 2 * (W.card : ℝ)) * (W.card : ℝ) :=
            mul_le_mul_of_nonneg_right hC_le hWpos.le
          _ = ((η / 4) * (W.card : ℝ)) ^ 2 := by ring
      exact le_of_sq_le_sq_nonneg (mul_nonneg hη4_pos.le hWpos.le) hsq
    have hHit' : (A_hit.card : ℝ) ≤ (B.card : ℝ) * (W.card : ℝ) := by exact_mod_cast hHit
    calc
      (A_hit.card : ℝ) ≤ (B.card : ℝ) * (W.card : ℝ) := hHit'
      _ ≤ ((η / 4) * (W.card : ℝ)) * (W.card : ℝ) := mul_le_mul_of_nonneg_right hB_le hWpos.le
      _ = (η / 4) * (W.card : ℝ) ^ 2 := by ring
  have hSh_real : (A_sh.card : ℝ) ≤ (η / 4) * (W.card : ℝ) ^ 2 := by
    have hM2W : (M₂ : ℝ) ≤ (W.card : ℝ) := by
      exact_mod_cast ((le_max_left M₂ 1).trans ((le_max_right M₁ _).trans (le_max_right N₂ _))).trans hW_ge_MW
    have hC3_le : 16 * (C : ℝ) ^ 3 ≤ (η / 4) ^ 2 * (W.card : ℝ) := by
      have h1 : 16 * (C : ℝ) ^ 3 < (η / 4) ^ 2 * (M₂ : ℝ) :=
        ((div_lt_iff₀ hη4_sq_pos).mp hM₂).trans_eq (mul_comm _ _)
      exact h1.le.trans (mul_le_mul_of_nonneg_left hM2W hη4_sq_pos.le)
    have hB6 : (4 * (B.card : ℝ) ^ 3) ^ 2 ≤ ((η / 4) * (W.card : ℝ) ^ 2) ^ 2 := by
      have hBcub : ((B.card : ℝ) ^ 2) ^ 3 ≤ ((C : ℝ) * (W.card : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (sq_nonneg _) hBsize 3
      calc
        (4 * (B.card : ℝ) ^ 3) ^ 2 = 16 * ((B.card : ℝ) ^ 2) ^ 3 := by ring
        _ ≤ 16 * ((C : ℝ) * (W.card : ℝ)) ^ 3 := by linarith only [hBcub]
        _ = (16 * (C : ℝ) ^ 3) * (W.card : ℝ) ^ 3 := by ring
        _ ≤ ((η / 4) ^ 2 * (W.card : ℝ)) * (W.card : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right hC3_le (pow_nonneg hWpos.le 3)
        _ = ((η / 4) * (W.card : ℝ) ^ 2) ^ 2 := by ring
    have h4B3 : 4 * (B.card : ℝ) ^ 3 ≤ (η / 4) * (W.card : ℝ) ^ 2 :=
      le_of_sq_le_sq_nonneg (mul_nonneg hη4_pos.le (sq_nonneg _)) hB6
    have hSh' : (A_sh.card : ℝ) ≤ 4 * (B.card : ℝ) ^ 3 := by exact_mod_cast hSh
    exact hSh'.trans h4B3
  have hA2dense : (η / 2) * (W.card : ℝ) ^ 2 ≤ (A₂.card : ℝ) := by
    have hcs : (A_all.card : ℝ) ≤ (A_hit.card : ℝ) + (A_sh.card : ℝ) + (A₂.card : ℝ) := by
      exact_mod_cast hcard_split
    linarith only [hA_all_card, hHit_real, hSh_real, hcs]
  have hA2spec : ∀ L ∈ A₂, L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧ (∀ q ∈ B, q ∉ L) ∧
      ∃ p₁ ∈ W \ B, ∃ p₂ ∈ W \ B, ∃ p₃ ∈ W \ B, ∃ p₄ ∈ W \ B,
        ({p₁, p₂, p₃, p₄} : Finset ℝ²).card = 4 ∧
        p₁ ∈ L ∧ p₂ ∈ L ∧ p₃ ∈ L ∧ p₄ ∈ L ∧
        ∃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ a₄ b₄ c₄ d₄ : ℝ²,
          ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄} : Finset ℝ²) ⊆ B ∧
          ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄} : Finset ℝ²).card = 16 ∧
          line[ℝ, a₁, b₁] ≠ line[ℝ, c₁, d₁] ∧ p₁ ∈ line[ℝ, a₁, b₁] ∧ p₁ ∈ line[ℝ, c₁, d₁] ∧
          line[ℝ, a₂, b₂] ≠ line[ℝ, c₂, d₂] ∧ p₂ ∈ line[ℝ, a₂, b₂] ∧ p₂ ∈ line[ℝ, c₂, d₂] ∧
          line[ℝ, a₃, b₃] ≠ line[ℝ, c₃, d₃] ∧ p₃ ∈ line[ℝ, a₃, b₃] ∧ p₃ ∈ line[ℝ, c₃, d₃] ∧
          line[ℝ, a₄, b₄] ≠ line[ℝ, c₄, d₄] ∧ p₄ ∈ line[ℝ, a₄, b₄] ∧ p₄ ∈ line[ℝ, c₄, d₄] := by
    intro L hL
    obtain ⟨hL1, hnotsh⟩ := Finset.mem_sdiff.mp hL
    obtain ⟨hLall, hdisjB⟩ := Finset.mem_filter.mp hL1
    have hL4 : L ∈ linesWithPointsFor 4 (W : Set ℝ²) := (hA_all_mem L).mp hLall
    refine ⟨hL4, hdisjB, ?_⟩
    have h4wb : ((W \ B).filter (fun p => p ∈ L)).card = 4 := by
      have heq : (W \ B).filter (fun p => p ∈ L) = W.filter (fun p => p ∈ L) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_sdiff]
        exact ⟨fun ⟨⟨hpW, _⟩, hpL⟩ => ⟨hpW, hpL⟩,
          fun ⟨hpW, hpL⟩ => ⟨⟨hpW, fun hpB => hdisjB p hpB hpL⟩, hpL⟩⟩
      rw [heq]
      exact four_points hL4
    obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, p₄, hp₄, hcard4, h12, h13, h14, h23, h24, h34⟩ :=
      exists_four_distinct h4wb
    obtain ⟨hp₁WB, hp₁L⟩ := Finset.mem_filter.mp hp₁
    obtain ⟨hp₂WB, hp₂L⟩ := Finset.mem_filter.mp hp₂
    obtain ⟨hp₃WB, hp₃L⟩ := Finset.mem_filter.mp hp₃
    obtain ⟨hp₄WB, hp₄L⟩ := Finset.mem_filter.mp hp₄
    obtain ⟨ha1, hb1, hc1, hd1, hab1, hcd1, hln1, h1m1, h1m2⟩ := hanc_spec p₁ hp₁WB
    obtain ⟨ha2, hb2, hc2, hd2, hab2, hcd2, hln2, h2m1, h2m2⟩ := hanc_spec p₂ hp₂WB
    obtain ⟨ha3, hb3, hc3, hd3, hab3, hcd3, hln3, h3m1, h3m2⟩ := hanc_spec p₃ hp₃WB
    obtain ⟨ha4, hb4, hc4, hd4, hab4, hcd4, hln4, h4m1, h4m2⟩ := hanc_spec p₄ hp₄WB
    have hpair_disj : ∀ p ∈ W \ B, ∀ q ∈ W \ B, p ≠ q → p ∈ L → q ∈ L →
        Disjoint ({(anc p).1, (anc p).2.1, (anc p).2.2.1, (anc p).2.2.2} : Finset ℝ²)
          ({(anc q).1, (anc q).2.1, (anc q).2.2.1, (anc q).2.2.2} : Finset ℝ²) := by
      intro p hp q hq hpq hpL hqL
      by_contra hnd
      exact hnotsh (Finset.mem_filter.mpr ⟨hL1, p, hp, q, hq, hpq, hpL, hqL, hnd⟩)
    refine ⟨p₁, hp₁WB, p₂, hp₂WB, p₃, hp₃WB, p₄, hp₄WB, hcard4, hp₁L, hp₂L, hp₃L, hp₄L,
      (anc p₁).1, (anc p₁).2.1, (anc p₁).2.2.1, (anc p₁).2.2.2,
      (anc p₂).1, (anc p₂).2.1, (anc p₂).2.2.1, (anc p₂).2.2.2,
      (anc p₃).1, (anc p₃).2.1, (anc p₃).2.2.1, (anc p₃).2.2.2,
      (anc p₄).1, (anc p₄).2.1, (anc p₄).2.2.1, (anc p₄).2.2.2, ?_, ?_,
      hln1, h1m1, h1m2, hln2, h2m1, h2m2, hln3, h3m1, h3m2, hln4, h4m1, h4m2⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · exact card_sixteen_union
        (four_anchors_distinct (Finset.mem_sdiff.mp hp₁WB).2 ha1 hb1 hc1 hd1 hab1 hcd1 hln1 h1m1 h1m2)
        (four_anchors_distinct (Finset.mem_sdiff.mp hp₂WB).2 ha2 hb2 hc2 hd2 hab2 hcd2 hln2 h2m1 h2m2)
        (four_anchors_distinct (Finset.mem_sdiff.mp hp₃WB).2 ha3 hb3 hc3 hd3 hab3 hcd3 hln3 h3m1 h3m2)
        (four_anchors_distinct (Finset.mem_sdiff.mp hp₄WB).2 ha4 hb4 hc4 hd4 hab4 hcd4 hln4 h4m1 h4m2)
        (hpair_disj p₁ hp₁WB p₂ hp₂WB h12 hp₁L hp₂L)
        (hpair_disj p₁ hp₁WB p₃ hp₃WB h13 hp₁L hp₃L)
        (hpair_disj p₁ hp₁WB p₄ hp₄WB h14 hp₁L hp₄L)
        (hpair_disj p₂ hp₂WB p₃ hp₃WB h23 hp₂L hp₃L)
        (hpair_disj p₂ hp₂WB p₄ hp₄WB h24 hp₂L hp₄L)
        (hpair_disj p₃ hp₃WB p₄ hp₄WB h34 hp₃L hp₄L)
  -- Apply H2 on (W, B, A₂) and embed T from W³ into S³.
  obtain ⟨T_W, hTW_disj, hTW_card, hTW_inj, hTW_spec, u, t_W, hTW_aff, hTW_const⟩ :=
    hH2 W B ((le_max_left N₂ _).trans hW_ge_MW) hWcap hBW hBsize A₂ hA2dense hA2spec
  let emb : (W × W × W) ↪ (S × S × S) :=
    ⟨fun e => (⟨e.1.1, hWS e.1.2⟩, ⟨e.2.1.1, hWS e.2.1.2⟩, ⟨e.2.2.1, hWS e.2.2.2⟩), by
      rintro ⟨⟨x1, _⟩, ⟨y1, _⟩, ⟨z1, _⟩⟩ ⟨⟨x2, _⟩, ⟨y2, _⟩, ⟨z2, _⟩⟩ heq
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      rfl⟩
  let T : Finset (S × S × S) := T_W.map emb
  have hT_disj : ExplicitDisjoint T := by
    refine ⟨?_, ?_, ?_⟩
    · intro x1 x2 y z h1 h2
      obtain ⟨e1, he1, heq1⟩ := Finset.mem_map.mp h1
      obtain ⟨e2, he2, heq2⟩ := Finset.mem_map.mp h2
      have hy : e1.2.1 = e2.2.1 := Subtype.ext (by
        have h1' := congrArg (fun p : S × S × S => (p.2.1 : ℝ²)) heq1
        have h2' := congrArg (fun p : S × S × S => (p.2.1 : ℝ²)) heq2
        exact h1'.trans h2'.symm)
      have hz : e1.2.2 = e2.2.2 := Subtype.ext (by
        have h1' := congrArg (fun p : S × S × S => (p.2.2 : ℝ²)) heq1
        have h2' := congrArg (fun p : S × S × S => (p.2.2 : ℝ²)) heq2
        exact h1'.trans h2'.symm)
      have hx : e1.1 = e2.1 := hTW_disj.inj₀ (hy ▸ hz ▸ he1) he2
      have h1' := congrArg (fun p : S × S × S => (p.1 : ℝ²)) heq1
      have h2' := congrArg (fun p : S × S × S => (p.1 : ℝ²)) heq2
      exact Subtype.ext (h1'.symm.trans ((congrArg Subtype.val hx).trans h2'))
    · intro x y1 y2 z h1 h2
      obtain ⟨e1, he1, heq1⟩ := Finset.mem_map.mp h1
      obtain ⟨e2, he2, heq2⟩ := Finset.mem_map.mp h2
      have hx : e1.1 = e2.1 := Subtype.ext (by
        have h1' := congrArg (fun p : S × S × S => (p.1 : ℝ²)) heq1
        have h2' := congrArg (fun p : S × S × S => (p.1 : ℝ²)) heq2
        exact h1'.trans h2'.symm)
      have hz : e1.2.2 = e2.2.2 := Subtype.ext (by
        have h1' := congrArg (fun p : S × S × S => (p.2.2 : ℝ²)) heq1
        have h2' := congrArg (fun p : S × S × S => (p.2.2 : ℝ²)) heq2
        exact h1'.trans h2'.symm)
      have hy : e1.2.1 = e2.2.1 := hTW_disj.inj₁ (hx ▸ hz ▸ he1) he2
      have h1' := congrArg (fun p : S × S × S => (p.2.1 : ℝ²)) heq1
      have h2' := congrArg (fun p : S × S × S => (p.2.1 : ℝ²)) heq2
      exact Subtype.ext (h1'.symm.trans ((congrArg Subtype.val hy).trans h2'))
    · intro x y z1 z2 h1 h2
      obtain ⟨e1, he1, heq1⟩ := Finset.mem_map.mp h1
      obtain ⟨e2, he2, heq2⟩ := Finset.mem_map.mp h2
      have hx : e1.1 = e2.1 := Subtype.ext (by
        have h1' := congrArg (fun p : S × S × S => (p.1 : ℝ²)) heq1
        have h2' := congrArg (fun p : S × S × S => (p.1 : ℝ²)) heq2
        exact h1'.trans h2'.symm)
      have hy : e1.2.1 = e2.2.1 := Subtype.ext (by
        have h1' := congrArg (fun p : S × S × S => (p.2.1 : ℝ²)) heq1
        have h2' := congrArg (fun p : S × S × S => (p.2.1 : ℝ²)) heq2
        exact h1'.trans h2'.symm)
      have hz : e1.2.2 = e2.2.2 := hTW_disj.inj₂ (hx ▸ hy ▸ he1) he2
      have h1' := congrArg (fun p : S × S × S => (p.2.2 : ℝ²)) heq1
      have h2' := congrArg (fun p : S × S × S => (p.2.2 : ℝ²)) heq2
      exact Subtype.ext (h1'.symm.trans ((congrArg Subtype.val hz).trans h2'))
  have hT_card : ρ * η ^ 2 * (S.card : ℝ) ^ 2 ≤ (T.card : ℝ) := by
    rw [Finset.card_map]
    have hWsq : (η * (S.card : ℝ)) ^ 2 ≤ (W.card : ℝ) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hη.le (Nat.cast_nonneg _)) hWsize 2
    calc
      ρ * η ^ 2 * (S.card : ℝ) ^ 2 = ρ * (η * (S.card : ℝ)) ^ 2 := by ring
      _ ≤ ρ * (W.card : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hWsq hρ.le
      _ ≤ (T_W.card : ℝ) := hTW_card
  have hT_inj : (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) := by
    intro e1 he1 e2 he2 hline
    obtain ⟨w1, hw1, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp he1)
    obtain ⟨w2, hw2, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp he2)
    have heqw : w1 = w2 := hTW_inj (Finset.mem_coe.mpr hw1) (Finset.mem_coe.mpr hw2) hline
    rw [heqw]
  have hT_spec : ∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
      line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
    intro e he
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp he
    obtain ⟨h12, h13, h23, hA2⟩ := hTW_spec w hw
    refine ⟨fun h => h12 (Subtype.ext (congrArg (fun x : S => (x : ℝ²)) h)),
      fun h => h13 (Subtype.ext (congrArg (fun x : S => (x : ℝ²)) h)),
      fun h => h23 (Subtype.ext (congrArg (fun x : S => (x : ℝ²)) h)), ?_⟩
    exact four_lines_mono_of_nonCollinearFive hWS hScap (hA2spec _ hA2).1
  let t : (S × S × S) → ℝ := fun e =>
    if he : e ∈ T then t_W (Finset.mem_map.mp he).choose else 0
  have ht_apply (w : W × W × W) (hw : w ∈ T_W) : t (emb w) = t_W w := by
    have hmem : emb w ∈ T := Finset.mem_map.mpr ⟨w, hw, rfl⟩
    dsimp only [t]
    rw [dif_pos hmem]
    have hEq : (Finset.mem_map.mp hmem).choose = w :=
      emb.injective (Finset.mem_map.mp hmem).choose_spec.2
    rw [hEq]
  have hT_aff : ∀ e ∈ T, (e.2.2 : ℝ²) = (1 - t e) • (e.1 : ℝ²) + (t e) • (e.2.1 : ℝ²) ∧
      (u (e.2.2 : ℝ²) : ℝ) = (1 - t e) * (u (e.1 : ℝ²) : ℝ) + (t e) * (u (e.2.1 : ℝ²) : ℝ) := by
    intro e he
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp he
    rw [ht_apply w hw]
    exact hTW_aff w hw
  have hT_const : ∀ e₁ ∈ T, ∀ e₂ ∈ T, e₁.1 = e₂.1 →
      t e₁ * (u (e₁.2.1 : ℝ²) : ℝ) * (u (e₂.2.2 : ℝ²) : ℝ) =
        t e₂ * (u (e₂.2.1 : ℝ²) : ℝ) * (u (e₁.2.2 : ℝ²) : ℝ) := by
    intro e₁ he₁ e₂ he₂ hfst
    obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_map.mp he₁
    obtain ⟨w₂, hw₂, rfl⟩ := Finset.mem_map.mp he₂
    rw [ht_apply w₁ hw₁, ht_apply w₂ hw₂]
    exact hTW_const w₁ hw₁ w₂ hw₂ (Subtype.ext (congrArg (fun x : S => (x : ℝ²)) hfst))
  obtain ⟨h, s, hs1, hX⟩ :=
    homogeneous_of_reciprocal_weight (fun e he => ⟨(hT_spec e he).1, (hT_spec e he).2.1, (hT_spec e he).2.2.1⟩)
      u t hT_aff hT_const
  exact ⟨T, hT_disj, hT_card, hT_inj, hT_spec, h, s, hs1, hX⟩

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3
