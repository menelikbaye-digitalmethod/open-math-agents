import OMAReductions.R_Erdos101_erdos_101_R5_H2_R5_H2_R1
import Mathlib

-- Reduction Erdos101.erdos_101.R5.H2.R5.H2.R1.H2.R1 of step Erdos101.erdos_101.R5.H2.R5.H2.R1.H2

/-!
# Fourth-Focus Quadrangle Upgrade for Disjoint Three-Web Centers

Reduces `Erdos101.erdos_101.R5.H2.R5.H2.R1.H2` (sparsity of disjoint three-focal-block web centers
around a focal triangle `(q₁, q₂, q₃)` with four-point-line degrees in `[D, 2 D)`) by upgrading the
three-web to a general-position four-web around a focal quadrangle `(q₁, q₂, q₃, q₄)`:

1. **Unconditional line cap and neighbor counting**: from `NonCollinearFor 5 V`, every line meets
   `V` in at most `4` points, so the union of the three side lines of `(q₁, q₂, q₃)` contains at
   most `12` points of `V`. Every center `p ∈ S` has at least `3 * D` four-point-line neighbors in
   `V`, hence at least `3 * D - 12` neighbors in the side-free set `V'`.
2. **Bipartite double-counting and fourth-focus extraction**: swapping the sum over `S × V'` and
   maximizing over `v ∈ V'` yields a fourth focal point `q₄ ∈ V` strictly off all three side lines
   of `(q₁, q₂, q₃)` (so all four triples from `{q₁, q₂, q₃, q₄}` are non-collinear) joined by
   four-point lines of `V` to at least `2 * ε² * |V|` centers in `S`. Pruning the at most `12`
   points on the three new side lines `line[q₁, q₄]`, `line[q₂, q₄]`, `line[q₃, q₄]` produces a
   linear-sized four-web `S₄ ⊆ S` (`|S₄| ≥ ε² * |V|`) avoiding all six quadrangle side lines.
3. **Split into `H1` and `H2`**:
   - `H1`: disjoint four-focal-block packing (`T ⊆ S₄` with `|S₄| ≤ 48 * |T|` and pairwise
     disjoint four-focal blocks around `{q₁, q₂, q₃, q₄}`);
   - `H2`: sparsity for general-position four-web centers with pairwise disjoint four-focal blocks
     and four-point-line degrees in `[D, 2 D)`.
-/

namespace OMA.R_Erdos101_erdos_101_R5_H2_R5_H2_R1_H2_R1

open EuclideanGeometry
open scoped Classical Finset

/-- Four-focal-block disjoint packing: any subset `S₄ ⊆ V` whose centers avoid all six side lines
of a general-position focal quadrangle `(q₁, q₂, q₃, q₄)`, join all four foci by four-point lines
of `V`, and already have pairwise disjoint three-focal blocks around `(q₁, q₂, q₃)` admits a
subfamily `T ⊆ S₄` with `S₄.card ≤ 48 * T.card` whose full four-focal blocks around
`{q₁, q₂, q₃, q₄}` are pairwise disjoint. -/
def H1 : Prop :=
  ∀ (V S₄ : Finset ℝ²), S₄ ⊆ V → NonCollinearFor 5 (V : Set ℝ²) →
    ∀ q₁ q₂ q₃ q₄ : ℝ², q₁ ∈ V → q₂ ∈ V → q₃ ∈ V → q₄ ∈ V →
      ¬ Collinear ℝ ({q₁, q₂, q₃} : Set ℝ²) →
      ¬ Collinear ℝ ({q₁, q₂, q₄} : Set ℝ²) →
      ¬ Collinear ℝ ({q₂, q₃, q₄} : Set ℝ²) →
      ¬ Collinear ℝ ({q₃, q₁, q₄} : Set ℝ²) →
      (∀ p ∈ S₄,
        p ∉ line[ℝ, q₁, q₂] ∧ p ∉ line[ℝ, q₂, q₃] ∧ p ∉ line[ℝ, q₃, q₁] ∧
        p ∉ line[ℝ, q₁, q₄] ∧ p ∉ line[ℝ, q₂, q₄] ∧ p ∉ line[ℝ, q₃, q₄] ∧
        ∀ q ∈ ({q₁, q₂, q₃, q₄} : Finset ℝ²),
          line[ℝ, q, p] ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
      (S₄ : Set ℝ²).PairwiseDisjoint (fun p =>
        ({q₁, q₂, q₃} : Finset ℝ²).biUnion (fun q =>
          (V.filter (fun x => x ∈ line[ℝ, q, p])).erase q)) →
      ∃ T ⊆ S₄, S₄.card ≤ 48 * T.card ∧
        (T : Set ℝ²).PairwiseDisjoint (fun p =>
          ({q₁, q₂, q₃, q₄} : Finset ℝ²).biUnion (fun q =>
            (V.filter (fun x => x ∈ line[ℝ, q, p])).erase q))

/-- Sparsity for general-position four-web centers whose four focal triples around
`{q₁, q₂, q₃, q₄}` are pairwise disjoint and whose four-point-line degrees lie in `[D, 2 D)`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (V T : Finset ℝ²) (D : ℕ),
    N ≤ V.card → T ⊆ V → NonCollinearFor 5 (V : Set ℝ²) →
    ∀ q₁ q₂ q₃ q₄ : ℝ², q₁ ∈ V → q₂ ∈ V → q₃ ∈ V → q₄ ∈ V →
      ¬ Collinear ℝ ({q₁, q₂, q₃} : Set ℝ²) →
      ¬ Collinear ℝ ({q₁, q₂, q₄} : Set ℝ²) →
      ¬ Collinear ℝ ({q₂, q₃, q₄} : Set ℝ²) →
      ¬ Collinear ℝ ({q₃, q₁, q₄} : Set ℝ²) →
      (∀ p ∈ T,
        p ∉ line[ℝ, q₁, q₂] ∧ p ∉ line[ℝ, q₂, q₃] ∧ p ∉ line[ℝ, q₃, q₁] ∧
        p ∉ line[ℝ, q₁, q₄] ∧ p ∉ line[ℝ, q₂, q₄] ∧ p ∉ line[ℝ, q₃, q₄] ∧
        ∀ q ∈ ({q₁, q₂, q₃, q₄} : Finset ℝ²),
          line[ℝ, q, p] ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
      (T : Set ℝ²).PairwiseDisjoint (fun p =>
        ({q₁, q₂, q₃, q₄} : Finset ℝ²).biUnion (fun q =>
          (V.filter (fun x => x ∈ line[ℝ, q, p])).erase q)) →
      ε * (V.card : ℝ) ≤ D → 3 * D ≤ V.card →
      (∀ p ∈ T,
        D ≤ ((OMA.R_Erdos101_erdos_101_R5.four_lines_finite V).toFinset.filter
          (fun L => p ∈ L)).card ∧
        ((OMA.R_Erdos101_erdos_101_R5.four_lines_finite V).toFinset.filter
          (fun L => p ∈ L)).card < 2 * D) →
      (T.card : ℝ) < ε * V.card

open OMA.R_Erdos101_erdos_101_R5

lemma line_cap_four {V : Finset ℝ²} (hnc : NonCollinearFor 5 (V : Set ℝ²))
    (a b : ℝ²) : (V.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨W, hWsub, hW5⟩ := Finset.exists_subset_card_eq
    (by omega : 5 ≤ (V.filter (fun p => p ∈ line[ℝ, a, b])).card)
  have hWV : (W : Set ℝ²) ⊆ (V : Set ℝ²) :=
    Finset.coe_subset.mpr (hWsub.trans (Finset.filter_subset _ V))
  have hW_sub_L : (W : Set ℝ²) ⊆ (line[ℝ, a, b] : Set ℝ²) := fun x hx =>
    (Finset.mem_filter.mp (hWsub hx)).2
  have hLcol : Collinear ℝ (line[ℝ, a, b] : Set ℝ²) := by
    rw [collinear_iff_of_mem (left_mem_affineSpan_pair ℝ a b)]
    refine ⟨b -ᵥ a, fun x hx => ?_⟩
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
    exact ⟨r, by rw [← hr, AffineMap.lineMap_apply]⟩
  exact hnc (W : Set ℝ²) hWV W.finite_toSet
    (by rw [Set.ncard_coe_finset]; exact hW5) (hLcol.subset hW_sub_L)

lemma not_collinear_of_not_mem_line {a b c : ℝ²} (hab : a ≠ b) (hc : c ∉ line[ℝ, a, b]) :
    ¬ Collinear ℝ ({a, b, c} : Set ℝ²) := by
  intro hcol
  rw [collinear_iff_of_mem (Set.mem_insert a _)] at hcol
  obtain ⟨v, hv⟩ := hcol
  obtain ⟨rb, hrb⟩ := hv b (Set.mem_insert_of_mem a (Set.mem_insert b _))
  obtain ⟨rc, hrc⟩ := hv c (Set.mem_insert_of_mem a (Set.mem_insert_of_mem b (Set.mem_singleton c)))
  have hrb0 : rb ≠ 0 := by
    intro h0
    rw [h0, zero_smul, zero_vadd] at hrb
    exact hab hrb.symm
  have hmem : c ∈ line[ℝ, a, b] := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨rc / rb, ?_⟩
    rw [AffineMap.lineMap_apply, hrb, hrc, vadd_vsub, smul_smul, div_mul_cancel₀ _ hrb0]
  exact hc hmem

lemma trim_three_lines {T V : Finset ℝ²} (hTV : T ⊆ V) (hnc : NonCollinearFor 5 (V : Set ℝ²))
    (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ²) :
    T.card ≤ (T.filter (fun x =>
      x ∉ line[ℝ, a₁, b₁] ∧ x ∉ line[ℝ, a₂, b₂] ∧ x ∉ line[ℝ, a₃, b₃])).card + 12 := by
  let L₁ := V.filter (fun x => x ∈ line[ℝ, a₁, b₁])
  let L₂ := V.filter (fun x => x ∈ line[ℝ, a₂, b₂])
  let L₃ := V.filter (fun x => x ∈ line[ℝ, a₃, b₃])
  let G := T.filter (fun x =>
    x ∉ line[ℝ, a₁, b₁] ∧ x ∉ line[ℝ, a₂, b₂] ∧ x ∉ line[ℝ, a₃, b₃])
  have hsub : T ⊆ G ∪ (L₁ ∪ (L₂ ∪ L₃)) := by
    intro x hx
    by_cases h1 : x ∈ line[ℝ, a₁, b₁]
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hTV hx, h1⟩))
    · by_cases h2 : x ∈ line[ℝ, a₂, b₂]
      · exact Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hTV hx, h2⟩)))
      · by_cases h3 : x ∈ line[ℝ, a₃, b₃]
        · exact Finset.mem_union_right _
            (Finset.mem_union_right _
              (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hTV hx, h3⟩)))
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h1, h2, h3⟩)
  have hc1 : L₁.card ≤ 4 := line_cap_four hnc a₁ b₁
  have hc2 : L₂.card ≤ 4 := line_cap_four hnc a₂ b₂
  have hc3 : L₃.card ≤ 4 := line_cap_four hnc a₃ b₃
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le G (L₁ ∪ (L₂ ∪ L₃))
  have h3 := Finset.card_union_le L₁ (L₂ ∪ L₃)
  have h4 := Finset.card_union_le L₂ L₃
  change T.card ≤ G.card + 12
  omega

lemma neighbors_card_ge_three_mul_deg {V : Finset ℝ²} {p : ℝ²} (hp : p ∈ V) :
    3 * ((four_lines_finite V).toFinset.filter (fun L => p ∈ L)).card ≤
      (V.filter (fun v => v ≠ p ∧ line[ℝ, p, v] ∈ linesWithPointsFor 4 (V : Set ℝ²))).card := by
  let Ap := (four_lines_finite V).toFinset.filter (fun L => p ∈ L)
  let others := fun L : AffineSubspace ℝ ℝ² => (V.filter (fun v => v ∈ L)).erase p
  have hAp4 : ∀ L ∈ Ap, L ∈ linesWithPointsFor 4 (V : Set ℝ²) := fun L hL =>
    (four_lines_finite V).mem_toFinset.mp (Finset.mem_filter.mp hL).1
  have hdisj : (Ap : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint others := by
    intro L hL M hM hne
    have hpL : p ∈ L := (Finset.mem_filter.mp hL).2
    have hpM : p ∈ M := (Finset.mem_filter.mp hM).2
    apply Finset.disjoint_left.mpr
    intro v hvL hvM
    obtain ⟨hvp, hvL'⟩ := Finset.mem_erase.mp hvL
    have hvM' := (Finset.mem_erase.mp hvM).2
    exact hne ((line_through (hAp4 L hL) hpL (Finset.mem_filter.mp hvL').2 hvp.symm).symm.trans
      (line_through (hAp4 M hM) hpM (Finset.mem_filter.mp hvM').2 hvp.symm))
  have hcard (L) (hL : L ∈ Ap) : (others L).card = 3 := by
    have hpL : p ∈ L := (Finset.mem_filter.mp hL).2
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hpL⟩), four_points (hAp4 L hL)]
  have hsub : Ap.biUnion others ⊆
      V.filter (fun v => v ≠ p ∧ line[ℝ, p, v] ∈ linesWithPointsFor 4 (V : Set ℝ²)) := by
    intro v hv
    obtain ⟨L, hL, hvL⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨hvp, hvL'⟩ := Finset.mem_erase.mp hvL
    obtain ⟨hvV, hvL''⟩ := Finset.mem_filter.mp hvL'
    have hpL : p ∈ L := (Finset.mem_filter.mp hL).2
    have hline : line[ℝ, p, v] = L := line_through (hAp4 L hL) hpL hvL'' hvp.symm
    exact Finset.mem_filter.mpr ⟨hvV, hvp, hline ▸ hAp4 L hL⟩
  calc
    3 * Ap.card = ∑ L ∈ Ap, (others L).card := by
      simp [Finset.sum_congr rfl hcard, mul_comm]
    _ = (Ap.biUnion others).card := (Finset.card_biUnion hdisj).symm
    _ ≤ _ := Finset.card_le_card hsub

lemma exists_fourth_focus {V S : Finset ℝ²} {D : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hSV : S ⊆ V) (hnc5 : NonCollinearFor 5 (V : Set ℝ²))
    {q₁ q₂ q₃ : ℝ²}
    (hD_ge : 12 ≤ D) (hεD : ε * (V.card : ℝ) ≤ D) (hεS : ε * (V.card : ℝ) ≤ S.card)
    (hVpos : 0 < V.card)
    (hdeg : ∀ p ∈ S,
      D ≤ ((four_lines_finite V).toFinset.filter (fun L => p ∈ L)).card) :
    ∃ q₄ ∈ V, q₄ ∉ line[ℝ, q₁, q₂] ∧ q₄ ∉ line[ℝ, q₂, q₃] ∧ q₄ ∉ line[ℝ, q₃, q₁] ∧
      2 * ε ^ 2 * (V.card : ℝ) ≤
        ((S.filter (fun p => p ≠ q₄ ∧
          line[ℝ, q₄, p] ∈ linesWithPointsFor 4 (V : Set ℝ²))).card : ℝ) := by
  let V' := V.filter (fun v =>
    v ∉ line[ℝ, q₁, q₂] ∧ v ∉ line[ℝ, q₂, q₃] ∧ v ∉ line[ℝ, q₃, q₁])
  let degS := fun v : ℝ² =>
    (S.filter (fun p => v ≠ p ∧ line[ℝ, p, v] ∈ linesWithPointsFor 4 (V : Set ℝ²))).card
  have hper (p : ℝ²) (hp : p ∈ S) :
      2 * D ≤ (V'.filter (fun v =>
        v ≠ p ∧ line[ℝ, p, v] ∈ linesWithPointsFor 4 (V : Set ℝ²))).card := by
    let Np := V.filter (fun v => v ≠ p ∧ line[ℝ, p, v] ∈ linesWithPointsFor 4 (V : Set ℝ²))
    have hNp_ge : 3 * D ≤ Np.card :=
      (Nat.mul_le_mul_left 3 (hdeg p hp)).trans (neighbors_card_ge_three_mul_deg (hSV hp))
    have htrim := trim_three_lines (Finset.filter_subset _ V : Np ⊆ V) hnc5 q₁ q₂ q₂ q₃ q₃ q₁
    have hflt : Np.filter (fun x =>
        x ∉ line[ℝ, q₁, q₂] ∧ x ∉ line[ℝ, q₂, q₃] ∧ x ∉ line[ℝ, q₃, q₁]) =
        V'.filter (fun v => v ≠ p ∧ line[ℝ, p, v] ∈ linesWithPointsFor 4 (V : Set ℝ²)) := by
      ext v
      simp only [Np, V', Finset.mem_filter]
      tauto
    rw [hflt] at htrim
    change Np.card ≤ _ at htrim
    omega
  have hsum_ge : 2 * D * S.card ≤ ∑ v ∈ V', degS v := by
    have hswap : (∑ p ∈ S, (V'.filter (fun v =>
        v ≠ p ∧ line[ℝ, p, v] ∈ linesWithPointsFor 4 (V : Set ℝ²))).card) =
        ∑ v ∈ V', degS v :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (fun p v => v ≠ p ∧ line[ℝ, p, v] ∈ linesWithPointsFor 4 (V : Set ℝ²))
    rw [← hswap]
    calc 2 * D * S.card = ∑ _p ∈ S, (2 * D) := by simp [mul_comm]
      _ ≤ ∑ p ∈ S, (V'.filter (fun v =>
          v ≠ p ∧ line[ℝ, p, v] ∈ linesWithPointsFor 4 (V : Set ℝ²))).card :=
        Finset.sum_le_sum hper
  have hVposR : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast hVpos
  have hsumR : 2 * ε ^ 2 * (V.card : ℝ) ^ 2 ≤ (∑ v ∈ V', degS v : ℕ) := by
    have hcast : (2 * D * S.card : ℝ) ≤ ((∑ v ∈ V', degS v : ℕ) : ℝ) := by
      exact_mod_cast hsum_ge
    have hmul : (ε * (V.card : ℝ)) * (ε * (V.card : ℝ)) ≤ (D : ℝ) * (S.card : ℝ) :=
      mul_le_mul hεD hεS (by positivity) (by positivity)
    nlinarith
  have hV'ne : V'.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty, Nat.cast_zero] at hsumR
    have hpos : (0 : ℝ) < 2 * ε ^ 2 * (V.card : ℝ) ^ 2 := by positivity
    linarith
  obtain ⟨q₄, hq₄V', hq₄max⟩ := Finset.exists_max_image V' degS hV'ne
  have hsum_le : ∑ v ∈ V', degS v ≤ V.card * degS q₄ := by
    calc ∑ v ∈ V', degS v
        ≤ ∑ _v ∈ V', degS q₄ := Finset.sum_le_sum hq₄max
      _ = V'.card * degS q₄ := by simp
      _ ≤ V.card * degS q₄ := Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ V))
  have hsum_leR : ((∑ v ∈ V', degS v : ℕ) : ℝ) ≤ (V.card : ℝ) * (degS q₄ : ℝ) := by
    exact_mod_cast hsum_le
  have hdeg_ge : 2 * ε ^ 2 * (V.card : ℝ) ≤ (degS q₄ : ℝ) := by
    nlinarith
  obtain ⟨hq₄V, h12, h23, h31⟩ := Finset.mem_filter.mp hq₄V'
  have hdeg_eq : degS q₄ = (S.filter (fun p => p ≠ q₄ ∧
      line[ℝ, q₄, p] ∈ linesWithPointsFor 4 (V : Set ℝ²))).card := by
    dsimp only [degS]
    congr 1
    ext p
    simp only [Finset.mem_filter, Set.pair_comm p q₄, ne_comm]
  exact ⟨q₄, hq₄V, h12, h23, h31, hdeg_eq ▸ hdeg_ge⟩

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R5_H2_R5_H2_R1.H2 := by
  intro hpack hsparse ε hε
  let ε' := min ε (ε ^ 2 / 48)
  have hε' : 0 < ε' := lt_min hε (by positivity)
  obtain ⟨N₂, hN₂⟩ := hsparse ε' hε'
  let N := max N₂ (max (Nat.ceil (12 / ε)) (Nat.ceil (12 / ε ^ 2)) + 1)
  refine ⟨N, fun V S D hVN hSV hnc5 q₁ q₂ q₃ hq₁ hq₂ hq₃ hnc123 hSweb hSdisj hεD hDV hSdeg => ?_⟩
  by_contra hnotlt
  push Not at hnotlt
  have hVN₂ : N₂ ≤ V.card := (le_max_left _ _).trans hVN
  have hV_ge1 : (Nat.ceil (12 / ε) : ℝ) ≤ (V.card : ℝ) := by
    have : Nat.ceil (12 / ε) ≤ V.card :=
      ((le_max_left _ _).trans (Nat.le_succ _)).trans ((le_max_right _ _).trans hVN)
    exact_mod_cast this
  have hV_ge2 : (Nat.ceil (12 / ε ^ 2) : ℝ) ≤ (V.card : ℝ) := by
    have : Nat.ceil (12 / ε ^ 2) ≤ V.card :=
      ((le_max_right _ _).trans (Nat.le_succ _)).trans ((le_max_right _ _).trans hVN)
    exact_mod_cast this
  have hVpos : 0 < V.card := by
    have : 1 ≤ V.card := (Nat.succ_le_succ (Nat.zero_le _)).trans ((le_max_right _ _).trans hVN)
    omega
  have h12_le_D : 12 ≤ D := by
    have h1 : 12 / ε ≤ (V.card : ℝ) := (Nat.le_ceil (12 / ε)).trans hV_ge1
    have h2 : (12 : ℝ) ≤ ε * (V.card : ℝ) := by linarith [(div_le_iff₀ hε).mp h1]
    have h3 : (12 : ℝ) ≤ (D : ℝ) := h2.trans hεD
    exact_mod_cast h3
  have h12_le_eps2 : (12 : ℝ) ≤ ε ^ 2 * (V.card : ℝ) := by
    have h1 : 12 / ε ^ 2 ≤ (V.card : ℝ) := (Nat.le_ceil (12 / ε ^ 2)).trans hV_ge2
    linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < ε ^ 2)).mp h1]
  obtain ⟨q₄, hq₄V, hq₄12, hq₄23, hq₄31, hdeg4⟩ := exists_fourth_focus hε hSV hnc5
    h12_le_D hεD hnotlt hVpos (fun p hp => (hSdeg p hp).1)
  obtain ⟨hq12, hq23, hq31⟩ := focal_vertices_pairwise_ne hnc123
  have hnc124 : ¬ Collinear ℝ ({q₁, q₂, q₄} : Set ℝ²) :=
    not_collinear_of_not_mem_line hq12 hq₄12
  have hnc234 : ¬ Collinear ℝ ({q₂, q₃, q₄} : Set ℝ²) :=
    not_collinear_of_not_mem_line hq23 hq₄23
  have hnc314 : ¬ Collinear ℝ ({q₃, q₁, q₄} : Set ℝ²) :=
    not_collinear_of_not_mem_line hq31 hq₄31
  let S₄raw := S.filter (fun p => p ≠ q₄ ∧
    line[ℝ, q₄, p] ∈ linesWithPointsFor 4 (V : Set ℝ²))
  let S₄ := S₄raw.filter (fun p =>
    p ∉ line[ℝ, q₁, q₄] ∧ p ∉ line[ℝ, q₂, q₄] ∧ p ∉ line[ℝ, q₃, q₄])
  have hS₄raw_sub_S : S₄raw ⊆ S := Finset.filter_subset _ S
  have hS₄_sub_S₄raw : S₄ ⊆ S₄raw := Finset.filter_subset _ S₄raw
  have hS₄_sub_S : S₄ ⊆ S := hS₄_sub_S₄raw.trans hS₄raw_sub_S
  have hS₄_sub_V : S₄ ⊆ V := hS₄_sub_S.trans hSV
  have hS₄_trim : S₄raw.card ≤ S₄.card + 12 :=
    trim_three_lines (hS₄raw_sub_S.trans hSV) hnc5 q₁ q₄ q₂ q₄ q₃ q₄
  have hS₄_card : ε ^ 2 * (V.card : ℝ) ≤ (S₄.card : ℝ) := by
    have htrimR : (S₄raw.card : ℝ) ≤ (S₄.card : ℝ) + 12 := by exact_mod_cast hS₄_trim
    linarith
  have hS₄_web : ∀ p ∈ S₄,
      p ∉ line[ℝ, q₁, q₂] ∧ p ∉ line[ℝ, q₂, q₃] ∧ p ∉ line[ℝ, q₃, q₁] ∧
      p ∉ line[ℝ, q₁, q₄] ∧ p ∉ line[ℝ, q₂, q₄] ∧ p ∉ line[ℝ, q₃, q₄] ∧
      ∀ q ∈ ({q₁, q₂, q₃, q₄} : Finset ℝ²),
        line[ℝ, q, p] ∈ linesWithPointsFor 4 (V : Set ℝ²) := by
    intro p hp
    obtain ⟨hpraw, hp14, hp24, hp34⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpS, -, hp4⟩ := Finset.mem_filter.mp hpraw
    obtain ⟨hp12, hp23, hp31, hpf3⟩ := hSweb p hpS
    refine ⟨hp12, hp23, hp31, hp14, hp24, hp34, fun q hq => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact hpf3 q (by simp)
    · exact hpf3 q (by simp)
    · exact hpf3 q (by simp)
    · exact hp4
  have hS₄_disj3 : (S₄ : Set ℝ²).PairwiseDisjoint (fun p =>
      ({q₁, q₂, q₃} : Finset ℝ²).biUnion (fun q =>
        (V.filter (fun x => x ∈ line[ℝ, q, p])).erase q)) :=
    hSdisj.subset (Finset.coe_subset.mpr hS₄_sub_S)
  obtain ⟨T, hTS₄, hpack_card, hTdisj4⟩ := hpack V S₄ hS₄_sub_V hnc5 q₁ q₂ q₃ q₄
    hq₁ hq₂ hq₃ hq₄V hnc123 hnc124 hnc234 hnc314 hS₄_web hS₄_disj3
  have hT_sub_S : T ⊆ S := hTS₄.trans hS₄_sub_S
  have hT_small := hN₂ V T D hVN₂ (hT_sub_S.trans hSV) hnc5 q₁ q₂ q₃ q₄
    hq₁ hq₂ hq₃ hq₄V hnc123 hnc124 hnc234 hnc314
    (fun p hp => hS₄_web p (hTS₄ hp)) hTdisj4
    ((mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg V.card)).trans hεD)
    hDV (fun p hp => hSdeg p (hT_sub_S hp))
  have hpackR : (S₄.card : ℝ) ≤ 48 * (T.card : ℝ) := by exact_mod_cast hpack_card
  have hε'_le : ε' ≤ ε ^ 2 / 48 := min_le_right _ _
  have hscale : 48 * (ε' * (V.card : ℝ)) ≤ ε ^ 2 * (V.card : ℝ) := by
    have := mul_le_mul_of_nonneg_right hε'_le (Nat.cast_nonneg V.card)
    linarith
  linarith

end OMA.R_Erdos101_erdos_101_R5_H2_R5_H2_R1_H2_R1
