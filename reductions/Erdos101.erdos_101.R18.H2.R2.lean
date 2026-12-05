import OMAReductions.R_Erdos101_erdos_101_R18
import Mathlib

-- Reduction Erdos101.erdos_101.R18.H2.R2 of step Erdos101.erdos_101.R18.H2

/-!
# 3-Path Second-Moment Bound, Low-Degree Pruning, and Dyadic Popular-Pencil Shell Reduction (`R18.H2.R2`)

Reduces `OMA.R_Erdos101_erdos_101_R18.H2` (vanishing density `o(|S|^4)` of nondegenerate 3-paths
of four-point lines in a five-free planar set `S ⊆ ℝ²`) via an incidence second-moment and dyadic
degree-shell decomposition (orthogonal to rainbow 4-partite coloring):

1. **Affine line uniqueness and star-packing (`line_eq_of_mem_four_line`, `nbhd_card_eq_three_mul_deg`,
   `three_mul_deg_le_pred`, `twelve_mul_four_lines_le`)**:
   Two distinct points on any `L ∈ linesWithPointsFor 4 S` uniquely determine `L`. Hence the
   four-point-line neighborhood `N₄(b)` of every `b ∈ S` has exact size `3 * deg₄(b) ≤ |S| - 1`,
   and double counting gives `12 * |L₄(S)| ≤ |S| * (|S| - 1)`.
2. **3-path to second-moment bound (`p3_card_le_nine_mul_card_mul_sum_deg_sq`) and `c ≥ 1` elimination**:
   Every nondegenerate 3-path `(a, b, c', d)` satisfies `a, c' ∈ N₄(b)` and `d ∈ S`, yielding
   `|P₃(S)| ≤ 9 * |S| * ∑ b ∈ S, deg₄(b)^2` as well as the strict cap `|P₃(S)| < |S|^4` for `1 ≤ |S|`.
3. **Unconditional low-degree vertex pruning (`popular_vertex_extraction`)**:
   Whenever `0 < c < 1`, `1 ≤ |S|`, and `c * |S|^4 ≤ |P₃(S)|`, restricting to the popular vertices
   `S_hi = {p ∈ S | (c / 6) * |S| ≤ deg₄(p)}` discards at most `(c / 18) * |S|^3` from the second
   moment `∑ deg₄(p)^2 ≥ (c / 9) * |S|^3`, forcing `(c / 2) * |S| ≤ |S_hi|` (hence `(c / 6) * |S| ≤ |S_hi|`).

This splits `OMA.R_Erdos101_erdos_101_R18.H2` cleanly into:
- `H1` (standalone dyadic degree-shell extraction): any linear-size vertex set `S_hi` with degrees
  in `[η * n, n / 3]` contains a uniform dyadic shell `W ⊆ S_hi` with `ρ * n ≤ |W|`, `ρ * n ≤ D`,
  `3 * D ≤ n`, and `D ≤ deg p < 2 * D` for all `p ∈ W`;
- `H2` (uniform popular-pencil core): no large five-free planar set `S` admits such a uniform
  dyadic popular-pencil shell `W ⊆ S` with `D ≤ deg₄(p) < 2 * D`.
-/

namespace OMA.R_Erdos101_erdos_101_R18_H2_R2

open EuclideanGeometry Finset
open scoped Classical BigOperators

/-- Dyadic degree-shell extraction: any point subset `S_hi ⊆ ℝ²` of linear size `η * n ≤ |S_hi|`
equipped with a degree function `deg : ℝ² → ℕ` satisfying `η * n ≤ deg p` and `3 * deg p ≤ n`
on `S_hi` contains a uniform dyadic degree shell `W ⊆ S_hi` of linear size `ρ * n ≤ |W|` with
`ρ * n ≤ D`, `3 * D ≤ n`, and `D ≤ deg p < 2 * D` for all `p ∈ W`. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 3 → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ,
    ∀ (n : ℕ) (S_hi : Finset ℝ²) (deg : ℝ² → ℕ),
      N ≤ n →
      η * (n : ℝ) ≤ (S_hi.card : ℝ) →
      (∀ p ∈ S_hi, η * (n : ℝ) ≤ (deg p : ℝ) ∧ 3 * deg p ≤ n) →
      ∃ W ⊆ S_hi, ∃ D : ℕ,
        ρ * (n : ℝ) ≤ (W.card : ℝ) ∧
        ρ * (n : ℝ) ≤ (D : ℝ) ∧
        3 * D ≤ n ∧
        ∀ p ∈ W, D ≤ deg p ∧ deg p < 2 * D

/-- Open core: no large five-free planar set `S` admits a uniform dyadic popular-pencil shell
`W ⊆ S` with linear size `ρ * |S| ≤ |W|`, linear four-line degree scale `ρ * |S| ≤ D`,
star-packing cap `3 * D ≤ |S|`, uniform dyadic shell `D ≤ deg₄(p) < 2 * D` for all `p ∈ W`,
and global pair-packing cap `12 * |L₄(S)| ≤ |S| * (|S| - 1)`. -/
def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ,
    ∀ (S W : Finset ℝ²) (D : ℕ),
      N ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) →
      W ⊆ S →
      ρ * (S.card : ℝ) ≤ (W.card : ℝ) →
      ρ * (S.card : ℝ) ≤ (D : ℝ) →
      3 * D ≤ S.card →
      12 * (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ S.card * (S.card - 1) →
      ¬ (∀ p ∈ W,
        D ≤ ({L ∈ linesWithPointsFor 4 (S : Set ℝ²) | p ∈ L}).ncard ∧
        ({L ∈ linesWithPointsFor 4 (S : Set ℝ²) | p ∈ L}).ncard < 2 * D)

/- ### Section 1: Finiteness, affine line uniqueness, and star-packing -/

lemma four_lines_finite (S : Finset ℝ²) : (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  have hsub : linesWithPointsFor 4 (S : Set ℝ²) ⊆
      ((S ×ˢ S).image (fun pq => line[ℝ, pq.1, pq.2]) : Set (AffineSubspace ℝ ℝ²)) := by
    intro L hL
    obtain ⟨⟨a, ha, b, hb, _, rfl⟩, _⟩ := hL
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩)
  exact ((S ×ˢ S).image (fun pq => line[ℝ, pq.1, pq.2])).finite_toSet.subset hsub

lemma line_eq_of_mem_of_mem {u v p q : ℝ²}
    (hp : p ∈ line[ℝ, u, v]) (hq : q ∈ line[ℝ, u, v]) (hpq : p ≠ q) :
    line[ℝ, p, q] = line[ℝ, u, v] := by
  have hsub : line[ℝ, p, q] ≤ line[ℝ, u, v] := affineSpan_le.mpr (Set.pair_subset hp hq)
  have hpv : p -ᵥ q ∈ line[ℝ, p, q].direction :=
    AffineSubspace.vsub_mem_direction (left_mem_affineSpan_pair ℝ p q)
      (right_mem_affineSpan_pair ℝ p q)
  have hdir_uv : line[ℝ, u, v].direction = Submodule.span ℝ {u -ᵥ v} := by
    rw [direction_affineSpan, vectorSpan_pair]
  have hpv_uv : p -ᵥ q ∈ Submodule.span ℝ {u -ᵥ v} := by
    rw [← hdir_uv]
    exact AffineSubspace.direction_le hsub hpv
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hpv_uv
  have ht0 : t ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at ht
    exact vsub_ne_zero.mpr hpq ht.symm
  have huv_mem : u -ᵥ v ∈ line[ℝ, p, q].direction := by
    have heq : u -ᵥ v = t⁻¹ • (p -ᵥ q) := by rw [← ht, inv_smul_smul₀ ht0]
    rw [heq]
    exact Submodule.smul_mem _ t⁻¹ hpv
  have hdir_ge : line[ℝ, u, v].direction ≤ line[ℝ, p, q].direction := by
    rw [hdir_uv]
    exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huv_mem)
  ext x
  constructor
  · exact fun hx => hsub hx
  · intro hx
    have hxv : x -ᵥ p ∈ line[ℝ, p, q].direction :=
      hdir_ge (AffineSubspace.vsub_mem_direction hx hp)
    simpa [vsub_vadd] using
      AffineSubspace.vadd_mem_of_mem_direction hxv (left_mem_affineSpan_pair ℝ p q)

lemma line_eq_of_mem_four_line {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} {p q : ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) :
    line[ℝ, p, q] = L := by
  obtain ⟨⟨u, _, v, _, _, rfl⟩, _⟩ := hL
  exact line_eq_of_mem_of_mem hp hq hpq

lemma filter_line_card_eq_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have hcoe : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
    ext x
    simp [and_comm]
  rw [← Set.ncard_coe_finset, hcoe]
  exact hL.2

lemma deg_ncard_eq_filter_card {S : Finset ℝ²} (p : ℝ²) :
    ({L ∈ linesWithPointsFor 4 (S : Set ℝ²) | p ∈ L}).ncard =
      ((four_lines_finite S).toFinset.filter (fun L => p ∈ L)).card := by
  have hcoe : (((four_lines_finite S).toFinset.filter (fun L => p ∈ L) : Finset _) : Set _) =
      {L ∈ linesWithPointsFor 4 (S : Set ℝ²) | p ∈ L} := by
    ext L
    simp
  rw [← Set.ncard_coe_finset, hcoe]

lemma nbhd_card_eq_three_mul_deg {S : Finset ℝ²} {p : ℝ²} (hp : p ∈ S) :
    (((four_lines_finite S).toFinset.filter (fun L => p ∈ L)).biUnion
      (fun L => (S.filter (fun r => r ∈ L)).erase p)).card =
      3 * ((four_lines_finite S).toFinset.filter (fun L => p ∈ L)).card := by
  set Lp := (four_lines_finite S).toFinset.filter (fun L => p ∈ L)
  set fib : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (S.filter (fun r => r ∈ L)).erase p
  have hdisj : Set.PairwiseDisjoint (Lp : Set (AffineSubspace ℝ ℝ²)) fib := by
    intro L1 hL1 L2 hL2 hne
    refine Finset.disjoint_left.mpr fun r hr1 hr2 => ?_
    obtain ⟨hrne, hr1'⟩ := Finset.mem_erase.mp hr1
    obtain ⟨-, hr2'⟩ := Finset.mem_erase.mp hr2
    have hL1_mem : L1 ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      (four_lines_finite S).mem_toFinset.mp (Finset.mem_filter.mp hL1).1
    have hL2_mem : L2 ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      (four_lines_finite S).mem_toFinset.mp (Finset.mem_filter.mp hL2).1
    have hp1 : p ∈ L1 := (Finset.mem_filter.mp hL1).2
    have hp2 : p ∈ L2 := (Finset.mem_filter.mp hL2).2
    have hrL1 : r ∈ L1 := (Finset.mem_filter.mp hr1').2
    have hrL2 : r ∈ L2 := (Finset.mem_filter.mp hr2').2
    have e1 := line_eq_of_mem_four_line hL1_mem hrL1 hp1 hrne
    have e2 := line_eq_of_mem_four_line hL2_mem hrL2 hp2 hrne
    exact hne (e1.symm.trans e2)
  have hcard : ∀ L ∈ Lp, (fib L).card = 3 := by
    intro L hL
    have hLmem : L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      (four_lines_finite S).mem_toFinset.mp (Finset.mem_filter.mp hL).1
    have hpL : p ∈ L := (Finset.mem_filter.mp hL).2
    have hpmem : p ∈ S.filter (fun r => r ∈ L) := Finset.mem_filter.mpr ⟨hp, hpL⟩
    rw [Finset.card_erase_of_mem hpmem, filter_line_card_eq_four hLmem]
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul,
    mul_comm]

lemma three_mul_deg_le_pred {S : Finset ℝ²} {p : ℝ²} (hp : p ∈ S) :
    3 * ((four_lines_finite S).toFinset.filter (fun L => p ∈ L)).card ≤ S.card - 1 := by
  have hsub : ((four_lines_finite S).toFinset.filter (fun L => p ∈ L)).biUnion
      (fun L => (S.filter (fun r => r ∈ L)).erase p) ⊆ S.erase p := by
    intro r hr
    obtain ⟨L, -, hrL⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨hrne, hrS⟩ := Finset.mem_erase.mp hrL
    exact Finset.mem_erase.mpr ⟨hrne, (Finset.mem_filter.mp hrS).1⟩
  have hle := Finset.card_le_card hsub
  rw [nbhd_card_eq_three_mul_deg hp, Finset.card_erase_of_mem hp] at hle
  exact hle

lemma sum_deg_eq_four_mul_lines (S : Finset ℝ²) :
    ∑ p ∈ S, ((four_lines_finite S).toFinset.filter (fun L => p ∈ L)).card =
      4 * (four_lines_finite S).toFinset.card := by
  have h1 : ∑ p ∈ S, ((four_lines_finite S).toFinset.filter (fun L => p ∈ L)).card =
      ∑ L ∈ (four_lines_finite S).toFinset, (S.filter (fun p => p ∈ L)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [h1]
  have h4 : ∀ L ∈ (four_lines_finite S).toFinset, (S.filter (fun p => p ∈ L)).card = 4 := by
    intro L hL
    exact filter_line_card_eq_four ((four_lines_finite S).mem_toFinset.mp hL)
  rw [Finset.sum_congr rfl h4, Finset.sum_const, smul_eq_mul, mul_comm]

lemma twelve_mul_four_lines_le (S : Finset ℝ²) :
    12 * (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ S.card * (S.card - 1) := by
  rw [Set.ncard_eq_toFinset_card _ (four_lines_finite S)]
  calc
    12 * (four_lines_finite S).toFinset.card
        = 3 * (4 * (four_lines_finite S).toFinset.card) := by ring
    _ = 3 * ∑ p ∈ S, ((four_lines_finite S).toFinset.filter (fun L => p ∈ L)).card := by
          rw [sum_deg_eq_four_mul_lines]
    _ = ∑ p ∈ S, 3 * ((four_lines_finite S).toFinset.filter (fun L => p ∈ L)).card := by
          rw [Finset.mul_sum]
    _ ≤ ∑ _p ∈ S, (S.card - 1) :=
          Finset.sum_le_sum fun p hp => three_mul_deg_le_pred hp
    _ = S.card * (S.card - 1) := by rw [Finset.sum_const, smul_eq_mul]

/- ### Section 2: 3-path second-moment bound, `c ≥ 1` cap, and popular-vertex pruning -/

lemma p3_card_le_nine_mul_card_mul_sum_deg_sq (S : Finset ℝ²) :
    ((S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
      let (a, b, c', d) := q
      a ≠ b ∧ b ≠ c' ∧ c' ≠ d ∧
      line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, c', d] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b] ≠ line[ℝ, b, c'] ∧
      line[ℝ, b, c'] ≠ line[ℝ, c', d])).card ≤
    9 * S.card * ∑ b ∈ S,
      ((four_lines_finite S).toFinset.filter (fun L => b ∈ L)).card ^ 2 := by
  let nbhd : ℝ² → Finset ℝ² := fun b =>
    ((four_lines_finite S).toFinset.filter (fun L => b ∈ L)).biUnion
      (fun L => (S.filter (fun r => r ∈ L)).erase b)
  let cover : Finset (ℝ² × ℝ² × ℝ² × ℝ²) :=
    S.biUnion (fun b => nbhd b ×ˢ ({b} : Finset ℝ²) ×ˢ nbhd b ×ˢ S)
  have hsub : (S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
      let (a, b, c', d) := q
      a ≠ b ∧ b ≠ c' ∧ c' ≠ d ∧
      line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, c', d] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b] ≠ line[ℝ, b, c'] ∧
      line[ℝ, b, c'] ≠ line[ℝ, c', d]) ⊆ cover := by
    rintro ⟨a, b, c', d⟩ hq
    obtain ⟨hmem, hab, hbc, -, hLab, hLbc, -, -, -⟩ := Finset.mem_filter.mp hq
    obtain ⟨haS, hmem'⟩ := Finset.mem_product.mp hmem
    obtain ⟨hbS, hmem''⟩ := Finset.mem_product.mp hmem'
    obtain ⟨hcS, hdS⟩ := Finset.mem_product.mp hmem''
    refine Finset.mem_biUnion.mpr ⟨b, hbS, ?_⟩
    have ha_nb : a ∈ nbhd b := by
      refine Finset.mem_biUnion.mpr ⟨line[ℝ, a, b], ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨(four_lines_finite S).mem_toFinset.mpr hLab,
          right_mem_affineSpan_pair ℝ a b⟩
      · exact Finset.mem_erase.mpr ⟨hab, Finset.mem_filter.mpr ⟨haS,
          left_mem_affineSpan_pair ℝ a b⟩⟩
    have hc_nb : c' ∈ nbhd b := by
      refine Finset.mem_biUnion.mpr ⟨line[ℝ, b, c'], ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨(four_lines_finite S).mem_toFinset.mpr hLbc,
          left_mem_affineSpan_pair ℝ b c'⟩
      · exact Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_filter.mpr ⟨hcS,
          right_mem_affineSpan_pair ℝ b c'⟩⟩
    exact Finset.mem_product.mpr ⟨ha_nb, Finset.mem_product.mpr ⟨Finset.mem_singleton_self b,
      Finset.mem_product.mpr ⟨hc_nb, hdS⟩⟩⟩
  calc
    ((S ×ˢ S ×ˢ S ×ˢ S).filter _).card ≤ cover.card := Finset.card_le_card hsub
    _ ≤ ∑ b ∈ S, (nbhd b ×ˢ ({b} : Finset ℝ²) ×ˢ nbhd b ×ˢ S).card := Finset.card_biUnion_le
    _ = ∑ b ∈ S, 9 * S.card * ((four_lines_finite S).toFinset.filter (fun L => b ∈ L)).card ^ 2 := by
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_singleton,
          nbhd_card_eq_three_mul_deg hb]
        ring
    _ = 9 * S.card * ∑ b ∈ S,
          ((four_lines_finite S).toFinset.filter (fun L => b ∈ L)).card ^ 2 := by
        rw [Finset.mul_sum]

lemma p3_card_lt_pow_four {S : Finset ℝ²} (hS : 1 ≤ S.card) :
    (((S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
      let (a, b, c', d) := q
      a ≠ b ∧ b ≠ c' ∧ c' ≠ d ∧
      line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, c', d] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b] ≠ line[ℝ, b, c'] ∧
      line[ℝ, b, c'] ≠ line[ℝ, c', d])).card : ℝ) < (S.card : ℝ) ^ 4 := by
  obtain ⟨p0, hp0⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hss : (S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
      let (a, b, c', d) := q
      a ≠ b ∧ b ≠ c' ∧ c' ≠ d ∧
      line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, c', d] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b] ≠ line[ℝ, b, c'] ∧
      line[ℝ, b, c'] ≠ line[ℝ, c', d]) ⊂ S ×ˢ S ×ˢ S ×ˢ S := by
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
    refine ⟨(p0, p0, p0, p0), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hp0, Finset.mem_product.mpr ⟨hp0,
        Finset.mem_product.mpr ⟨hp0, hp0⟩⟩⟩
    · intro hmem
      exact (Finset.mem_filter.mp hmem).2.1 rfl
  have hlt : ((S ×ˢ S ×ˢ S ×ˢ S).filter _).card < (S ×ˢ S ×ˢ S ×ˢ S).card :=
    Finset.card_lt_card hss
  have hprod : (S ×ˢ S ×ˢ S ×ˢ S).card = S.card ^ 4 := by
    rw [Finset.card_product, Finset.card_product, Finset.card_product]
    ring
  rw [hprod] at hlt
  exact_mod_cast hlt

lemma popular_vertex_extraction {S : Finset ℝ²} {c : ℝ}
    (hc : 0 < c) (hS : 1 ≤ S.card)
    (hden : c * (S.card : ℝ) ^ 4 ≤
      (((S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
        let (a, b, c', d) := q
        a ≠ b ∧ b ≠ c' ∧ c' ≠ d ∧
        line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, c', d] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a, b] ≠ line[ℝ, b, c'] ∧
        line[ℝ, b, c'] ≠ line[ℝ, c', d])).card : ℝ)) :
    let deg : ℝ² → ℕ := fun p => ((four_lines_finite S).toFinset.filter (fun L => p ∈ L)).card
    let S_hi := S.filter (fun p => (c / 6) * (S.card : ℝ) ≤ (deg p : ℝ))
    (c / 6) * (S.card : ℝ) ≤ (S_hi.card : ℝ) ∧
    ∀ p ∈ S_hi, (c / 6) * (S.card : ℝ) ≤ (deg p : ℝ) ∧ 3 * deg p ≤ S.card := by
  intro deg S_hi
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (by omega : 0 < S.card)
  have hbound_nat := p3_card_le_nine_mul_card_mul_sum_deg_sq S
  have hbound : (((S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
      let (a, b, c', d) := q
      a ≠ b ∧ b ≠ c' ∧ c' ≠ d ∧
      line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, c', d] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b] ≠ line[ℝ, b, c'] ∧
      line[ℝ, b, c'] ≠ line[ℝ, c', d])).card : ℝ) ≤
      9 * (S.card : ℝ) * ∑ b ∈ S, (deg b : ℝ) ^ 2 := by
    have hcast := (Nat.cast_le (α := ℝ)).mpr hbound_nat
    simpa [deg, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow] using hcast
  have hmom : (c / 9) * (S.card : ℝ) ^ 3 ≤ ∑ b ∈ S, (deg b : ℝ) ^ 2 := by
    nlinarith
  have hdeg_le : ∀ p ∈ S, (deg p : ℝ) ≤ (S.card : ℝ) / 3 := by
    intro p hp
    have hnat : 3 * deg p ≤ S.card := (three_mul_deg_le_pred hp).trans (Nat.sub_le S.card 1)
    have hreal : (3 : ℝ) * (deg p : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hnat
    linarith
  let S_lo := S.filter (fun p => ¬ ((c / 6) * (S.card : ℝ) ≤ (deg p : ℝ)))
  have hsplit : ∑ p ∈ S_hi, (deg p : ℝ) ^ 2 + ∑ p ∈ S_lo, (deg p : ℝ) ^ 2 =
      ∑ p ∈ S, (deg p : ℝ) ^ 2 :=
    Finset.sum_filter_add_sum_filter_not S (fun p => (c / 6) * (S.card : ℝ) ≤ (deg p : ℝ))
      (fun p => (deg p : ℝ) ^ 2)
  have hlo : ∑ p ∈ S_lo, (deg p : ℝ) ^ 2 ≤ (c / 18) * (S.card : ℝ) ^ 3 := by
    have hterm : ∀ p ∈ S_lo, (deg p : ℝ) ^ 2 ≤ (c / 18) * (S.card : ℝ) ^ 2 := by
      intro p hp
      obtain ⟨hpS, hnot⟩ := Finset.mem_filter.mp hp
      have hlt : (deg p : ℝ) < (c / 6) * (S.card : ℝ) := not_le.mp hnot
      have hle3 : (deg p : ℝ) ≤ (S.card : ℝ) / 3 := hdeg_le p hpS
      have hnn : (0 : ℝ) ≤ (deg p : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    have hcard_le : (S_lo.card : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ S)
    have hnn : 0 ≤ (c / 18) * (S.card : ℝ) ^ 2 := by positivity
    nlinarith
  have hhi : ∑ p ∈ S_hi, (deg p : ℝ) ^ 2 ≤ (S_hi.card : ℝ) * ((S.card : ℝ) ^ 2 / 9) := by
    have hterm : ∀ p ∈ S_hi, (deg p : ℝ) ^ 2 ≤ (S.card : ℝ) ^ 2 / 9 := by
      intro p hp
      have hle3 : (deg p : ℝ) ≤ (S.card : ℝ) / 3 := hdeg_le p (Finset.mem_filter.mp hp).1
      have hnn : (0 : ℝ) ≤ (deg p : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hsum := Finset.sum_le_sum hterm
    simpa [Finset.sum_const, nsmul_eq_mul] using hsum
  have hhi_card : (c / 2) * (S.card : ℝ) ≤ (S_hi.card : ℝ) := by
    have hstep : (c / 18) * (S.card : ℝ) ^ 3 ≤ (S_hi.card : ℝ) * ((S.card : ℝ) ^ 2 / 9) := by
      linarith
    have hsqpos : (0 : ℝ) < (S.card : ℝ) ^ 2 / 9 := by positivity
    nlinarith
  refine ⟨by linarith, fun p hp => ?_⟩
  obtain ⟨hpS, hpdeg⟩ := Finset.mem_filter.mp hp
  exact ⟨hpdeg, (three_mul_deg_le_pred hpS).trans (Nat.sub_le S.card 1)⟩

/- ### Section 3: Assembly -/

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R18.H2 := by
  intro hH1 hH2 c hc
  by_cases hc1 : 1 ≤ c
  · refine ⟨1, fun S hS _ => ?_⟩
    have hlt := p3_card_lt_pow_four hS
    have hle : (S.card : ℝ) ^ 4 ≤ c * (S.card : ℝ) ^ 4 :=
      le_mul_of_one_le_left (by positivity) hc1
    linarith
  · have hclt : c < 1 := not_le.mp hc1
    set η : ℝ := c / 6
    have hηpos : 0 < η := by dsimp only [η]; linarith
    have hηlt : η < 1 / 3 := by dsimp only [η]; linarith
    obtain ⟨ρ, hρpos, N1, hshell⟩ := hH1 η hηpos hηlt
    obtain ⟨N2, hcore⟩ := hH2 ρ hρpos
    refine ⟨max (max N1 N2) 1, fun S hS h5 => ?_⟩
    have hS1 : 1 ≤ S.card := (le_max_right _ 1).trans hS
    have hSN1 : N1 ≤ S.card := ((le_max_left N1 N2).trans (le_max_left _ 1)).trans hS
    have hSN2 : N2 ≤ S.card := ((le_max_right N1 N2).trans (le_max_left _ 1)).trans hS
    by_contra hnot
    have hden : c * (S.card : ℝ) ^ 4 ≤
        (((S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
          let (a, b, c', d) := q
          a ≠ b ∧ b ≠ c' ∧ c' ≠ d ∧
          line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, c', d] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, a, b] ≠ line[ℝ, b, c'] ∧
          line[ℝ, b, c'] ≠ line[ℝ, c', d])).card : ℝ) := not_lt.mp hnot
    let deg : ℝ² → ℕ := fun p => ((four_lines_finite S).toFinset.filter (fun L => p ∈ L)).card
    let S_hi := S.filter (fun p => η * (S.card : ℝ) ≤ (deg p : ℝ))
    obtain ⟨hShi_card, hShi_deg⟩ := popular_vertex_extraction hc hS1 hden
    obtain ⟨W, hWsub, D, hWcard, hDge, hD3, hWshell⟩ :=
      hshell S.card S_hi deg hSN1 hShi_card hShi_deg
    have hWS : W ⊆ S := fun p hp => (Finset.mem_filter.mp (hWsub hp)).1
    have hWshell_ncard : ∀ p ∈ W,
        D ≤ ({L ∈ linesWithPointsFor 4 (S : Set ℝ²) | p ∈ L}).ncard ∧
        ({L ∈ linesWithPointsFor 4 (S : Set ℝ²) | p ∈ L}).ncard < 2 * D := by
      intro p hp
      rw [deg_ncard_eq_filter_card p]
      exact hWshell p hp
    exact hcore S W D hSN2 h5 hWS hWcard hDge hD3 (twelve_mul_four_lines_le S) hWshell_ncard

end OMA.R_Erdos101_erdos_101_R18_H2_R2
