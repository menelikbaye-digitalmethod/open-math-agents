import OMAReductions.R_Erdos101_erdos_101_R8_H2_R3
import Mathlib

-- Reduction Erdos101.erdos_101.R8.H2.R3.H3.R1 of step Erdos101.erdos_101.R8.H2.R3.H3
-- Credit: @joffewilliam

/-!
# Sharp 1/12 Polar Pair-Packing Closure and Two-Focus Transverse Pencil Embedding

Reduces `OMA.R_Erdos101_erdos_101_R8_H2_R3.H3` (subquadratic sparsity for five-free, minimum-degree
four-regular unit dot-product configurations `⟨p, u⟩ = 1`) by proving unconditionally:

1. **Cramer uniqueness for polar duality (`polar_unique_of_two_pts`, `pt_unique_of_two_polars`)**:
   any two distinct points `p ≠ q ∈ ℝ²` lying on a common polar line `⟨·, u⟩ = 1` have nonzero
   2x2 determinant `p 0 * q 1 - p 1 * q 0 ≠ 0` and uniquely determine `u`; by symmetry of the
   unit dot product, any two distinct polars `u ≠ v` determine at most one common point `p`.
2. **Exact star degree cap and global pair-packing (`polar_star_cap`, `polar_pair_packing`)**:
   every `p ∈ P` satisfies `3 * deg_U(p) ≤ |P| - 1`, and globally `12 * |U| ≤ |P| * (|P| - 1)`.
   This unconditionally closes every `1 / 12 ≤ η` with `N = 1`.
3. **Two-focus transverse pencil embedding (`polar_focal_web_bounds`)**:
   for any two distinct foci `p1 ≠ p2 ∈ P` with pencils `U1 = U ∩ p1`, `U2 = U ∩ p2` and
   non-focal intersection web `W = {p ∈ P \ {p1, p2} | ∃ u1 ≠ u2 ∈ U, inc p1 u1 ∧ inc p u1 ∧ inc p2 u2 ∧ inc p u2}`,
   every `p ∈ W` maps injectively to its unique focal-pencil pair `(u1, u2) ∈ U1 × U2`, yielding
   `W.card ≤ U1.card * U2.card`, `W.card ≤ 3 * U1.card`, `W.card ≤ 3 * U2.card`,
   `3 * U1.card ≤ P.card - 1`, and `3 * U2.card ≤ P.card - 1`.

For `0 < η < 1 / 12`, this splits the remaining regime into:
- `H1`: dense two-focus pencil-intersection extraction (`η ^ 2 * |P| ≤ |W|`) via exact 2-path
  incidence double-counting;
- `H2`: sparsity of unit dot-product configurations carrying a dense two-focus transverse pencil
  web `(p1, p2, U1, U2, W)` with 3-to-1 fiber caps, grid cap, and pair-packing conservation.
-/

namespace OMA.R_Erdos101_erdos_101_R8_H2_R3_H3_R1

open EuclideanGeometry Finset
open scoped BigOperators Classical

/-- Dense two-focus pencil-intersection extraction for minimum-degree 4-regular unit dot-product
configurations (`0 < η < 1 / 12`): there exist distinct `p1 ≠ p2 ∈ P` whose non-focal pencil
intersection web `W` has cardinality at least `η ^ 2 * |P|`. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 12 → ∃ N : ℕ,
    ∀ P U : Finset ℝ², N ≤ P.card →
      (∀ u ∈ U, (P.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)).card = 4) →
      (∀ p ∈ P, η * (P.card : ℝ) ≤
        (U.filter (fun u => p 0 * u 0 + p 1 * u 1 = 1)).card) →
      ∃ p1 ∈ P, ∃ p2 ∈ P, p1 ≠ p2 ∧
        η ^ 2 * (P.card : ℝ) ≤
          ((P.filter (fun p => p ≠ p1 ∧ p ≠ p2 ∧
            ∃ u1 ∈ U, ∃ u2 ∈ U, u1 ≠ u2 ∧
              p1 0 * u1 0 + p1 1 * u1 1 = 1 ∧ p 0 * u1 0 + p 1 * u1 1 = 1 ∧
              p2 0 * u2 0 + p2 1 * u2 1 = 1 ∧ p 0 * u2 0 + p 1 * u2 1 = 1)).card : ℝ)

/-- Sparsity of unit dot-product configurations (`0 < η < 1 / 12`) equipped with pair-packing
conservation and a dense two-focus transverse pencil web `(p1, p2, U1, U2, W)` obeying 3-to-1
fiber caps and the transverse grid cap `|W| ≤ |U1| * |U2|`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 12 → ∃ N : ℕ,
    ∀ (P U U1 U2 W : Finset ℝ²) (p1 p2 : ℝ²), N ≤ P.card →
      (∀ u : ℝ², (P.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)).card ≤ 4) →
      (∀ u ∈ U, (P.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)).card = 4) →
      (∀ p ∈ P, η * (P.card : ℝ) ≤
        (U.filter (fun u => p 0 * u 0 + p 1 * u 1 = 1)).card) →
      12 * U.card ≤ P.card * (P.card - 1) →
      p1 ∈ P → p2 ∈ P → p1 ≠ p2 →
      U1 = U.filter (fun u => p1 0 * u 0 + p1 1 * u 1 = 1) →
      U2 = U.filter (fun u => p2 0 * u 0 + p2 1 * u 1 = 1) →
      W ⊆ P → p1 ∉ W → p2 ∉ W →
      η ^ 2 * (P.card : ℝ) ≤ (W.card : ℝ) →
      W.card ≤ 3 * U1.card → W.card ≤ 3 * U2.card →
      3 * U1.card ≤ P.card - 1 → 3 * U2.card ≤ P.card - 1 →
      W.card ≤ U1.card * U2.card →
      (∀ p ∈ W, ∃ u1 ∈ U1, ∃ u2 ∈ U2, u1 ≠ u2 ∧
        p 0 * u1 0 + p 1 * u1 1 = 1 ∧ p 0 * u2 0 + p 1 * u2 1 = 1) →
      (U.card : ℝ) ≤ η * (P.card : ℝ) ^ 2

/-- Any two distinct points `p ≠ q ∈ ℝ²` lying on a common polar line `⟨·, u⟩ = 1` have nonzero
2x2 determinant `p 0 * q 1 - p 1 * q 0 ≠ 0` and uniquely determine `u`. -/
theorem polar_unique_of_two_pts {p q u v : ℝ²} (hpq : p ≠ q)
    (hpu : p 0 * u 0 + p 1 * u 1 = 1) (hqu : q 0 * u 0 + q 1 * u 1 = 1)
    (hpv : p 0 * v 0 + p 1 * v 1 = 1) (hqv : q 0 * v 0 + q 1 * v 1 = 1) : u = v := by
  have hdet : p 0 * q 1 - p 1 * q 0 ≠ 0 := by
    intro h0
    have hdiff0 : (p 0 - q 0) * u 0 + (p 1 - q 1) * u 1 = 0 := by linarith
    have h0eq : p 0 - q 0 = 0 := by
      have : (p 0 - q 0) * (p 0 * u 0 + p 1 * u 1) =
          p 0 * ((p 0 - q 0) * u 0 + (p 1 - q 1) * u 1) + (p 0 * q 1 - p 1 * q 0) * u 1 := by ring
      rw [hpu, hdiff0, h0] at this; linarith
    have h1eq : p 1 - q 1 = 0 := by
      have : (p 1 - q 1) * (p 0 * u 0 + p 1 * u 1) =
          p 1 * ((p 0 - q 0) * u 0 + (p 1 - q 1) * u 1) - (p 0 * q 1 - p 1 * q 0) * u 0 := by ring
      rw [hpu, hdiff0, h0] at this; linarith
    apply hpq
    ext i
    fin_cases i
    · change p 0 = q 0; linarith
    · change p 1 = q 1; linarith
  have hu0 : (p 0 * q 1 - p 1 * q 0) * (u 0 - v 0) = 0 := by
    have : (p 0 * q 1 - p 1 * q 0) * (u 0 - v 0) =
        q 1 * ((p 0 * u 0 + p 1 * u 1) - (p 0 * v 0 + p 1 * v 1)) -
        p 1 * ((q 0 * u 0 + q 1 * u 1) - (q 0 * v 0 + q 1 * v 1)) := by ring
    rw [hpu, hpv, hqu, hqv] at this; linarith
  have hu1 : (p 0 * q 1 - p 1 * q 0) * (u 1 - v 1) = 0 := by
    have : (p 0 * q 1 - p 1 * q 0) * (u 1 - v 1) =
        p 0 * ((q 0 * u 0 + q 1 * u 1) - (q 0 * v 0 + q 1 * v 1)) -
        q 0 * ((p 0 * u 0 + p 1 * u 1) - (p 0 * v 0 + p 1 * v 1)) := by ring
    rw [hpu, hpv, hqu, hqv] at this; linarith
  have e0 : u 0 - v 0 = 0 := (mul_eq_zero.mp hu0).resolve_left hdet
  have e1 : u 1 - v 1 = 0 := (mul_eq_zero.mp hu1).resolve_left hdet
  ext i
  fin_cases i
  · change u 0 = v 0; linarith
  · change u 1 = v 1; linarith

/-- By polar symmetry, any two distinct polars `u ≠ v` determine at most one common incident point. -/
theorem pt_unique_of_two_polars {p q u v : ℝ²} (huv : u ≠ v)
    (hpu : p 0 * u 0 + p 1 * u 1 = 1) (hpv : p 0 * v 0 + p 1 * v 1 = 1)
    (hqu : q 0 * u 0 + q 1 * u 1 = 1) (hqv : q 0 * v 0 + q 1 * v 1 = 1) : p = q :=
  polar_unique_of_two_pts huv
    (by linarith) (by linarith) (by linarith) (by linarith)

/-- Exact star degree cap `3 * deg_U(p) ≤ |P| - 1` for every `p ∈ P`. -/
theorem polar_star_cap {P U : Finset ℝ²}
    (hU4 : ∀ u ∈ U, (P.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)).card = 4)
    {p : ℝ²} (hp : p ∈ P) :
    3 * (U.filter (fun u => p 0 * u 0 + p 1 * u 1 = 1)).card ≤ P.card - 1 := by
  let Up := U.filter (fun u => p 0 * u 0 + p 1 * u 1 = 1)
  let fib : ℝ² → Finset ℝ² := fun u => (P.filter (fun r => r 0 * u 0 + r 1 * u 1 = 1)).erase p
  have hdisj : (Up : Set ℝ²).PairwiseDisjoint fib := by
    intro u1 hu1 u2 hu2 hne
    refine Finset.disjoint_left.mpr fun r hr1 hr2 => ?_
    obtain ⟨hrp, hr1'⟩ := Finset.mem_erase.mp hr1
    obtain ⟨_, hr2'⟩ := Finset.mem_erase.mp hr2
    exact hne (polar_unique_of_two_pts hrp
      (Finset.mem_filter.mp hr1').2 (Finset.mem_filter.mp hu1).2
      (Finset.mem_filter.mp hr2').2 (Finset.mem_filter.mp hu2).2)
  have hsub : Up.biUnion fib ⊆ P.erase p := by
    intro r hr
    obtain ⟨u, _, hru⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨hrp, hrP⟩ := Finset.mem_erase.mp hru
    exact Finset.mem_erase.mpr ⟨hrp, (Finset.mem_filter.mp hrP).1⟩
  have hcard3 : ∀ u ∈ Up, (fib u).card = 3 := by
    intro u hu
    obtain ⟨huU, hpu⟩ := Finset.mem_filter.mp hu
    dsimp only [fib]
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hpu⟩), hU4 u huU]
  calc
    3 * Up.card = ∑ _u ∈ Up, 3 := by simp [mul_comm]
    _ = ∑ u ∈ Up, (fib u).card := Finset.sum_congr rfl fun u hu => (hcard3 u hu).symm
    _ = (Up.biUnion fib).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (P.erase p).card := Finset.card_le_card hsub
    _ = P.card - 1 := Finset.card_erase_of_mem hp

/-- Global ordered-pair packing conservation: `12 * |U| ≤ |P| * (|P| - 1)`. -/
theorem polar_pair_packing {P U : Finset ℝ²}
    (hU4 : ∀ u ∈ U, (P.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)).card = 4) :
    12 * U.card ≤ P.card * (P.card - 1) := by
  have hsum_inc :
      ∑ p ∈ P, (U.filter (fun u => p 0 * u 0 + p 1 * u 1 = 1)).card = 4 * U.card := by
    calc
      ∑ p ∈ P, (U.filter (fun u => p 0 * u 0 + p 1 * u 1 = 1)).card
          = ∑ u ∈ U, (P.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)).card := by
            simp_rw [Finset.card_filter]; exact Finset.sum_comm
      _ = ∑ _u ∈ U, 4 := Finset.sum_congr rfl hU4
      _ = 4 * U.card := by simp [mul_comm]
  calc
    12 * U.card = 3 * (4 * U.card) := by ring
    _ = 3 * ∑ p ∈ P, (U.filter (fun u => p 0 * u 0 + p 1 * u 1 = 1)).card := by rw [hsum_inc]
    _ = ∑ p ∈ P, 3 * (U.filter (fun u => p 0 * u 0 + p 1 * u 1 = 1)).card := by
          rw [Finset.mul_sum]
    _ ≤ ∑ _p ∈ P, (P.card - 1) := Finset.sum_le_sum fun p hp => polar_star_cap hU4 hp
    _ = P.card * (P.card - 1) := by simp

/-- Transverse two-focus pencil bounds: 3-to-1 fiber caps and injective grid embedding
`|W| ≤ |U1| * |U2|`. -/
theorem polar_focal_web_bounds {P U : Finset ℝ²} {p1 p2 : ℝ²}
    (hU4 : ∀ u ∈ U, (P.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)).card = 4)
    (hp1 : p1 ∈ P) (hp2 : p2 ∈ P) :
    let U1 := U.filter (fun u => p1 0 * u 0 + p1 1 * u 1 = 1)
    let U2 := U.filter (fun u => p2 0 * u 0 + p2 1 * u 1 = 1)
    let W := P.filter (fun p => p ≠ p1 ∧ p ≠ p2 ∧
      ∃ u1 ∈ U, ∃ u2 ∈ U, u1 ≠ u2 ∧
        p1 0 * u1 0 + p1 1 * u1 1 = 1 ∧ p 0 * u1 0 + p 1 * u1 1 = 1 ∧
        p2 0 * u2 0 + p2 1 * u2 1 = 1 ∧ p 0 * u2 0 + p 1 * u2 1 = 1)
    W.card ≤ 3 * U1.card ∧ W.card ≤ 3 * U2.card ∧ W.card ≤ U1.card * U2.card := by
  intro U1 U2 W
  have hW_cap1 : W.card ≤ 3 * U1.card := by
    have hsub : W ⊆ U1.biUnion (fun u => (P.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)).erase p1) := by
      intro p hp
      obtain ⟨hpP, hp_ne1, _, u1, hu1U, _, _, _, hp1u1, hpu1, _, _⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_biUnion.mpr ⟨u1, Finset.mem_filter.mpr ⟨hu1U, hp1u1⟩,
        Finset.mem_erase.mpr ⟨hp_ne1, Finset.mem_filter.mpr ⟨hpP, hpu1⟩⟩⟩
    calc
      W.card ≤ (U1.biUnion (fun u => (P.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)).erase p1)).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ u ∈ U1, ((P.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)).erase p1).card :=
        Finset.card_biUnion_le
      _ = ∑ _u ∈ U1, 3 := Finset.sum_congr rfl fun u hu => by
        obtain ⟨huU, hp1u⟩ := Finset.mem_filter.mp hu
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp1, hp1u⟩), hU4 u huU]
      _ = 3 * U1.card := by simp [mul_comm]
  have hW_cap2 : W.card ≤ 3 * U2.card := by
    have hsub : W ⊆ U2.biUnion (fun u => (P.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)).erase p2) := by
      intro p hp
      obtain ⟨hpP, _, hp_ne2, _, _, u2, hu2U, _, _, _, hp2u2, hpu2⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_biUnion.mpr ⟨u2, Finset.mem_filter.mpr ⟨hu2U, hp2u2⟩,
        Finset.mem_erase.mpr ⟨hp_ne2, Finset.mem_filter.mpr ⟨hpP, hpu2⟩⟩⟩
    calc
      W.card ≤ (U2.biUnion (fun u => (P.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)).erase p2)).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ u ∈ U2, ((P.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)).erase p2).card :=
        Finset.card_biUnion_le
      _ = ∑ _u ∈ U2, 3 := Finset.sum_congr rfl fun u hu => by
        obtain ⟨huU, hp2u⟩ := Finset.mem_filter.mp hu
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp2, hp2u⟩), hU4 u huU]
      _ = 3 * U2.card := by simp [mul_comm]
  have hW_grid : W.card ≤ U1.card * U2.card := by
    have hex : ∀ p ∈ W, ∃ pair : ℝ² × ℝ², pair ∈ U1 ×ˢ U2 ∧ pair.1 ≠ pair.2 ∧
        p 0 * pair.1 0 + p 1 * pair.1 1 = 1 ∧ p 0 * pair.2 0 + p 1 * pair.2 1 = 1 := by
      intro p hp
      obtain ⟨_, _, _, u1, hu1U, u2, hu2U, hne, hp1u1, hpu1, hp2u2, hpu2⟩ := Finset.mem_filter.mp hp
      exact ⟨(u1, u2), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hu1U, hp1u1⟩,
        Finset.mem_filter.mpr ⟨hu2U, hp2u2⟩⟩, hne, hpu1, hpu2⟩
    let emb : ℝ² → ℝ² × ℝ² := fun p => if h : p ∈ W then (hex p h).choose else (0, 0)
    have hemb_mem : ∀ p ∈ W, emb p ∈ U1 ×ˢ U2 := by
      intro p hp; simp only [emb, dif_pos hp]; exact (hex p hp).choose_spec.1
    have hemb_inj : Set.InjOn emb (W : Set ℝ²) := by
      intro p hp0 q hq0 hpq
      have hp : p ∈ W := Finset.mem_coe.mp hp0
      have hq : q ∈ W := Finset.mem_coe.mp hq0
      have sp := (hex p hp).choose_spec
      have sq := (hex q hq).choose_spec
      have hne : (emb p).1 ≠ (emb p).2 := by simp only [emb, dif_pos hp]; exact sp.2.1
      have hp1' : p 0 * (emb p).1 0 + p 1 * (emb p).1 1 = 1 := by
        simp only [emb, dif_pos hp]; exact sp.2.2.1
      have hp2' : p 0 * (emb p).2 0 + p 1 * (emb p).2 1 = 1 := by
        simp only [emb, dif_pos hp]; exact sp.2.2.2
      have hq1' : q 0 * (emb p).1 0 + q 1 * (emb p).1 1 = 1 := by
        rw [hpq]; simp only [emb, dif_pos hq]; exact sq.2.2.1
      have hq2' : q 0 * (emb p).2 0 + q 1 * (emb p).2 1 = 1 := by
        rw [hpq]; simp only [emb, dif_pos hq]; exact sq.2.2.2
      exact pt_unique_of_two_polars hne hp1' hp2' hq1' hq2'
    rw [← Finset.card_image_of_injOn hemb_inj, ← Finset.card_product]
    refine Finset.card_le_card fun pair hpair => ?_
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hpair
    exact hemb_mem p hp
  exact ⟨hW_cap1, hW_cap2, hW_grid⟩

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R8_H2_R3.H3 := by
  intro h1 h2 η hη
  by_cases hbig : 1 / 12 ≤ η
  · refine ⟨1, fun P U _ _ hU4 _ => ?_⟩
    have hpack := polar_pair_packing hU4
    have hle_sq : 12 * U.card ≤ P.card * P.card :=
      hpack.trans (Nat.mul_le_mul_left P.card (Nat.sub_le P.card 1))
    have hR : (12 : ℝ) * (U.card : ℝ) ≤ (P.card : ℝ) ^ 2 := by
      have : ((12 * U.card : ℕ) : ℝ) ≤ ((P.card * P.card : ℕ) : ℝ) := by exact_mod_cast hle_sq
      push_cast at this
      nlinarith
    have hPsq : (0 : ℝ) ≤ (P.card : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  · have hη12 : η < 1 / 12 := not_le.mp hbig
    obtain ⟨N1, hN1⟩ := h1 η hη hη12
    obtain ⟨N2, hN2⟩ := h2 η hη hη12
    refine ⟨max N1 N2, fun P U hN hle4 hU4 hmindeg => ?_⟩
    have hpack := polar_pair_packing hU4
    obtain ⟨p1, hp1, p2, hp2, hp12, hWcard⟩ := hN1 P U ((le_max_left N1 N2).trans hN) hU4 hmindeg
    set U1 := U.filter (fun u => p1 0 * u 0 + p1 1 * u 1 = 1)
    set U2 := U.filter (fun u => p2 0 * u 0 + p2 1 * u 1 = 1)
    set W := P.filter (fun p => p ≠ p1 ∧ p ≠ p2 ∧
      ∃ u1 ∈ U, ∃ u2 ∈ U, u1 ≠ u2 ∧
        p1 0 * u1 0 + p1 1 * u1 1 = 1 ∧ p 0 * u1 0 + p 1 * u1 1 = 1 ∧
        p2 0 * u2 0 + p2 1 * u2 1 = 1 ∧ p 0 * u2 0 + p 1 * u2 1 = 1)
    obtain ⟨hcap1, hcap2, hgrid⟩ := polar_focal_web_bounds hU4 hp1 hp2
    have hstar1 : 3 * U1.card ≤ P.card - 1 := polar_star_cap hU4 hp1
    have hstar2 : 3 * U2.card ≤ P.card - 1 := polar_star_cap hU4 hp2
    have hWp1 : p1 ∉ W := fun h => (Finset.mem_filter.mp h).2.1 rfl
    have hWp2 : p2 ∉ W := fun h => (Finset.mem_filter.mp h).2.2.1 rfl
    have hWprop : ∀ p ∈ W, ∃ u1 ∈ U1, ∃ u2 ∈ U2, u1 ≠ u2 ∧
        p 0 * u1 0 + p 1 * u1 1 = 1 ∧ p 0 * u2 0 + p 1 * u2 1 = 1 := by
      intro p hp
      obtain ⟨_, _, _, u1, hu1, u2, hu2, hne, hp1u1, hpu1, hp2u2, hpu2⟩ := Finset.mem_filter.mp hp
      exact ⟨u1, Finset.mem_filter.mpr ⟨hu1, hp1u1⟩, u2, Finset.mem_filter.mpr ⟨hu2, hp2u2⟩,
        hne, hpu1, hpu2⟩
    exact hN2 P U U1 U2 W p1 p2 ((le_max_right N1 N2).trans hN) hle4 hU4 hmindeg hpack
      hp1 hp2 hp12 rfl rfl (Finset.filter_subset _ P) hWp1 hWp2 hWcard
      hcap1 hcap2 hstar1 hstar2 hgrid hWprop

end OMA.R_Erdos101_erdos_101_R8_H2_R3_H3_R1
