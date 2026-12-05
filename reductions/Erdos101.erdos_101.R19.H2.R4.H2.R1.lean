import OMAReductions.R_Erdos101_erdos_101_R19_H2_R4
import Mathlib.Tactic

/-!
# Ray-Injective `K_{2, 2, W'}` Book Thinning and Four-Pole Disjoint Satellite Pools (`R19.H2.R4.H2.R1`)

Reduces `OMA.R_Erdos101_erdos_101_R19_H2_R4.H2` (non-existence of a linear-sized `K_{2, 2, W}`
rich-triangle book with four-point base lines and at-most-3 apex occupancy per pole ray) by
unconditionally proving inside this reduction:

1. **Distinct pole-ray isolation (`pole_ray_inter_eq_pole`)**: whenever `z2 ∉ line[ℝ, p, z1]` for
   a pole `p ∉ W'`, the rays `line[ℝ, p, z1]` and `line[ℝ, p, z2]` meet strictly in `{p}`.
2. **Exact two-point satellite pairs (`ray_satellites_spec`)**: for every `p ∈ {x0, x1, y0, y1}`
   and `z ∈ W'` in a ray-injective apex set `W' ⊆ S \ {x0, x1, y0, y1}`, the satellite pair
   `sat p z = ((S.filter (· ∈ line[ℝ, p, z])).erase p).erase z` has exact size `2` and lies
   entirely in `S \ insert p W'`.
3. **Cross-pole apex ray disjointness (`ray_satellites_disjoint_of_noncollinear`)**: for every
   `x ∈ {x0, x1}`, `y ∈ {y0, y1}`, and `z ∈ W'`, `¬ Collinear ℝ {x, y, z}` implies
   `z ∉ line[ℝ, x, y]` and `Disjoint (sat x z) (sat y z)`.
4. **Four-pole disjoint satellite pool decomposition (`pole_satellite_pool_spec`)**: for each of
   the four poles `p ∈ {x0, x1, y0, y1}`, the satellite pairs `sat p z` (`z ∈ W'`) are pairwise
   disjoint, so their union `U_p = W'.biUnion (sat p) ⊆ S \ insert p W'` has exact cardinality
   `2 * W'.card`, forcing the sharp global packing bound `3 * W'.card + 1 ≤ S.card`.

This splits `OMA.R_Erdos101_erdos_101_R19_H2_R4.H2` into:
- `H1`: standalone four-pole ray-injective subset extraction (`W' ⊆ W`, `W.card ≤ 9 * W'.card`,
  every pole ray through `W'` hits `W'` in only one point);
- `H2`: non-existence of a linear-sized ray-injective `K_{2, 2, W'}` rich-triangle book equipped
  with `3 * W'.card + 1 ≤ S.card`, pairwise disjoint cross-pole satellite pairs, and all four
  exact `2 * W'.card`-element disjoint satellite pools `Ux0, Ux1, Uy0, Uy1 ⊆ S \ insert p W'`.
-/

namespace OMA.R_Erdos101_erdos_101_R19_H2_R4_H2_R1

open EuclideanGeometry
open scoped Classical Finset
open OMA.R_Erdos101_erdos_101_R19_H2_R4 (collinear_of_mem_line four_line_filter_card)

/-- Four-pole ray-injective subset extraction: given `W ⊆ ℝ²` disjoint from four poles
`x0, x1, y0, y1` such that every ray `line[ℝ, p, z]` (`p ∈ {x0, x1, y0, y1}`, `z ∈ W`) meets `W`
in at most `3` points, extract `W' ⊆ W` with `W.card ≤ 9 * W'.card` such that no two distinct
points of `W'` lie on a common ray through any of the four poles. -/
def H1 : Prop :=
  ∀ (W : Finset ℝ²) (x0 x1 y0 y1 : ℝ²),
    x0 ∉ W → x1 ∉ W → y0 ∉ W → y1 ∉ W →
    (∀ p ∈ ({x0, x1, y0, y1} : Finset ℝ²), ∀ z ∈ W,
      (W.filter (fun w => w ∈ line[ℝ, p, z])).card ≤ 3) →
    ∃ W' : Finset ℝ², W' ⊆ W ∧ W.card ≤ 9 * W'.card ∧
      ∀ p ∈ ({x0, x1, y0, y1} : Finset ℝ²), ∀ z1 ∈ W', ∀ z2 ∈ W',
        z1 ≠ z2 → z2 ∉ line[ℝ, p, z1]

/-- Core: no sufficiently large five-free planar set `S ⊆ ℝ²` admits a linear-sized ray-injective
`K_{2, 2, W'}` rich-triangle book equipped with `3 * W'.card + 1 ≤ S.card`, disjoint cross-pole
satellite pairs, and four exact `2 * W'.card`-element satellite pools `Ux0, Ux1, Uy0, Uy1`. -/
def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ,
  ∀ (S W' Ux0 Ux1 Uy0 Uy1 : Finset ℝ²) (x0 x1 y0 y1 : ℝ²),
  let P : Finset ℝ² := {x0, x1, y0, y1}
  let sat (p z : ℝ²) : Finset ℝ² := ((S.filter (fun q => q ∈ line[ℝ, p, z])).erase p).erase z
  N ≤ S.card →
  NonCollinearFor 5 (S : Set ℝ²) →
  x0 ∈ S → x1 ∈ S → y0 ∈ S → y1 ∈ S →
  x0 ≠ x1 → x0 ≠ y0 → x0 ≠ y1 → x1 ≠ y0 → x1 ≠ y1 → y0 ≠ y1 →
  W' ⊆ S → x0 ∉ W' → x1 ∉ W' → y0 ∉ W' → y1 ∉ W' →
  ρ * (S.card : ℝ) ≤ W'.card → 3 * W'.card + 1 ≤ S.card →
  line[ℝ, x0, y0] ∈ linesWithPointsFor 4 (S : Set ℝ²) →
  line[ℝ, x0, y1] ∈ linesWithPointsFor 4 (S : Set ℝ²) →
  line[ℝ, x1, y0] ∈ linesWithPointsFor 4 (S : Set ℝ²) →
  line[ℝ, x1, y1] ∈ linesWithPointsFor 4 (S : Set ℝ²) →
  (∀ p ∈ P, ∀ z1 ∈ W', ∀ z2 ∈ W', z1 ≠ z2 → z2 ∉ line[ℝ, p, z1]) →
  (∀ x ∈ ({x0, x1} : Finset ℝ²), ∀ y ∈ ({y0, y1} : Finset ℝ²), ∀ z ∈ W',
    ¬ Collinear ℝ ({x, y, z} : Set ℝ²) ∧
    z ∉ line[ℝ, x, y] ∧
    line[ℝ, x, z] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, y, z] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    (sat x z).card = 2 ∧ (sat y z).card = 2 ∧
    Disjoint (sat x z) (sat y z)) →
  Ux0 = W'.biUnion (sat x0) → Ux1 = W'.biUnion (sat x1) →
  Uy0 = W'.biUnion (sat y0) → Uy1 = W'.biUnion (sat y1) →
  Ux0 ⊆ S \ insert x0 W' → Ux1 ⊆ S \ insert x1 W' →
  Uy0 ⊆ S \ insert y0 W' → Uy1 ⊆ S \ insert y1 W' →
  Ux0.card = 2 * W'.card → Ux1.card = 2 * W'.card →
  Uy0.card = 2 * W'.card → Uy1.card = 2 * W'.card →
  False

/-- Distinct rays through a common pole `p` intersect only at `p`. -/
lemma pole_ray_inter_eq_pole {p z1 z2 q : ℝ²}
    (hnot : z2 ∉ line[ℝ, p, z1])
    (hq1 : q ∈ line[ℝ, p, z1]) (hq2 : q ∈ line[ℝ, p, z2]) : q = p := by
  by_contra hqp
  have hp1 : p ∈ line[ℝ, p, z1] := left_mem_affineSpan_pair ℝ p z1
  have hp2 : p ∈ line[ℝ, p, z2] := left_mem_affineSpan_pair ℝ p z2
  have e1 : line[ℝ, q, p] = line[ℝ, p, z1] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hq1 hp1 hqp
  have e2 : line[ℝ, q, p] = line[ℝ, p, z2] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hq2 hp2 hqp
  have hz2 : z2 ∈ line[ℝ, p, z1] := e1 ▸ e2.symm ▸ right_mem_affineSpan_pair ℝ p z2
  exact hnot hz2

/-- Two rays `line[ℝ, x, z]` and `line[ℝ, y, z]` of a non-collinear triple `{x, y, z}` meet
strictly at `z`. -/
lemma ray_inter_eq_apex {x y z q : ℝ²}
    (hnc : ¬ Collinear ℝ ({x, y, z} : Set ℝ²))
    (hq1 : q ∈ line[ℝ, x, z]) (hq2 : q ∈ line[ℝ, y, z]) : q = z := by
  by_contra hqz
  have hz1 : z ∈ line[ℝ, x, z] := right_mem_affineSpan_pair ℝ x z
  have hz2 : z ∈ line[ℝ, y, z] := right_mem_affineSpan_pair ℝ y z
  have e1 : line[ℝ, q, z] = line[ℝ, x, z] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hq1 hz1 hqz
  have e2 : line[ℝ, q, z] = line[ℝ, y, z] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hq2 hz2 hqz
  have hx_yz : x ∈ line[ℝ, y, z] := e2 ▸ e1.symm ▸ left_mem_affineSpan_pair ℝ x z
  have hcol : Collinear ℝ ({y, z, x} : Set ℝ²) := collinear_of_mem_line hx_yz
  have hset : ({y, z, x} : Set ℝ²) = {x, y, z} := by ext r; simp; tauto
  rw [hset] at hcol
  exact hnc hcol

/-- A non-collinear apex `z` cannot lie on the base line `line[ℝ, x, y]`, and its satellite pairs
along `line[ℝ, x, z]` and `line[ℝ, y, z]` are disjoint. -/
lemma ray_satellites_disjoint_of_noncollinear {S : Finset ℝ²} {x y z : ℝ²}
    (hnc : ¬ Collinear ℝ ({x, y, z} : Set ℝ²)) :
    z ∉ line[ℝ, x, y] ∧
    Disjoint
      (((S.filter (fun q => q ∈ line[ℝ, x, z])).erase x).erase z)
      (((S.filter (fun q => q ∈ line[ℝ, y, z])).erase y).erase z) := by
  refine ⟨fun hz => hnc (collinear_of_mem_line hz), ?_⟩
  refine Finset.disjoint_left.mpr fun q hq1 hq2 => ?_
  have hqz : q ≠ z := (Finset.mem_erase.mp hq1).1
  have hqL1 : q ∈ line[ℝ, x, z] :=
    (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hq1).2).2).2
  have hqL2 : q ∈ line[ℝ, y, z] :=
    (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hq2).2).2).2
  exact hqz (ray_inter_eq_apex hnc hqL1 hqL2)

/-- Exact size `2` and membership in `S \ insert p W'` for each satellite pair on a ray-injective
four-point ray `line[ℝ, p, z]`. -/
lemma ray_satellites_spec {S W' : Finset ℝ²} {p z : ℝ²}
    (hpS : p ∈ S) (hW'S : W' ⊆ S) (hpW' : p ∉ W') (hzW' : z ∈ W')
    (hL : line[ℝ, p, z] ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hinj : ∀ z2 ∈ W', z ≠ z2 → z2 ∉ line[ℝ, p, z]) :
    (((S.filter (fun q => q ∈ line[ℝ, p, z])).erase p).erase z).card = 2 ∧
    (((S.filter (fun q => q ∈ line[ℝ, p, z])).erase p).erase z) ⊆ S \ insert p W' := by
  let B := S.filter (fun q => q ∈ line[ℝ, p, z])
  have hB4 : B.card = 4 := four_line_filter_card hL
  have hpz : p ≠ z := fun h => hpW' (h ▸ hzW')
  have hpB : p ∈ B := Finset.mem_filter.mpr ⟨hpS, left_mem_affineSpan_pair ℝ p z⟩
  have hzB : z ∈ B := Finset.mem_filter.mpr ⟨hW'S hzW', right_mem_affineSpan_pair ℝ p z⟩
  have hzB' : z ∈ B.erase p := Finset.mem_erase.mpr ⟨hpz.symm, hzB⟩
  have hcard : ((B.erase p).erase z).card = 2 := by
    rw [Finset.card_erase_of_mem hzB', Finset.card_erase_of_mem hpB, hB4]
  refine ⟨hcard, ?_⟩
  intro q hq
  obtain ⟨hqz, hq_ep⟩ := Finset.mem_erase.mp hq
  obtain ⟨hqp, hqB⟩ := Finset.mem_erase.mp hq_ep
  obtain ⟨hqS, hqL⟩ := Finset.mem_filter.mp hqB
  refine Finset.mem_sdiff.mpr ⟨hqS, ?_⟩
  intro hmem
  rcases Finset.mem_insert.mp hmem with rfl | hqW'
  · exact hqp rfl
  · exact hinj q hqW' hqz.symm hqL

/-- Exact disjoint satellite pool decomposition for a pole `p`: the union of all `|W'|` satellite
pairs `sat p z` (`z ∈ W'`) lies inside `S \ insert p W'`, has exact cardinality `2 * W'.card`,
and forces `3 * W'.card + 1 ≤ S.card`. -/
lemma pole_satellite_pool_spec {S W' : Finset ℝ²} {p : ℝ²}
    (hpS : p ∈ S) (hW'S : W' ⊆ S) (hpW' : p ∉ W')
    (hL : ∀ z ∈ W', line[ℝ, p, z] ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hinj : ∀ z1 ∈ W', ∀ z2 ∈ W', z1 ≠ z2 → z2 ∉ line[ℝ, p, z1]) :
    let sat (z : ℝ²) : Finset ℝ² := ((S.filter (fun q => q ∈ line[ℝ, p, z])).erase p).erase z
    W'.biUnion sat ⊆ S \ insert p W' ∧
    (W'.biUnion sat).card = 2 * W'.card ∧
    3 * W'.card + 1 ≤ S.card := by
  intro sat
  have hspec : ∀ z ∈ W', (sat z).card = 2 ∧ sat z ⊆ S \ insert p W' :=
    fun z hz => ray_satellites_spec hpS hW'S hpW' hz (hL z hz) (fun z2 hz2 hne => hinj z hz z2 hz2 hne)
  have hsub : W'.biUnion sat ⊆ S \ insert p W' :=
    Finset.biUnion_subset.mpr fun z hz => (hspec z hz).2
  have hdisj_sat : (W' : Set ℝ²).PairwiseDisjoint sat := by
    intro z1 hz1 z2 hz2 hne
    refine Finset.disjoint_left.mpr fun q hq1 hq2 => ?_
    have hqp : q ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hq1).2).1
    have hqL1 : q ∈ line[ℝ, p, z1] :=
      (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hq1).2).2).2
    have hqL2 : q ∈ line[ℝ, p, z2] :=
      (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hq2).2).2).2
    exact hqp (pole_ray_inter_eq_pole (hinj z1 hz1 z2 hz2 hne) hqL1 hqL2)
  have hcard : (W'.biUnion sat).card = 2 * W'.card := by
    calc
      (W'.biUnion sat).card = ∑ z ∈ W', (sat z).card := Finset.card_biUnion hdisj_sat
      _ = ∑ _z ∈ W', 2 := Finset.sum_congr rfl fun z hz => (hspec z hz).1
      _ = 2 * W'.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hdisj_pool : Disjoint (W'.biUnion sat) (insert p W') :=
    Finset.disjoint_left.mpr fun q hq hq2 => (Finset.mem_sdiff.mp (hsub hq)).2 hq2
  have hunion_sub : W'.biUnion sat ∪ insert p W' ⊆ S :=
    Finset.union_subset (hsub.trans Finset.sdiff_subset) (Finset.insert_subset hpS hW'S)
  have hpack : 3 * W'.card + 1 ≤ S.card := by
    have hle := Finset.card_le_card hunion_sub
    rw [Finset.card_union_of_disjoint hdisj_pool, hcard, Finset.card_insert_of_notMem hpW'] at hle
    omega
  exact ⟨hsub, hcard, hpack⟩

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R19_H2_R4.H2 := by
  intro h1 h2 δ hδ
  have hρ : (0 : ℝ) < δ / 9 := by positivity
  obtain ⟨N, hrefute⟩ := h2 (δ / 9) hρ
  refine ⟨N, ?_⟩
  intro S W x0 x1 y0 y1 hN hS5 hx0S hx1S hy0S hy1S
    hx01 hx0y0 hx0y1 hx1y0 hx1y1 hy01 hWS hx0W hx1W hy0W hy1W hWdense
    h00 h01 h10 h11 hbook
  have hcap : ∀ p ∈ ({x0, x1, y0, y1} : Finset ℝ²), ∀ z ∈ W,
      (W.filter (fun w => w ∈ line[ℝ, p, z])).card ≤ 3 := by
    intro p hp z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with hp | hp | hp | hp
    · rw [hp]; exact (hbook x0 (by simp) y0 (by simp) z hz).2.2.2.1
    · rw [hp]; exact (hbook x1 (by simp) y0 (by simp) z hz).2.2.2.1
    · rw [hp]; exact (hbook x0 (by simp) y0 (by simp) z hz).2.2.2.2.1
    · rw [hp]; exact (hbook x0 (by simp) y1 (by simp) z hz).2.2.2.2.1
  obtain ⟨W', hW'W, hWcard_le, hinj⟩ := h1 W x0 x1 y0 y1 hx0W hx1W hy0W hy1W hcap
  have hW'S : W' ⊆ S := hW'W.trans hWS
  have hx0W' : x0 ∉ W' := fun h => hx0W (hW'W h)
  have hx1W' : x1 ∉ W' := fun h => hx1W (hW'W h)
  have hy0W' : y0 ∉ W' := fun h => hy0W (hW'W h)
  have hy1W' : y1 ∉ W' := fun h => hy1W (hW'W h)
  have hW'dense : (δ / 9) * (S.card : ℝ) ≤ (W'.card : ℝ) := by
    have h9 : (W.card : ℝ) ≤ 9 * (W'.card : ℝ) := by exact_mod_cast hWcard_le
    linarith
  let sat : ℝ² → ℝ² → Finset ℝ² :=
    fun p z => ((S.filter (fun q => q ∈ line[ℝ, p, z])).erase p).erase z
  obtain ⟨hUx0_sub, hUx0_card, hpack⟩ := pole_satellite_pool_spec hx0S hW'S hx0W'
    (fun z hz => (hbook x0 (by simp) y0 (by simp) z (hW'W hz)).2.1)
    (fun z1 hz1 z2 hz2 hne => hinj x0 (by simp) z1 hz1 z2 hz2 hne)
  obtain ⟨hUx1_sub, hUx1_card, _⟩ := pole_satellite_pool_spec hx1S hW'S hx1W'
    (fun z hz => (hbook x1 (by simp) y0 (by simp) z (hW'W hz)).2.1)
    (fun z1 hz1 z2 hz2 hne => hinj x1 (by simp) z1 hz1 z2 hz2 hne)
  obtain ⟨hUy0_sub, hUy0_card, _⟩ := pole_satellite_pool_spec hy0S hW'S hy0W'
    (fun z hz => (hbook x0 (by simp) y0 (by simp) z (hW'W hz)).2.2.1)
    (fun z1 hz1 z2 hz2 hne => hinj y0 (by simp) z1 hz1 z2 hz2 hne)
  obtain ⟨hUy1_sub, hUy1_card, _⟩ := pole_satellite_pool_spec hy1S hW'S hy1W'
    (fun z hz => (hbook x0 (by simp) y1 (by simp) z (hW'W hz)).2.2.1)
    (fun z1 hz1 z2 hz2 hne => hinj y1 (by simp) z1 hz1 z2 hz2 hne)
  have hbook' : ∀ x ∈ ({x0, x1} : Finset ℝ²), ∀ y ∈ ({y0, y1} : Finset ℝ²), ∀ z ∈ W',
      ¬ Collinear ℝ ({x, y, z} : Set ℝ²) ∧
      z ∉ line[ℝ, x, y] ∧
      line[ℝ, x, z] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, y, z] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      (sat x z).card = 2 ∧ (sat y z).card = 2 ∧
      Disjoint (sat x z) (sat y z) := by
    intro x hx y hy z hz
    obtain ⟨hnc, hLxz, hLyz, _, _, _⟩ := hbook x hx y hy z (hW'W hz)
    obtain ⟨hznotxy, hdisjxy⟩ := ray_satellites_disjoint_of_noncollinear (S := S) hnc
    have hxS : x ∈ S := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hyS : y ∈ S := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> assumption
    have hxW' : x ∉ W' := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hyW' : y ∉ W' := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> assumption
    have hxP : x ∈ ({x0, x1, y0, y1} : Finset ℝ²) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl <;> simp
    have hyP : y ∈ ({x0, x1, y0, y1} : Finset ℝ²) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢
      rcases hy with rfl | rfl <;> simp
    have hsx : (sat x z).card = 2 :=
      (ray_satellites_spec hxS hW'S hxW' hz hLxz (fun z2 hz2 hne => hinj x hxP z hz z2 hz2 hne)).1
    have hsy : (sat y z).card = 2 :=
      (ray_satellites_spec hyS hW'S hyW' hz hLyz (fun z2 hz2 hne => hinj y hyP z hz z2 hz2 hne)).1
    exact ⟨hnc, hznotxy, hLxz, hLyz, hsx, hsy, hdisjxy⟩
  exact hrefute S W' (W'.biUnion (sat x0)) (W'.biUnion (sat x1))
    (W'.biUnion (sat y0)) (W'.biUnion (sat y1)) x0 x1 y0 y1
    hN hS5 hx0S hx1S hy0S hy1S hx01 hx0y0 hx0y1 hx1y0 hx1y1 hy01
    hW'S hx0W' hx1W' hy0W' hy1W' hW'dense hpack h00 h01 h10 h11 hinj hbook'
    rfl rfl rfl rfl hUx0_sub hUx1_sub hUy0_sub hUy1_sub
    hUx0_card hUx1_card hUy0_card hUy1_card

end OMA.R_Erdos101_erdos_101_R19_H2_R4_H2_R1
