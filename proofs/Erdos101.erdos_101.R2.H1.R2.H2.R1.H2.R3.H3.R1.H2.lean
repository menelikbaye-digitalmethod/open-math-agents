import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R1_H2_R3_H3_R1
import Mathlib

/-!
# Cubic energy of weighted four-point lines

Write x,y,z for the three marks on a selected line and d=Q(z)-P(y). Ordered
pairs of z-endpoints with many common y-neighbours determine rich projective
directions. A dual affine chart and the Szemerédi–Trotter bound show there
are only linearly many such directions. Wedges with the same direction and
the same two x-marks give balanced two-by-two minors of the d table.
Cauchy–Schwarz and a pinned corner yield d=r(y)h(x) on a dense family.

Each y-row then gives a partial homothety between two finite sets of lifts.
Pairs of rows sharing many inputs and outputs generate two small collections
of rich quotients. The no-five-collinear condition bounds the number of
witnesses for fixed nontranslation quotients. Hence linearly many rich
rows have the same scale. On them the weighted difference depends only
on x, and a final Cauchy–Schwarz inequality gives cubic energy.

The marked configuration is from Paul Erdős's four-point-line problem. The
mathematical idea of dense marked wedges appears in Alfred Melson's earlier
proof of a different step (PR 49833). Its use for the registered weights was
checked independently by the assigned teammate in note 299631. All the
weighted wedge, projective incidence, quotient and energy arguments below
were implemented for this proof. The planar incidence theorem of Endre
Szemerédi and William Trotter is from Javi Soto's Apache-2.0 implementation,
PR 2759 (commit 48bf328c4627b276ac174f643aa2ef1d4d3d33cc). The mathematical
rich-line implication is also related to the work of György Elekes.
-/

-- uses note #299631

/- # Beck–Szemerédi–Trotter: a linear lower bound for blocking all determined lines

We prove the crossing inequality by finite sampling, realize planar drawings as grid minors,
and sum the rich-line bound over multiplicity thresholds. Credit: Javi Soto. -/

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
/- The following incidence API is from FormalConjectures/ErdosProblems/211.lean. -/
namespace Erdos211

open EuclideanGeometry Filter

open scoped Classical in
/-- Distinct lines containing two distinct points of the configuration. -/
noncomputable def determinedLines (s : Finset ℝ²) : Finset (AffineSubspace ℝ ℝ²) :=
  s.offDiag.image fun p => line[ℝ, p.1, p.2]

/-- Membership means that two distinct points of the configuration generate the line. -/
theorem mem_determinedLines {s : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} :
    L ∈ determinedLines s ↔ ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ line[ℝ, a, b] = L := by
  classical
  simp only [determinedLines, Finset.mem_image, Finset.mem_offDiag]
  aesop

/-- A span of two distinct points is a geometric line. -/
theorem isLine_pair {a b : ℝ²} (hab : a ≠ b) : IsLine (line[ℝ, a, b]) := by
  unfold IsLine
  rw [direction_affineSpan, vectorSpan_pair]
  exact finrank_span_singleton (vsub_ne_zero.mpr hab)

/-- Two distinct points on a geometric line span the whole line. -/
theorem line_pair_eq {a b : ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : IsLine L) (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    line[ℝ, a, b] = L := by
  apply (AffineSubspace.eq_iff_direction_eq_of_mem (left_mem_affineSpan_pair ℝ a b) ha).mpr
  apply Submodule.eq_of_le_of_finrank_eq
  · exact AffineSubspace.direction_le (affineSpan_pair_le_of_mem_of_mem ha hb)
  · exact (isLine_pair hab).trans hL.symm

/-- Every determined line is one-dimensional. -/
theorem isLine_of_mem_determinedLines {s : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ determinedLines s) : IsLine L := by
  obtain ⟨a, _, b, _, hab, rfl⟩ := mem_determinedLines.mp hL
  exact isLine_pair hab

/-- The finite image counts precisely all geometric lines containing at least two points. -/
theorem determinedLines_eq {s : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} :
    L ∈ determinedLines s ↔ IsLine L ∧ 2 ≤ ((s : Set ℝ²) ∩ (L : Set ℝ²)).ncard := by
  classical
  have hcard : ((s : Set ℝ²) ∩ (L : Set ℝ²)).ncard =
      (s.filter fun p => p ∈ L).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext p
    simp
  rw [hcard]
  constructor
  · intro h
    obtain ⟨a, ha, b, hb, hab, heq⟩ := mem_determinedLines.mp h
    refine ⟨isLine_of_mem_determinedLines h, ?_⟩
    apply Nat.succ_le_iff.mpr
    apply Finset.one_lt_card.mpr
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, heq ▸ left_mem_affineSpan_pair ℝ a b⟩,
      b, Finset.mem_filter.mpr ⟨hb, heq ▸ right_mem_affineSpan_pair ℝ a b⟩, hab⟩
  · rintro ⟨hL, hcard⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (Nat.lt_of_succ_le hcard)
    exact mem_determinedLines.mpr ⟨a, (Finset.mem_filter.mp ha).1,
      b, (Finset.mem_filter.mp hb).1,
      hab, line_pair_eq hL (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hab⟩

open scoped Classical in
/-- The fiber over a geometric line consists of the ordered pairs of distinct incident points. -/
theorem pair_fiber_eq {s : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} (hL : IsLine L) :
    (s.offDiag.filter fun p => line[ℝ, p.1, p.2] = L) =
      (s.filter fun p => p ∈ L).offDiag := by
  classical
  ext p
  simp only [Finset.mem_filter, Finset.mem_offDiag]
  constructor
  · rintro ⟨⟨ha, hb, hab⟩, heq⟩
    exact ⟨⟨ha, heq ▸ left_mem_affineSpan_pair ℝ p.1 p.2⟩,
      ⟨hb, heq ▸ right_mem_affineSpan_pair ℝ p.1 p.2⟩, hab⟩
  · rintro ⟨⟨ha, haL⟩, ⟨hb, hbL⟩, hab⟩
    exact ⟨⟨ha, hb, hab⟩, line_pair_eq hL haL hbL hab⟩

open scoped Classical in
/-- Exact double counting: each ordered pair belongs to its unique determined line. -/
theorem ordered_pair_count (s : Finset ℝ²) :
    s.card * (s.card - 1) = ∑ L ∈ determinedLines s,
      (s.filter fun p => p ∈ L).card * ((s.filter fun p => p ∈ L).card - 1) := by
  classical
  have h := Finset.card_eq_sum_card_image (fun p : ℝ² × ℝ² => line[ℝ, p.1, p.2]) s.offDiag
  have hoff : s.offDiag.card = s.card * (s.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [hoff] at h
  calc
    s.card * (s.card - 1) = _ := h
    _ = _ := by
      apply Finset.sum_congr rfl
      intro L hL
      rw [pair_fiber_eq (isLine_of_mem_determinedLines hL), Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]


end Erdos211


/- # Euler's edge bound for simple graphs drawn by arcs in the plane

Split each arc into two vertex branches and a middle connector. Rounding the compact pieces
together to a fine square grid preserves their intersections and connectedness. This realizes
the graph as a minor of a finite grid subgraph. Discrete integration identifies grid circulations
with the differences of face potentials, a property preserved by contracting connected branch
sets. Rank-nullity and counting the nonzero entries of face boundaries give `E ≤ 3V`.
Credit: Javi Soto. -/

section

/- Discretization of compact connected drawings by connected subgraphs of the square lattice. -/

open Set Filter Topology

namespace OMA.Grid652

/-- Integer lattice with the four axis-aligned unit steps. -/
def squareGrid : SimpleGraph (ℤ × ℤ) where
  Adj v w := (v.1 = w.1 ∧ |v.2 - w.2| = 1) ∨ (v.2 = w.2 ∧ |v.1 - w.1| = 1)
  symm := ⟨by
    intro v w h
    rcases h with ⟨h,k⟩ | ⟨h,k⟩
    · exact Or.inl ⟨h.symm, (abs_sub_comm _ _).trans k⟩
    · exact Or.inr ⟨h.symm, (abs_sub_comm _ _).trans k⟩⟩
  loopless := ⟨by intro v; simp⟩

noncomputable def snap (p : ℝ × ℝ) : ℤ × ℤ := (⌊p.1⌋, ⌊p.2⌋)

/-- The nine grid vertices centered on the lower-left corner of the unit square containing p. -/
def pixel (p : ℝ × ℝ) : Set (ℤ × ℤ) :=
  {v | |v.1 - (snap p).1| ≤ 1 ∧ |v.2 - (snap p).2| ≤ 1}

def raster (K : Set (ℝ × ℝ)) : Set (ℤ × ℤ) := {v | ∃ p ∈ K, v ∈ pixel p}

lemma snap_mem (p : ℝ × ℝ) : snap p ∈ pixel p := by simp [pixel]

lemma floor_close {a b : ℝ} (hab : |a - b| < 1) : |⌊a⌋ - ⌊b⌋| ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hab
  have h₃ := Int.floor_le a
  have h₄ := Int.floor_le b
  have h₅ := Int.lt_floor_add_one a
  have h₆ := Int.lt_floor_add_one b
  have h₇ : (⌊a⌋ : ℝ) < (⌊b⌋ : ℝ) + 2 := by linarith
  have h₈ : (⌊b⌋ : ℝ) < (⌊a⌋ : ℝ) + 2 := by linarith
  have h₉ : ⌊a⌋ < ⌊b⌋ + 2 := by exact_mod_cast h₇
  have h₁₀ : ⌊b⌋ < ⌊a⌋ + 2 := by exact_mod_cast h₈
  rw [abs_le]
  omega

lemma snap_mem_of_close {p q : ℝ × ℝ} (h : dist q p < 1) : snap q ∈ pixel p := by
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at h
  exact ⟨floor_close h.1, floor_close h.2⟩

lemma pixel_reachable {S : Set (ℤ × ℤ)} {p : ℝ × ℝ} (hS : pixel p ⊆ S)
    {v : ℤ × ℤ} (hv : v ∈ pixel p) :
    (squareGrid.induce S).Reachable ⟨snap p, hS (snap_mem p)⟩ ⟨v, hS hv⟩ := by
  obtain ⟨hx,hy⟩ := hv
  let m : ℤ × ℤ := (v.1, (snap p).2)
  have hm : m ∈ pixel p := ⟨hx, by simp [m]⟩
  have h₁ : (squareGrid.induce S).Reachable ⟨snap p, hS (snap_mem p)⟩ ⟨m, hS hm⟩ := by
    by_cases h : v.1 = (snap p).1
    · have he : (⟨snap p, hS (snap_mem p)⟩ : S) = ⟨m, hS hm⟩ :=
        Subtype.ext (Prod.ext h.symm rfl)
      rw [he]
    · apply SimpleGraph.Adj.reachable
      rw [SimpleGraph.induce_adj]
      apply Or.inr
      have hpos := abs_pos.mpr (sub_ne_zero.mpr h)
      exact ⟨rfl, by rw [abs_sub_comm]; change |v.1 - (snap p).1| = 1; omega⟩
  apply h₁.trans
  by_cases h : v.2 = (snap p).2
  · have he : (⟨m, hS hm⟩ : S) = ⟨v, hS ⟨hx,hy⟩⟩ := Subtype.ext (Prod.ext rfl h.symm)
    rw [he]
  · apply SimpleGraph.Adj.reachable
    rw [SimpleGraph.induce_adj]
    apply Or.inl
    have hpos := abs_pos.mpr (sub_ne_zero.mpr h)
    exact ⟨rfl, by rw [abs_sub_comm]; change |v.2 - (snap p).2| = 1; omega⟩

lemma raster_preconnected {K : Set (ℝ × ℝ)} (hK : IsPreconnected K) :
    (squareGrid.induce (raster K)).Preconnected := by
  let toVertex (p : K) : raster K := ⟨snap p.val, p.val, p.property, snap_mem _⟩
  have sameComponent (p q : K) (h : dist q.val p.val < 1) :
      (squareGrid.induce (raster K)).Reachable (toVertex p) (toVertex q) :=
    pixel_reachable (S := raster K) (p := p.val) (fun _ hv => ⟨p.val, p.property,hv⟩)
      (snap_mem_of_close h)
  intro a b
  obtain ⟨x,hx,hax⟩ := a.property
  obtain ⟨y,hy,hby⟩ := b.property
  let P (z : K) := (squareGrid.induce (raster K)).Reachable (toVertex ⟨x,hx⟩) (toVertex z)
  have hl : IsLocallyConstant P := by
    apply (IsLocallyConstant.iff_eventually_eq _).2
    intro z
    filter_upwards [Metric.ball_mem_nhds z (show (0 : ℝ) < 1 by norm_num)] with w hw
    have h := sameComponent z w hw
    exact propext ⟨(·.trans h.symm), (·.trans h)⟩
  let : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp hK
  have hxy : P ⟨y,hy⟩ := (hl.apply_eq_of_preconnectedSpace ⟨y,hy⟩ ⟨x,hx⟩).symm ▸
    SimpleGraph.Reachable.refl _
  exact (pixel_reachable (S := raster K) (p := x) (fun _ hv => ⟨x,hx,hv⟩) hax).symm.trans
    (hxy.trans (pixel_reachable (S := raster K) (p := y) (fun _ hv => ⟨y,hy,hv⟩) hby))

lemma raster_finite {K : Set (ℝ × ℝ)} (hK : IsCompact K) : (raster K).Finite := by
  obtain ⟨lx,hlx⟩ := (hK.image continuous_fst).bddBelow
  obtain ⟨ly,hly⟩ := (hK.image continuous_snd).bddBelow
  obtain ⟨ux,hux⟩ := (hK.image continuous_fst).bddAbove
  obtain ⟨uy,huy⟩ := (hK.image continuous_snd).bddAbove
  apply (Set.finite_Icc (⌊lx⌋ - 1, ⌊ly⌋ - 1) (⌊ux⌋ + 1, ⌊uy⌋ + 1)).subset
  rintro v ⟨p,hp,hx,hy⟩
  have ax' : ⌊lx⌋ ≤ ⌊p.1⌋ := Int.floor_mono (hlx ⟨p,hp,rfl⟩)
  have ay' : ⌊ly⌋ ≤ ⌊p.2⌋ := Int.floor_mono (hly ⟨p,hp,rfl⟩)
  have bx' : ⌊p.1⌋ ≤ ⌊ux⌋ := Int.floor_mono (hux ⟨p,hp,rfl⟩)
  have by'' : ⌊p.2⌋ ≤ ⌊uy⌋ := Int.floor_mono (huy ⟨p,hp,rfl⟩)
  change |v.1 - ⌊p.1⌋| ≤ 1 at hx
  change |v.2 - ⌊p.2⌋| ≤ 1 at hy
  rw [abs_le] at hx hy
  exact ⟨⟨by dsimp; omega, by dsimp; omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩⟩

noncomputable def scale (h : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1/h, p.2/h)

lemma scale_continuous (h : ℝ) : Continuous (scale h) :=
  (continuous_fst.div_const h).prodMk (continuous_snd.div_const h)

def rasterAt (h : ℝ) (K : Set (ℝ × ℝ)) := raster (scale h '' K)

private lemma pixel_error {z : ℤ} {p h : ℝ} (hh : 0 < h) (hz : |z - ⌊p/h⌋| ≤ 1) :
    |h * z - p| < 2*h := by
  have h₁ := Int.floor_le (p/h)
  have h₂ := Int.lt_floor_add_one (p/h)
  obtain ⟨hx,hy⟩ := abs_le.mp hz
  have hx' : (-1 : ℝ) ≤ z - (⌊p/h⌋ : ℤ) := by exact_mod_cast hx
  have hy' : (z : ℝ) - (⌊p/h⌋ : ℤ) ≤ 1 := by exact_mod_cast hy
  have h₃ := (le_div_iff₀ hh).mp h₁
  have h₄ := (div_lt_iff₀ hh).mp h₂
  rw [abs_lt]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hx' hh.le,
    mul_le_mul_of_nonneg_right hy' hh.le]

lemma rasterAt_thickening {z : ℤ × ℤ} {h : ℝ} {K : Set (ℝ × ℝ)}
    (hh : 0 < h) (hz : z ∈ rasterAt h K) :
    (h * z.1, h * z.2) ∈ Metric.thickening (2*h) K := by
  obtain ⟨_,⟨p,hp,rfl⟩,hx,hy⟩ := hz
  apply Metric.mem_thickening_iff.mpr
  refine ⟨p,hp,?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  exact ⟨pixel_error hh hx, pixel_error hh hy⟩

lemma eventually_rasterAt_disjoint_iff {K L : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hL : IsCompact L) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), Disjoint (rasterAt h K) (rasterAt h L) ↔ Disjoint K L := by
  by_cases hd : Disjoint K L
  · obtain ⟨r,hr,hsep⟩ := hd.exists_thickenings hK hL.isClosed
    have hsmall : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < r/2 :=
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by positivity))
    filter_upwards [self_mem_nhdsWithin, hsmall] with h hh hhr
    refine ⟨fun _ => hd,fun _ => Set.disjoint_left.mpr ?_⟩
    intro z hz hw
    have hlt : 2*h ≤ r := by linarith
    exact Set.disjoint_left.mp hsep
      (Metric.thickening_mono hlt _ (rasterAt_thickening hh hz))
      (Metric.thickening_mono hlt _ (rasterAt_thickening hh hw))
  · filter_upwards with h
    refine ⟨fun hgrid => ?_, fun hdis => (hd hdis).elim⟩
    apply Set.disjoint_left.mpr
    intro p hp hq
    exact Set.disjoint_left.mp hgrid
      (show snap (scale h p) ∈ rasterAt h K from ⟨_,⟨p,hp,rfl⟩,snap_mem _⟩)
      (show snap (scale h p) ∈ rasterAt h L from ⟨_,⟨p,hq,rfl⟩,snap_mem _⟩)

/-- A finite family of compact connected plane sets admits finite connected lattice models
    with exactly the same intersection relation, and the mesh may be chosen arbitrarily fine. -/
theorem finite_grid_realization {ι : Type*} [Finite ι] (K : ι → Set (ℝ × ℝ))
    (hc : ∀ i, IsCompact (K i)) (hp : ∀ i, IsPreconnected (K i)) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (∀ i, (rasterAt h (K i)).Finite ∧ (squareGrid.induce (rasterAt h (K i))).Preconnected) ∧
      (∀ i j, Disjoint (rasterAt h (K i)) (rasterAt h (K j)) ↔ Disjoint (K i) (K j)) := by
  have pairs : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ∀ i j, Disjoint (rasterAt h (K i)) (rasterAt h (K j)) ↔ Disjoint (K i) (K j) := by
    exact Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j =>
      eventually_rasterAt_disjoint_iff (hc i) (hc j)
  filter_upwards [pairs] with h hh
  exact ⟨fun i => ⟨raster_finite ((hc i).image (scale_continuous h)),
    raster_preconnected ((hp i).image _ (scale_continuous h).continuousOn)⟩, hh⟩

open scoped EuclideanGeometry

def coords (p : ℝ²) : ℝ × ℝ := (p 0, p 1)

lemma coords_injective : Function.Injective coords := by
  intro p q h
  ext i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

lemma coords_continuous : Continuous coords :=
  (PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 1)

/-- Joint rasterization for the formal conjecture's Euclidean-space model, including empty sets. -/
theorem plane_grid_realization {ι : Type*} [Finite ι] (K : ι → Set ℝ²)
    (hc : ∀ i, IsCompact (K i)) (hp : ∀ i, IsPreconnected (K i)) :
    ∃ A : ι → Set (ℤ × ℤ),
      (∀ i, (A i).Finite ∧ (squareGrid.induce (A i)).Preconnected) ∧
      (∀ i j, Disjoint (A i) (A j) ↔ Disjoint (K i) (K j)) := by
  obtain ⟨h, h₁, h₂⟩ := (finite_grid_realization (fun i => coords '' K i)
    (fun i => (hc i).image coords_continuous)
    (fun i => (hp i).image _ coords_continuous.continuousOn)).exists
  exact ⟨_,h₁,fun i j => (h₂ i j).trans (Set.disjoint_image_iff coords_injective)⟩


end OMA.Grid652

/- Face potentials under deletion and contraction of finite directed networks. -/

open scoped BigOperators

namespace OMA.Grid652

variable {W V E J F : Type*}

noncomputable def atom (w : W) (u : W) : ℚ := by classical exact if w = u then 1 else 0

/-- Push a function of finite support forward, summing its coefficients over each fiber. -/
noncomputable def push [Fintype W] (f : W → V) : (W → ℚ) →ₗ[ℚ] (V → ℚ) where
  toFun z := ∑ w, z w • atom (f w)
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a z := by simp [Finset.smul_sum, mul_smul]

lemma push_atom [Fintype W] (f : W → V) (w : W) : push f (atom w) = atom (f w) := by
  classical
  change (∑ u, (if w = u then (1 : ℚ) else 0) • atom (f u)) = _
  simp [ite_smul]

lemma push_comp [Fintype W] [Fintype V] {U : Type*} (f : W → V) (g : V → U)
    (z : W → ℚ) : push g (push f z) = push (g ∘ f) z := by
  change push g (∑ w, z w • atom (f w)) = _
  simp only [map_sum, map_smul, push_atom]
  rfl

lemma push_id [Fintype W] (z : W → ℚ) : push id z = z := by
  classical
  ext w
  simp [push, atom]

noncomputable def net [Fintype E] (s t : E → V) : (E → ℚ) →ₗ[ℚ] (V → ℚ) :=
  push t - push s

lemma net_atom [Fintype E] (s t : E → V) (e : E) : net s t (atom e) = atom (t e) - atom (s e) := by
  simp [net, push_atom]

lemma net_push [Fintype W] [Fintype E] (s t : E → W) (π : W → V) (z : E → ℚ) :
    push π (net s t z) = net (π ∘ s) (π ∘ t) z := by simp [net, map_sub, push_comp]

lemma net_sum [Fintype E] [Fintype J] (s t : E ⊕ J → W) (z : E → ℚ) (w : J → ℚ) :
    net s t (Sum.elim z w) =
      net (s ∘ Sum.inl) (t ∘ Sum.inl) z + net (s ∘ Sum.inr) (t ∘ Sum.inr) w := by
  simp [net, push, Fintype.sum_sum_type]
  abel

/-- An exact dual means the divergence-free flows are exactly the edge differences of
    face potentials. The face on either side need not be different. -/
def ExactDual [Fintype E] (s t : E → V) (l r : E → F) : Prop :=
  ∀ z : E → ℚ, net s t z = 0 ↔ ∃ c : F → ℚ, ∀ e, z e = c (l e) - c (r e)

/-- Connectedness of a fiber is needed only to route the difference of two unit sources
    along its internal edges. The equivalence closure of edge endpoint pairs suffices. -/
lemma atom_sub_mem_range_of_joined [Fintype J] (s t : J → W) {a b : W}
    (h : Relation.EqvGen (fun x y => ∃ j, s j = x ∧ t j = y) a b) :
    atom b - atom a ∈ LinearMap.range (net s t) := by
  induction h with
  | rel a b h =>
    obtain ⟨j,rfl,rfl⟩ := h
    exact ⟨atom j,net_atom s t j⟩
  | refl a => simp
  | symm a b _ ih => simpa using (LinearMap.range (net s t)).neg_mem ih
  | trans a b c _ _ ih₁ ih₂ =>
    convert (LinearMap.range (net s t)).add_mem ih₂ ih₁ using 1
    abel

lemma mem_internal_range [Fintype J] [Fintype W] [Fintype V] (s t : J → W)
    (π : W → V) (anchor : V → W)
    (joined : ∀ w, Relation.EqvGen (fun x y => ∃ j, s j = x ∧ t j = y) (anchor (π w)) w)
    {b : W → ℚ} (hb : push π b = 0) :
    b ∈ LinearMap.range (net s t) := by
  have h₁ : (∑ w, b w • (atom w - atom (anchor (π w)))) ∈ LinearMap.range (net s t) :=
    Submodule.sum_mem _ fun w _ => Submodule.smul_mem _ _ (atom_sub_mem_range_of_joined s t (joined w))
  have h₂ : push (anchor ∘ π) b = 0 := by rw [← push_comp, hb, map_zero]
  simp only [smul_sub, Finset.sum_sub_distrib] at h₁
  change push id b - push (anchor ∘ π) b ∈ _ at h₁
  simpa [push_id, h₂] using h₁

/-- Contract connected internal branch sets by forgetting their edges in the dual. -/
theorem exactDual_contract [Fintype E] [Fintype J] [Fintype W] [Fintype V]
    (s t : E ⊕ J → W) (l r : E ⊕ J → F) (hD : ExactDual s t l r)
    (π : W → V) (anchor : V → W) (internal : ∀ j : J, π (s (.inr j)) = π (t (.inr j)))
    (joined : ∀ w, Relation.EqvGen
      (fun x y => ∃ j : J, s (.inr j) = x ∧ t (.inr j) = y) (anchor (π w)) w) :
    ExactDual (π ∘ s ∘ Sum.inl) (π ∘ t ∘ Sum.inl) (l ∘ Sum.inl) (r ∘ Sum.inl) := by
  have collapsed (w : J → ℚ) : push π (net (s ∘ Sum.inr) (t ∘ Sum.inr) w) = 0 := by
    rw [net_push]
    have heq : π ∘ s ∘ Sum.inr = π ∘ t ∘ Sum.inr := funext internal
    simp [heq, net]
  intro z
  constructor
  · intro hz
    obtain ⟨w,hw⟩ := mem_internal_range (s ∘ Sum.inr) (t ∘ Sum.inr) π anchor joined
      (b := -net (s ∘ Sum.inl) (t ∘ Sum.inl) z) (by rw [map_neg, net_push, hz, neg_zero])
    have hfull : net s t (Sum.elim z w) = 0 := by rw [net_sum, hw, add_neg_cancel]
    obtain ⟨c,hc⟩ := (hD _).mp hfull
    exact ⟨c,fun e => hc (.inl e)⟩
  · rintro ⟨c,hc⟩
    let w (j : J) := c (l (.inr j)) - c (r (.inr j))
    have hfull : net s t (Sum.elim z w) = 0 :=
      (hD _).mpr ⟨c,fun e => by cases e with | inl e => exact hc e | inr j => rfl⟩
    have hh := congrArg (push π) hfull
    simpa only [net_sum, map_add, collapsed, add_zero, net_push, map_zero] using hh

abbrev GridPoint := ℤ × ℤ
abbrev GridEdge := GridPoint ⊕ GridPoint

/-- Each oriented edge is indexed by its head, with horizontal edges in the left summand. -/
def gridHead : GridEdge → GridPoint := Sum.elim id id
def gridTail : GridEdge → GridPoint :=
  Sum.elim (fun p => (p.1-1,p.2)) (fun p => (p.1,p.2-1))
def faceLeft : GridEdge → GridPoint :=
  Sum.elim id (fun p => (p.1+1,p.2))
def faceRight : GridEdge → GridPoint :=
  Sum.elim (fun p => (p.1,p.2+1)) id

/-- A discrete integral on all integer coordinates, based at zero. -/
def primitive (f : ℤ → ℚ) (x : ℤ) : ℚ :=
  x.inductionOn' 0 0 (fun i _ a => a + f i) (fun i _ a => a - f (i-1))

lemma primitive_zero (f : ℤ → ℚ) : primitive f 0 = 0 := Int.inductionOn'_self

lemma primitive_succ (f : ℤ → ℚ) (x : ℤ) : primitive f (x+1) = primitive f x + f x := by
  by_cases hx : 0 ≤ x
  · exact Int.inductionOn'_add_one hx
  · have he : primitive f (x+1-1) = primitive f (x+1) - f (x+1-1) :=
      Int.inductionOn'_sub_one (by omega : x+1 ≤ (0:ℤ))
    simp only [add_sub_cancel_right] at he
    linarith

lemma grid_integral (H V : ℤ → ℤ → ℚ)
    (hdiv : ∀ i j, H (i+1) j + V i (j+1) = H i j + V i j) :
    ∃ c : GridPoint → ℚ, (∀ i j, H i j = c (i,j) - c (i,j+1)) ∧
      (∀ i j, V i j = c (i+1,j) - c (i,j)) := by
  let c (p : GridPoint) := primitive (fun i => V i p.2) p.1 - primitive (H 0) p.2
  have hv (i j : ℤ) : c (i+1,j) = c (i,j) + V i j := by simp [c, primitive_succ]; ring
  refine ⟨c,?_,fun i j => by rw [hv]; ring⟩
  intro i j
  have step (i : ℤ) :
      (H i j = c (i,j) - c (i,j+1)) ↔ (H (i+1) j = c (i+1,j) - c (i+1,j+1)) := by
    rw [hv, hv]
    constructor <;> intro hh <;> linarith [hdiv i j]
  refine Int.inductionOn' i 0 ?_ (fun n _ => (step n).mp) ?_
  · simp [c,primitive_zero,primitive_succ]
  · intro n _ ih
    apply (step (n-1)).mpr
    simpa using ih

lemma push_inj_apply [Fintype E] (f : E → W) (hf : Function.Injective f) (z : E → ℚ) (e : E) :
    push f z (f e) = z e := by
  classical
  simp [push, atom, hf.eq_iff, mul_ite]

lemma push_outside [Fintype E] (f : E → W) (z : E → ℚ) (w : W) (hw : w ∉ Set.range f) :
    push f z w = 0 := by
  classical
  have hn : ∀ e, f e ≠ w := fun e he => hw ⟨e,he⟩
  simp [push,atom,hn]

private lemma head_atom (e : GridEdge) (i j : ℤ) :
    atom (gridHead e) (i,j) = atom e (.inl (i,j)) + atom e (.inr (i,j)) := by
  classical
  cases e with
  | inl p => by_cases h : p = (i,j) <;> simp [gridHead,atom,h]
  | inr p => by_cases h : p = (i,j) <;> simp [gridHead,atom,h]

private lemma tail_atom (e : GridEdge) (i j : ℤ) :
    atom (gridTail e) (i,j) = atom e (.inl (i+1,j)) + atom e (.inr (i,j+1)) := by
  classical
  rcases e with ⟨x,y⟩ | ⟨x,y⟩ <;> simp [gridTail,atom,Prod.mk.injEq,sub_eq_iff_eq_add]

lemma grid_net_apply [Fintype E] (key : E → GridEdge) (z : E → ℚ) (i j : ℤ) :
    net (gridTail ∘ key) (gridHead ∘ key) z (i,j) =
      (push key z (.inl (i,j)) + push key z (.inr (i,j))) -
      (push key z (.inl (i+1,j)) + push key z (.inr (i,j+1))) := by
  classical
  simp [net, push, head_atom, tail_atom, mul_add, Finset.sum_add_distrib]

def missing (key : E → GridEdge) (a b : GridPoint) : Prop :=
  ∃ d ∉ Set.range key, faceLeft d = a ∧ faceRight d = b

/-- Every finite subgraph of the infinite square lattice has an exact dual. Faces are
    obtained by identifying neighboring unit squares across all omitted grid edges. -/
theorem grid_exactDual [Fintype E] (key : E → GridEdge) (inj : Function.Injective key) :
    ExactDual (gridTail ∘ key) (gridHead ∘ key)
      (Quot.mk (missing key) ∘ faceLeft ∘ key) (Quot.mk (missing key) ∘ faceRight ∘ key) := by
  classical
  intro z
  let H (i j : ℤ) := push key z (.inl (i,j))
  let V (i j : ℤ) := push key z (.inr (i,j))
  have diviff : net (gridTail ∘ key) (gridHead ∘ key) z = 0 ↔
      ∀ i j, H (i+1) j + V i (j+1) = H i j + V i j := by
    constructor
    · intro hz i j
      have he := congrFun hz (i,j)
      rw [grid_net_apply] at he
      exact (sub_eq_zero.mp he).symm
    · intro he
      funext ⟨i,j⟩
      exact (grid_net_apply key z i j).trans (sub_eq_zero.mpr (he i j).symm)
  rw [diviff]
  constructor
  · intro hdiv
    obtain ⟨c,hH,hV⟩ := grid_integral H V hdiv
    have hgrad (e : GridEdge) : push key z e = c (faceLeft e) - c (faceRight e) := by
      rcases e with ⟨i,j⟩ | ⟨i,j⟩
      · exact hH i j
      · exact hV i j
    have compat : ∀ a b, missing key a b → c a = c b := by
      rintro _ _ ⟨e,he,rfl,rfl⟩
      exact sub_eq_zero.mp ((hgrad e).symm.trans (push_outside key z e he))
    exact ⟨Quot.lift c compat,fun e => (push_inj_apply key inj z e).symm.trans (hgrad (key e))⟩
  · rintro ⟨c,hc⟩
    let q := Quot.mk (missing key)
    have he (d : GridEdge) : push key z d = c (q (faceLeft d)) - c (q (faceRight d)) := by
      by_cases hd : d ∈ Set.range key
      · obtain ⟨e,rfl⟩ := hd
        exact (push_inj_apply key inj z e).trans (hc e)
      · have hq : q (faceLeft d) = q (faceRight d) := Quot.sound ⟨d,hd,rfl,rfl⟩
        simp [hq, push_outside key z d hd]
    intro i j
    dsimp only [H,V]
    rw [he,he,he,he]
    simp [faceLeft,faceRight]

end OMA.Grid652

/- A linear-algebraic Euler bound from the two faces on either side of an edge.
    Neither facial walks nor a choice of spanning trees are required. -/

open Set Matrix Module
open scoped BigOperators

namespace OMA.Grid652

variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]
variable {k : Type*} [Field k]

omit [Fintype V] in
/-- A nonzero circulation on a finite simple graph uses at least three edges. Both the
    ordinary oriented incidence matrix and the unsigned matrix over ZMod 2 satisfy this. -/
lemma circulation_support_card [DecidableEq k] (edge : E → Finset V)
    (two : ∀ e, (edge e).card = 2) (simple : Function.Injective edge)
    (M : Matrix V E k) (suppM : ∀ v e, M v e ≠ 0 ↔ v ∈ edge e)
    {z : E → k} (hne : z ≠ 0) (hcycle : M.mulVec z = 0) :
    3 ≤ (Finset.univ.filter fun e => z e ≠ 0).card := by
  classical
  let S := Finset.univ.filter fun e => z e ≠ 0
  have hs {e : E} : e ∈ S ↔ z e ≠ 0 := by simp [S]
  have another {e : E} (he : e ∈ S) {v : V} (hv : v ∈ edge e) :
      ∃ f ∈ S.erase e, v ∈ edge f := by
    by_contra! no
    have eq : (M.mulVec z) v = M v e * z e := by
      apply Finset.sum_eq_single e
      · intro f _ hfe
        by_cases hf : f ∈ S
        · have hvf := no f (Finset.mem_erase.mpr ⟨hfe,hf⟩)
          have hM : M v f = 0 := not_ne_iff.mp (fun hp => hvf ((suppM v f).mp hp))
          simp [hM]
        · have hz : z f = 0 := by simpa [S] using hf
          simp [hz]
      · simp
    have hzero : (M.mulVec z) v = 0 := congrFun hcycle v
    exact (mul_ne_zero ((suppM v e).mpr hv) (hs.mp he)) (eq.symm.trans hzero)
  by_contra! hcard
  have hz : ∃ e, z e ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨e,he⟩ := hz
  have hem := hs.mpr he
  have hone : (S.erase e).card ≤ 1 := by
    rw [Finset.card_erase_of_mem hem]
    change S.card < 3 at hcard
    omega
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (by rw [two]; decide : 0 < (edge e).card)
  obtain ⟨f,hf,_⟩ := another hem hv
  have sub : edge e ⊆ edge f := by
    intro w hw
    obtain ⟨g,hg,hwg⟩ := another hem hw
    exact (Finset.card_le_one.mp hone g hg f hf) ▸ hwg
  have heq : e = f := simple (Finset.eq_of_subset_of_card_le sub (by rw [two,two]))
  exact (Finset.mem_erase.mp hf).1 heq.symm

/-- Boundary of one dual face. Its value on a primal edge is determined by the two
    adjacent faces, which may coincide. -/
noncomputable def faceBoundary (l r : E → F) (f : F) (e : E) : k := by
  classical exact (if l e = f then 1 else 0) - (if r e = f then 1 else 0)

/-- Euler's weak edge bound for graphs whose cycle space is generated by edge differences
    of face potentials and whose individual face boundaries have zero divergence. -/
theorem euler_of_face_potentials (edge : E → Finset V) (two : ∀ e, (edge e).card = 2)
    (simple : Function.Injective edge) (M : Matrix V E k) (suppM : ∀ v e, M v e ≠ 0 ↔ v ∈ edge e)
    (l r : E → F) (hface : ∀ f, M.mulVec (faceBoundary l r f) = 0)
    (hfill : ∀ z : E → k, M.mulVec z = 0 → ∃ c : F → k, ∀ e, z e = c (l e) - c (r e)) :
    Fintype.card E ≤ 3 * Fintype.card V := by
  classical
  let B := faceBoundary (k := k) l r
  let A : Finset F := Finset.univ.filter fun f => B f ≠ 0
  have doubleCount : A.card • (3 : ℕ) ≤ (Finset.univ : Finset E).card • 2 := by
    apply Finset.card_nsmul_le_card_nsmul (fun f e => B f e ≠ 0)
    · intro f hf
      exact circulation_support_card edge two simple M suppM
        (Finset.mem_filter.mp hf).2 (hface f)
    · intro e _
      apply le_trans (Finset.card_le_card (t := {l e,r e}) ?_) Finset.card_le_two
      intro f hf
      by_contra! hn
      have hz := (Finset.mem_filter.mp hf).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      exact hz (by simp [B, faceBoundary, Ne.symm hn.1, Ne.symm hn.2])
  let column (f : A) := B f.val
  have hspan : LinearMap.ker M.mulVecLin ≤ Submodule.span k (Set.range column) := by
    intro z hz
    obtain ⟨c,hc⟩ := hfill z (by exact hz)
    have hcomb : z = ∑ f : F, c f • B f := by
      ext e
      rw [hc]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, B, faceBoundary,
        mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
      simp
    rw [hcomb]
    apply Submodule.sum_mem
    intro f _
    by_cases hf : f ∈ A
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨f,hf⟩,rfl⟩)
    · have hzero : B f = 0 := by simpa [A] using hf
      simp [hzero]
  have hker := (Submodule.finrank_mono hspan).trans (finrank_range_le_card (R := k) column)
  have hrange := (LinearMap.range M.mulVecLin).finrank_le
  have htotal := M.mulVecLin.finrank_range_add_finrank_ker
  simp only [finrank_pi, Fintype.card_coe] at hker hrange htotal
  have hcount : A.card * 3 ≤ Fintype.card E * 2 := by simpa using doubleCount
  omega

end OMA.Grid652

/- Every simple graph represented by disjoint connected branch sets in a finite square-grid
    subgraph has at most three times as many edges as vertices. -/

open Set Matrix Module

namespace OMA.Grid652

variable {W V E J F : Type*}

lemma exactDual_bound [DecidableEq V] [Fintype V] [Fintype E] (s t : E → V)
    (different : ∀ e, s e ≠ t e)
    (simple : Function.Injective (fun e => ({s e,t e} : Finset V)))
    (l r : E → F) (hD : ExactDual s t l r) :
    Fintype.card E ≤ 3 * Fintype.card V := by
  classical
  let D := Finset.univ.image l ∪ Finset.univ.image r
  let L (e : E) : D := ⟨l e,Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  let R (e : E) : D := ⟨r e,Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  let M (v : V) (e : E) := atom (t e) v - atom (s e) v
  have eq (z : E → ℚ) : Matrix.mulVec M z = net s t z := by
    ext v
    simp [Matrix.mulVec,dotProduct,M,net,push,mul_comm,mul_sub,Finset.sum_sub_distrib]
  apply euler_of_face_potentials (fun e => ({s e,t e} : Finset V)) (fun e => by simp [different e])
    simple M _ L R
  · intro f
    rw [eq]
    apply (hD _).mpr
    refine ⟨fun p => atom p f.val,fun e => ?_⟩
    simp only [faceBoundary,atom]
    have h₁ : (L e = f) ↔ l e = f.val := Subtype.ext_iff
    have h₂ : (R e = f) ↔ r e = f.val := Subtype.ext_iff
    simp [h₁,h₂]
  · intro z hz
    obtain ⟨c,hc⟩ := (hD _).mp ((eq z).symm.trans hz)
    exact ⟨fun p => c p.val,hc⟩
  · intro v e
    by_cases h : s e = v
    · subst v
      simp [M,atom,(different e).symm]
    · by_cases h' : t e = v
      · subst v
        simp [M,atom,h]
      · simp [M,atom,h,h',Ne.symm h,Ne.symm h']

/-- Extending a finite network along an injective vertex map leaves its cycle space unchanged. -/
lemma injective_net [Fintype E] [Fintype W] (s t : E → W) (p : W → V)
    (hp : Function.Injective p) (z : E → ℚ) :
    net (p ∘ s) (p ∘ t) z = 0 ↔ net s t z = 0 := by
  rw [← net_push]
  refine ⟨fun h => funext fun w => ?_,fun h => by simp [h]⟩
  exact (push_inj_apply p hp _ w).symm.trans (congrFun h (p w))

/-- Exact planar edge bound for any simple grid minor: the finite network has one
    extra edge per desired graph edge and arbitrary connected internal branch edges. -/
theorem euler_grid_minor [DecidableEq V] [Fintype E] [Fintype J] [Fintype W] [Fintype V]
    (s t : E ⊕ J → W) (p : W → GridPoint) (hp : Function.Injective p)
    (key : E ⊕ J → GridEdge) (inj : Function.Injective key)
    (tail : gridTail ∘ key = p ∘ s) (head : gridHead ∘ key = p ∘ t)
    (π : W → V) (anchor : V → W)
    (internal : ∀ j : J, π (s (.inr j)) = π (t (.inr j)))
    (joined : ∀ w, Relation.EqvGen
      (fun x y => ∃ j : J, s (.inr j) = x ∧ t (.inr j) = y) (anchor (π w)) w)
    (different : ∀ e : E, π (s (.inl e)) ≠ π (t (.inl e)))
    (simple : Function.Injective (fun e : E => ({π (s (.inl e)),π (t (.inl e))} : Finset V))) :
    Fintype.card E ≤ 3 * Fintype.card V := by
  let l := Quot.mk (missing key) ∘ faceLeft ∘ key
  let r := Quot.mk (missing key) ∘ faceRight ∘ key
  have hD : ExactDual s t l r := by
    intro z
    have hD := grid_exactDual key inj z
    rw [tail,head,injective_net s t p hp] at hD
    exact hD
  exact exactDual_bound _ _ different simple _ _ (exactDual_contract s t l r hD π anchor internal joined)

end OMA.Grid652

/- Turn a family of disjoint vertex patches and disjoint edge connectors into a grid minor. -/

open Set

namespace OMA.Grid652

variable {X V E : Type*}

/-- Follow a walk until it first touches the target, retaining its connected prefix. -/
lemma before_target (G : SimpleGraph X) {C T : Set X} {a b : C}
    (p : (G.induce C).Walk a b) (ha : a.val ∉ T) (hb : b.val ∈ T) :
    ∃ D : Set X, D ⊆ C ∧ a.val ∈ D ∧ Disjoint D T ∧ (G.induce D).Preconnected ∧
      ∃ x ∈ D, ∃ y ∈ T, G.Adj x y := by
  classical
  induction p with
  | nil => exact (ha hb).elim
  | @cons a u b au p ih =>
    by_cases hu : u.val ∈ T
    · refine ⟨{a.val},Set.singleton_subset_iff.mpr a.property,rfl,?_,?_,a.val,rfl,u.val,hu,au⟩
      · simpa using ha
      · intro x y
        have he : x = y := Subtype.ext (x.property.trans y.property.symm)
        rw [he]
    · obtain ⟨D,hDC,huD,hd,hc,tail⟩ := ih hu hb
      let S : Set X := {a.val,u.val}
      have aS : a.val ∈ S := by simp [S]
      have uS : u.val ∈ S := by simp [S]
      refine ⟨S ∪ D,Set.union_subset ?_ hDC, Or.inl aS,disjoint_union_left.mpr ⟨?_,hd⟩,?_,?_⟩
      · intro x hx
        rcases hx with rfl | h
        · exact a.property
        · exact h ▸ u.property
      · intro I hS hT x hx
        rcases hS hx with he | he
        · exact ha (he ▸ hT hx)
        · exact hu (he ▸ hT hx)
      · exact (G.induce_union_connected (G.induce_pair_connected_of_adj au).preconnected hc
          ⟨u.val,uS,huD⟩).preconnected
      · obtain ⟨x,hx,y,hy,hxy⟩ := tail
        exact ⟨x,Or.inr hx,y,hy,hxy⟩

lemma patches_reach {G : SimpleGraph X} {A B : Set X} (h : A ⊆ B)
    {x y : A} (p : (G.induce A).Reachable x y) :
    (G.induce B).Reachable ⟨x.val,h x.property⟩ ⟨y.val,h y.property⟩ := by
  exact p.map (⟨Set.inclusion h,fun {a b} ha => ha⟩ : G.induce A →g G.induce B)

/-- A bipartite incidence model whose connector patches meet only their two prescribed
    end patches can be refined to disjoint connected branch sets with a single adjacency
    for each edge. -/
theorem shrink_connectors [Finite E] (G : SimpleGraph X) (s t : E → V)
    (hne : ∀ e, s e ≠ t e) (B : V → Set X) (C : E → Set X)
    (Bfin : ∀ v, (B v).Finite) (Cfin : ∀ e, (C e).Finite)
    (Bne : ∀ v, (B v).Nonempty) (Bconn : ∀ v, (G.induce (B v)).Preconnected)
    (Cconn : ∀ e, (G.induce (C e)).Preconnected)
    (BB : ∀ v w, v ≠ w → Disjoint (B v) (B w)) (CC : ∀ e f, e ≠ f → Disjoint (C e) (C f))
    (touch : ∀ e v, ¬Disjoint (C e) (B v) ↔ s e = v ∨ t e = v) :
    ∃ R : V → Set X, (∀ v, (R v).Finite ∧ (R v).Nonempty ∧ (G.induce (R v)).Preconnected) ∧
      (∀ v w, v ≠ w → Disjoint (R v) (R w)) ∧
      ∀ e, ∃ x ∈ R (s e), ∃ y ∈ R (t e), G.Adj x y := by
  classical
  have expandBranch (e : E) : ∃ D : Set X, D ⊆ C e ∧ (D ∩ B (s e)).Nonempty ∧
      Disjoint D (B (t e)) ∧ (G.induce D).Preconnected ∧ ∃ x ∈ D, ∃ y ∈ B (t e), G.Adj x y := by
    obtain ⟨x,hx,hxs⟩ := Set.not_disjoint_iff.mp ((touch e (s e)).mpr (Or.inl rfl))
    obtain ⟨y,hy,hyt⟩ := Set.not_disjoint_iff.mp ((touch e (t e)).mpr (Or.inr rfl))
    have hxt := Set.disjoint_left.mp (BB _ _ (hne e)) hxs
    obtain ⟨p⟩ := Cconn e ⟨x,hx⟩ ⟨y,hy⟩
    obtain ⟨D,hDC,hxD,hdt,hD,htouch⟩ := before_target G p hxt hyt
    exact ⟨D,hDC,⟨x,hxD,hxs⟩,hdt,hD,htouch⟩
  choose D sub inter avoid conn bridge using expandBranch
  let R (v : V) := B v ∪ ⋃ e : {e // s e = v}, D e.val
  have Bsub (v : V) : B v ⊆ R v := Set.subset_union_left
  have Dsub (e : E) : D e ⊆ R (s e) := fun x hx => Or.inr (Set.mem_iUnion.mpr ⟨⟨e,rfl⟩,hx⟩)
  have avoid' (e : E) (v : V) (h : s e ≠ v) : Disjoint (D e) (B v) := by
    by_cases ht : t e = v
    · exact ht ▸ avoid e
    · apply Disjoint.mono_left (sub e)
      by_contra! hh
      exact ((touch e v).mp hh).elim h ht
  refine ⟨R,?_,?_,?_⟩
  · intro v
    refine ⟨(Bfin v).union (Set.finite_iUnion fun e => (Cfin e.val).subset (sub e.val)),
      (Bne v).mono (Bsub v),?_⟩
    obtain ⟨a,ha⟩ := Bne v
    have reaches (p : R v) : (G.induce (R v)).Reachable ⟨a,Bsub v ha⟩ p := by
      rcases p with ⟨p,hp | hp⟩
      · exact patches_reach (Bsub v) (Bconn v ⟨a,ha⟩ ⟨p,hp⟩)
      · obtain ⟨⟨e,rfl⟩,he⟩ := Set.mem_iUnion.mp hp
        obtain ⟨d,hd,hb⟩ := inter e
        exact (patches_reach (Bsub _) (Bconn _ ⟨a,ha⟩ ⟨d,hb⟩)).trans
          (patches_reach (Dsub e) (conn e ⟨d,hd⟩ ⟨p,he⟩))
    exact fun p q => (reaches p).symm.trans (reaches q)
  · intro v w hvw
    apply Set.disjoint_left.mpr
    rintro x (hx | hx) (hy | hy)
    · exact Set.disjoint_left.mp (BB _ _ hvw) hx hy
    · obtain ⟨⟨e,he⟩,hy'⟩ := Set.mem_iUnion.mp hy
      exact Set.disjoint_left.mp (avoid' e v (he ▸ hvw.symm)) hy' hx
    · obtain ⟨⟨e,he⟩,hx'⟩ := Set.mem_iUnion.mp hx
      exact Set.disjoint_left.mp (avoid' e w (he ▸ hvw)) hx' hy
    · obtain ⟨⟨e,he⟩,hx'⟩ := Set.mem_iUnion.mp hx
      obtain ⟨⟨f,hf⟩,hy'⟩ := Set.mem_iUnion.mp hy
      have hef : e ≠ f := fun h => hvw (he.symm.trans ((congrArg s h).trans hf))
      exact Set.disjoint_left.mp (CC _ _ hef) (sub _ hx') (sub _ hy')
  · intro e
    obtain ⟨x,hx,y,hy,h⟩ := bridge e
    exact ⟨x,Dsub e hx,y,Bsub _ hy,h⟩

/-- An undirected grid adjacency has a canonical horizontal or vertical orientation. -/
lemma grid_arrow {x y : GridPoint} (h : squareGrid.Adj x y) :
    (∃ d, gridTail d = x ∧ gridHead d = y) ∨ (∃ d, gridTail d = y ∧ gridHead d = x) := by
  obtain ⟨i,j⟩ := x
  obtain ⟨k,m⟩ := y
  rcases h with ⟨h,hd⟩ | ⟨h,hd⟩
  · change i = k at h
    subst k
    change |j - m| = 1 at hd
    rcases abs_choice (j-m) with hab | hab
    · exact Or.inr ⟨.inr (i,j),Prod.ext rfl (by dsimp [gridTail]; omega),rfl⟩
    · exact Or.inl ⟨.inr (i,m),Prod.ext rfl (by dsimp [gridTail]; omega),rfl⟩
  · change j = m at h
    subst m
    change |i - k| = 1 at hd
    rcases abs_choice (i-k) with hab | hab
    · exact Or.inr ⟨.inl (i,j),Prod.ext (by dsimp [gridTail]; omega) rfl,rfl⟩
    · exact Or.inl ⟨.inl (k,j),Prod.ext (by dsimp [gridTail]; omega) rfl,rfl⟩

/-- Construct the finite grid minor from the branch-set formulation. The orientation of
    each selected bridge follows the canonical orientation of its lattice edge. -/
theorem grid_branch_bound [DecidableEq V] [Fintype V] [Fintype E] (s t : E → V)
    (hne : ∀ e, s e ≠ t e) (simple : Function.Injective (fun e => ({s e,t e} : Finset V)))
    (R : V → Set GridPoint)
    (Rprop : ∀ v, (R v).Finite ∧ (R v).Nonempty ∧ (squareGrid.induce (R v)).Preconnected)
    (Rdis : ∀ v w, v ≠ w → Disjoint (R v) (R w))
    (bridge : ∀ e, ∃ x ∈ R (s e), ∃ y ∈ R (t e), squareGrid.Adj x y) :
    Fintype.card E ≤ 3 * Fintype.card V := by
  classical
  let (v : V) : Fintype (R v) := (Rprop v).1.fintype
  let W := (v : V) × R v
  let pos (w : W) : GridPoint := w.2.val
  have posinj : Function.Injective pos := by
    rintro ⟨v,x⟩ ⟨w,y⟩ he
    have hvw : v = w := by
      by_contra h
      exact Set.disjoint_left.mp (Rdis _ _ h) x.property ((show x.val = y.val from he) ▸ y.property)
    subst w
    exact congrArg (Sigma.mk v) (Subtype.ext he)
  have chooseBridge (e : E) : ∃ (a b : W) (d : GridEdge),
      (a.1 = s e ∧ b.1 = t e ∨ a.1 = t e ∧ b.1 = s e) ∧
      gridTail d = pos a ∧ gridHead d = pos b := by
    obtain ⟨x,hx,y,hy,hxy⟩ := bridge e
    rcases grid_arrow hxy with ⟨d,hd1,hd2⟩ | ⟨d,hd1,hd2⟩
    · exact ⟨⟨_,x,hx⟩,⟨_,y,hy⟩,d,Or.inl ⟨rfl,rfl⟩,hd1,hd2⟩
    · exact ⟨⟨_,y,hy⟩,⟨_,x,hx⟩,d,Or.inr ⟨rfl,rfl⟩,hd1,hd2⟩
  choose a b d owners tail head using chooseBridge
  have pairEq (e : E) : ({(a e).1,(b e).1} : Finset V) = {s e,t e} := by
    rcases owners e with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · simp [ha,hb]
    · rw [ha,hb,Finset.pair_comm]
  have distinct (e : E) : (a e).1 ≠ (b e).1 := by
    rcases owners e with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · simpa [ha,hb] using hne e
    · simpa [ha,hb] using (hne e).symm
  let J := {p : W × W // p.1.1 = p.2.1 ∧ ∃ k, gridTail k = pos p.1 ∧ gridHead k = pos p.2}
  have hJ (j : J) := j.property.2
  choose d' jt jh using hJ
  let src : E ⊕ J → W := Sum.elim a (fun j => j.val.1)
  let dst : E ⊕ J → W := Sum.elim b (fun j => j.val.2)
  let key : E ⊕ J → GridEdge := Sum.elim d d'
  have T (k : E ⊕ J) : gridTail (key k) = pos (src k) := by
    rcases k with e | j
    · exact tail e
    · exact jt j
  have H (k : E ⊕ J) : gridHead (key k) = pos (dst k) := by
    rcases k with e | j
    · exact head e
    · exact jh j
  have inj : Function.Injective key := by
    intro k k' he
    have hs := posinj ((T k).symm.trans ((congrArg gridTail he).trans (T k')))
    have ht := posinj ((H k).symm.trans ((congrArg gridHead he).trans (H k')))
    rcases k with e | j <;> rcases k' with f | i
    · apply congrArg Sum.inl
      apply simple
      exact (pairEq e).symm.trans ((congrArg₂ (fun x y : W => ({x.1,y.1} : Finset V)) hs ht).trans
        (pairEq f))
    · exfalso
      exact distinct e ((congrArg Sigma.fst hs).trans (i.property.1.trans (congrArg Sigma.fst ht).symm))
    · exfalso
      exact distinct f ((congrArg Sigma.fst hs).symm.trans (j.property.1.trans (congrArg Sigma.fst ht)))
    · exact congrArg Sum.inr (Subtype.ext (Prod.ext hs ht))
  let anchor (v : V) : W := ⟨v, Classical.choose (Rprop v).2.1, Classical.choose_spec (Rprop v).2.1⟩
  let rel (x y : W) := ∃ j : J, src (.inr j) = x ∧ dst (.inr j) = y
  have step {v : V} {x y : R v} (adj : (squareGrid.induce (R v)).Adj x y) :
      Relation.EqvGen rel (⟨v,x⟩ : W) ⟨v,y⟩ := by
    rcases grid_arrow adj with h | h
    · exact .rel _ _ ⟨⟨(⟨v,x⟩,⟨v,y⟩),rfl,h⟩,rfl,rfl⟩
    · exact .symm _ _ (.rel _ _ ⟨⟨(⟨v,y⟩,⟨v,x⟩),rfl,h⟩,rfl,rfl⟩)
  have joins {v : V} {x y : R v} (p : (squareGrid.induce (R v)).Walk x y) :
      Relation.EqvGen rel (⟨v,x⟩ : W) ⟨v,y⟩ := by
    induction p with
    | nil => exact .refl _
    | cons adj _ ih => exact .trans _ _ _ (step adj) ih
  apply euler_grid_minor src dst pos posinj key inj (funext T) (funext H) Sigma.fst anchor
    (fun j => j.property.1) _ distinct
  · intro e f he
    exact simple ((pairEq e).symm.trans (he.trans (pairEq f)))
  · rintro ⟨v,w⟩
    obtain ⟨p⟩ := (Rprop v).2.2 (anchor v).2 w
    exact joins p

open scoped EuclideanGeometry

/-- The Euler edge bound directly in terms of disjoint compact connected Euclidean patches
    and disjoint compact connected edge corridors with the prescribed incidence relation. -/
theorem grid_patch_bound [DecidableEq V] [Fintype V] [Fintype E] (s t : E → V)
    (hne : ∀ e, s e ≠ t e) (simple : Function.Injective (fun e => ({s e,t e} : Finset V)))
    (B : V → Set ℝ²) (C : E → Set ℝ²)
    (Bprop : ∀ v, (B v).Nonempty ∧ IsCompact (B v) ∧ IsPreconnected (B v))
    (Cprop : ∀ e, IsCompact (C e) ∧ IsPreconnected (C e))
    (BB : ∀ v w, v ≠ w → Disjoint (B v) (B w)) (CC : ∀ e f, e ≠ f → Disjoint (C e) (C f))
    (touch : ∀ e v, ¬Disjoint (C e) (B v) ↔ s e = v ∨ t e = v) :
    Fintype.card E ≤ 3 * Fintype.card V := by
  let K : V ⊕ E → Set ℝ² := Sum.elim B C
  obtain ⟨A,info,dis⟩ := plane_grid_realization K
    (fun i => by cases i with | inl v => exact (Bprop v).2.1 | inr e => exact (Cprop e).1)
    (fun i => by cases i with | inl v => exact (Bprop v).2.2 | inr e => exact (Cprop e).2)
  have nonempty (v : V) : (A (.inl v)).Nonempty := by
    by_contra! hn
    have hD := (dis (.inl v) (.inl v)).mp (by simp [hn])
    exact (Bprop v).1.ne_empty (disjoint_self.mp hD)
  obtain ⟨R,hR,hdis,hbridge⟩ := shrink_connectors squareGrid s t hne (A ∘ Sum.inl) (A ∘ Sum.inr)
    (fun v => (info (.inl v)).1) (fun e => (info (.inr e)).1) nonempty
    (fun v => (info (.inl v)).2) (fun e => (info (.inr e)).2)
    (fun v w h => (dis _ _).mpr (BB v w h)) (fun e f h => (dis _ _).mpr (CC e f h))
    (fun e v => (not_congr (dis (.inr e) (.inl v))).trans (touch e v))
  exact grid_branch_bound s t hne simple R hR hdis hbridge

end OMA.Grid652

/- Splitting a finite plane drawing into disjoint vertex stars and the
middle thirds of its arcs, with exactly the original incidence relation. -/
namespace OMA.Grid652
open Set
open scoped EuclideanGeometry Classical

private noncomputable def loCut : unitInterval := ⟨1/3, by constructor <;> norm_num⟩
private noncomputable def hiCut : unitInterval := ⟨2/3, by constructor <;> norm_num⟩

private lemma cuts : (0 : unitInterval) < loCut ∧ loCut < hiCut ∧ hiCut < 1 := by
  change (0:ℝ) < 1/3 ∧ (1:ℝ)/3 < 2/3 ∧ (2:ℝ)/3 < 1
  norm_num

private structure DrawArc (Q : Finset ℝ²) where
  src : Q
  dst : Q
  path : Path (src : ℝ²) (dst : ℝ²)
  inj : Function.Injective path
  vertex : ∀ (v : Q), (v : ℝ²) ∈ range path → v = src ∨ v = dst

private def DrawArc.tip {Q} (d : DrawArc Q) : Bool → Q
  | false => d.src
  | true => d.dst

private def outerTimes : Bool → Set unitInterval
  | false => Icc 0 loCut
  | true => Icc hiCut 1

private def DrawArc.outer {Q} (d : DrawArc Q) (b : Bool) : Set ℝ² :=
  d.path '' outerTimes b

private def DrawArc.middle {Q} (d : DrawArc Q) : Set ℝ² :=
  d.path '' Icc loCut hiCut

private lemma DrawArc.outer_props {Q} (d : DrawArc Q) (b : Bool) :
    (d.tip b : ℝ²) ∈ d.outer b ∧ IsCompact (d.outer b) ∧ IsPreconnected (d.outer b) := by
  cases b
  · exact ⟨⟨0, ⟨le_rfl, cuts.1.le⟩, d.path.source⟩, isCompact_Icc.image d.path.continuous,
      isPreconnected_Icc.image _ d.path.continuous.continuousOn⟩
  · exact ⟨⟨1, ⟨cuts.2.2.le, le_rfl⟩, d.path.target⟩, isCompact_Icc.image d.path.continuous,
      isPreconnected_Icc.image _ d.path.continuous.continuousOn⟩

private lemma DrawArc.outer_vertex {Q} (d : DrawArc Q) (b : Bool) (v : Q)
    (h : (v : ℝ²) ∈ d.outer b) : v = d.tip b := by
  obtain ⟨t, ht, hv⟩ := h
  rcases d.vertex v ⟨t, hv⟩ with hx | hy
  · cases b
    · exact hx
    · have he : t = 0 := d.inj (hv.trans ((congrArg Subtype.val hx).trans d.path.source.symm))
      have hle : hiCut ≤ 0 := he ▸ ht.1
      exact ((cuts.1.trans cuts.2.1).not_ge hle).elim
  · cases b
    · have he : t = 1 := d.inj (hv.trans ((congrArg Subtype.val hy).trans d.path.target.symm))
      have hle : 1 ≤ loCut := he ▸ ht.2
      exact ((cuts.2.1.trans cuts.2.2).not_ge hle).elim
    · exact hy

private lemma DrawArc.middle_avoids {Q} (d : DrawArc Q) (v : Q) :
    (v : ℝ²) ∉ d.middle := by
  rintro ⟨t, ht, hv⟩
  rcases d.vertex v ⟨t, hv⟩ with hx | hy
  · have he : t = 0 := d.inj (hv.trans ((congrArg Subtype.val hx).trans d.path.source.symm))
    exact cuts.1.not_ge (he ▸ ht.1)
  · have he : t = 1 := d.inj (hv.trans ((congrArg Subtype.val hy).trans d.path.target.symm))
    exact cuts.2.2.not_ge (he ▸ ht.2)

private lemma DrawArc.side_unique {Q} (d : DrawArc Q) {b c : Bool} {z : ℝ²}
    (hb : z ∈ d.outer b) (hc : z ∈ d.outer c) : b = c := by
  obtain ⟨t, ht, rfl⟩ := hb
  obtain ⟨u, hu, he⟩ := hc
  have := d.inj he
  subst u
  cases b <;> cases c
  · rfl
  · exact (cuts.2.1.not_ge (le_trans hu.1 ht.2)).elim
  · exact (cuts.2.1.not_ge (le_trans ht.1 hu.2)).elim
  · rfl

private lemma DrawArc.middle_meets {Q} (d : DrawArc Q) (b : Bool) :
    (d.middle ∩ d.outer b).Nonempty := by
  cases b
  · exact ⟨d.path loCut, ⟨loCut, ⟨le_rfl, cuts.2.1.le⟩, rfl⟩,
      ⟨loCut, ⟨cuts.1.le, le_rfl⟩, rfl⟩⟩
  · exact ⟨d.path hiCut, ⟨hiCut, ⟨cuts.2.1.le, le_rfl⟩, rfl⟩,
      ⟨hiCut, ⟨le_rfl, cuts.2.2.le⟩, rfl⟩⟩

/-- Each branch set consists of its vertex and the adjacent outer thirds. Each
connector is a middle third. The compact pieces can then be rasterized jointly. -/
theorem split_drawing (Q : Finset ℝ²) (S : Finset Q) (E : Finset ℕ)
    (edge : ℕ → Finset Q) (curve : ℕ → Set ℝ²)
    (hd : ∀ i ∈ E, ∃ x y : Q, x ≠ y ∧ edge i = {x,y} ∧
      ∃ γ : Path (x : ℝ²) (y : ℝ²), Function.Injective γ ∧ curve i = range γ ∧
        ∀ v : Q, (v : ℝ²) ∈ curve i → v ∈ edge i)
    (hcross : ∀ i ∈ E, ∀ j ∈ E, i ≠ j → curve i ∩ curve j ⊆
      Subtype.val '' ((edge i ∩ edge j : Finset Q) : Set Q)) :
    ∃ (B : S → Set ℝ²) (C : E → Set ℝ²),
      (∀ v, (B v).Nonempty ∧ IsCompact (B v) ∧ IsPreconnected (B v)) ∧
      (∀ e, IsCompact (C e) ∧ IsPreconnected (C e)) ∧
      (∀ v w, v ≠ w → Disjoint (B v) (B w)) ∧
      (∀ e f, e ≠ f → Disjoint (C e) (C f)) ∧
      (∀ e v, ¬ Disjoint (C e) (B v) ↔ v.val ∈ edge e.val) := by
  classical
  have arcs (e : E) : ∃ d : DrawArc Q, edge e.val = {d.src,d.dst} ∧
      curve e.val = range d.path := by
    obtain ⟨x,y,_,hed,γ,hi,hγ,hv⟩ := hd e e.2
    refine ⟨⟨x,y,γ,hi,fun v h => ?_⟩, hed, hγ⟩
    simpa only [hed, Finset.mem_insert, Finset.mem_singleton] using hv v (hγ ▸ h)
  choose d ends full using arcs
  have crossing {e f : E} (hef : e ≠ f) {z : ℝ²} (he : z ∈ range (d e).path)
      (hf : z ∈ range (d f).path) : ∃ v : Q, (v : ℝ²) = z := by
    have h := hcross e e.2 f f.2 (fun h => hef (Subtype.ext h))
      ⟨(full e).symm ▸ he, (full f).symm ▸ hf⟩
    exact ⟨h.choose,h.choose_spec.2⟩
  let tips (v : S) := {p : E × Bool // (d p.1).tip p.2 = v.val}
  let part (v : S) : Option (tips v) → Set ℝ²
    | none => {(v.val : ℝ²)}
    | some p => (d p.val.1).outer p.val.2
  let B (v : S) := ⋃ k, part v k
  have piece (v : S) (k : Option (tips v)) :
      (v.val : ℝ²) ∈ part v k ∧ IsCompact (part v k) ∧ IsPreconnected (part v k) := by
    cases k with
    | none => exact ⟨mem_singleton _, isCompact_singleton, isPreconnected_singleton⟩
    | some p => simpa only [part, ← p.property] using (d p.val.1).outer_props p.val.2
  have memB {v : S} {z : ℝ²} (h : z ∈ B v) :
      z = (v.val : ℝ²) ∨ ∃ e b, (d e).tip b = v.val ∧ z ∈ (d e).outer b := by
    obtain ⟨k,hk⟩ := mem_iUnion.mp h
    cases k with
    | none => exact Or.inl hk
    | some p => exact Or.inr ⟨_,_,p.property,hk⟩
  have vertexB {v : S} (x : Q) (h : (x : ℝ²) ∈ B v) : x = v.val := by
    rcases memB h with hx | ⟨e,b,ht,hx⟩
    · exact Subtype.ext hx
    · exact ((d e).outer_vertex b x hx).trans ht
  have wholeOuter {e : E} {b z} (h : z ∈ (d e).outer b) : z ∈ range (d e).path :=
    ⟨h.choose, h.choose_spec.2⟩
  have wholeMiddle {e : E} {z} (h : z ∈ (d e).middle) : z ∈ range (d e).path :=
    ⟨h.choose, h.choose_spec.2⟩
  refine ⟨B,fun e => (d e).middle, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    exact ⟨⟨_,mem_iUnion.mpr ⟨none,(piece v none).1⟩⟩,
      isCompact_iUnion (fun k => (piece v k).2.1),
      isPreconnected_iUnion ⟨_,mem_iInter.mpr (fun k => (piece v k).1)⟩
        (fun k => (piece v k).2.2)⟩
  · exact fun e => ⟨isCompact_Icc.image (d e).path.continuous,
      isPreconnected_Icc.image _ (d e).path.continuous.continuousOn⟩
  · intro v w hne
    apply disjoint_left.mpr
    intro z hv hw
    apply hne
    apply Subtype.ext
    rcases memB hv with rfl | ⟨e,b,ht,he⟩
    · exact vertexB _ hw
    rcases memB hw with rfl | ⟨f,c,hu,hf⟩
    · exact (vertexB _ hv).symm
    by_cases h : e = f
    · subst f
      rw [← ht, ← hu, (d e).side_unique he hf]
    · obtain ⟨x,rfl⟩ := crossing h (wholeOuter he) (wholeOuter hf)
      exact (vertexB x hv).symm.trans (vertexB x hw)
  · intro e f hne
    apply disjoint_left.mpr
    intro z he hf
    obtain ⟨x,rfl⟩ := crossing hne (wholeMiddle he) (wholeMiddle hf)
    exact (d e).middle_avoids x he
  · intro e v
    constructor
    · intro hn
      obtain ⟨z, he, hv⟩ := not_disjoint_iff.mp hn
      rcases memB hv with rfl | ⟨f,b,ht,hf⟩
      · exact ((d e).middle_avoids _ he).elim
      by_cases h : e = f
      · subst f
        rw [ends, ← ht]
        cases b <;> simp [DrawArc.tip]
      · obtain ⟨x,rfl⟩ := crossing h (wholeMiddle he) (wholeOuter hf)
        exact ((d e).middle_avoids x he).elim
    · intro hv
      have side : ∃ b, (d e).tip b = v.val := by
        rw [ends, Finset.mem_insert, Finset.mem_singleton] at hv
        exact hv.elim (fun h => ⟨false,h.symm⟩) (fun h => ⟨true,h.symm⟩)
      obtain ⟨b,hb⟩ := side
      obtain ⟨z,hz,hleg⟩ := (d e).middle_meets b
      exact not_disjoint_iff.mpr ⟨z,hz,mem_iUnion.mpr ⟨some (⟨(e,b),hb⟩ : tips v),hleg⟩⟩

end OMA.Grid652

namespace OMA.Grid652
open Set
open scoped EuclideanGeometry Classical

theorem plane_drawing_bound (Q : Finset ℝ²) (S : Finset Q) (E : Finset ℕ)
    (edge : ℕ → Finset Q) (curve : ℕ → Set ℝ²)
    (hd : ∀ i ∈ E, ∃ x y : Q, x ≠ y ∧ edge i = {x,y} ∧
      ∃ γ : Path (x : ℝ²) (y : ℝ²), Function.Injective γ ∧ curve i = range γ ∧
        ∀ v : Q, (v : ℝ²) ∈ curve i → v ∈ edge i)
    (inside : ∀ i ∈ E, edge i ⊆ S) (inj : Set.InjOn edge (E : Set ℕ))
    (cross : ∀ i ∈ E, ∀ j ∈ E, i ≠ j → curve i ∩ curve j ⊆
      Subtype.val '' ((edge i ∩ edge j : Finset Q) : Set Q)) : E.card ≤ 3 * S.card := by
  classical
  have ep (e : E) : ∃ s t : S, s ≠ t ∧ edge e.val = {s.val,t.val} := by
    obtain ⟨x,y,hne,hed,_⟩ := hd e e.2
    have hx := inside e e.2 (show x ∈ edge e.val by simp [hed])
    have hy := inside e e.2 (show y ∈ edge e.val by simp [hed])
    exact ⟨⟨x,hx⟩,⟨y,hy⟩,fun h => hne (congrArg Subtype.val h),hed⟩
  choose s t hne hed using ep
  have simple : Function.Injective (fun e => ({s e,t e} : Finset S)) := by
    intro e f h
    apply Subtype.ext
    apply inj e.2 f.2
    rw [hed e, hed f]
    simpa using congrArg (Finset.image (Subtype.val : S → Q)) h
  obtain ⟨B,C,hB,hC,hBB,hCC,ht⟩ := split_drawing Q S E edge curve hd cross
  have touch (e : E) (v : S) : ¬ Disjoint (C e) (B v) ↔ s e = v ∨ t e = v := by
    rw [ht, hed e, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h => h.imp (fun h => Subtype.ext h.symm) (fun h => Subtype.ext h.symm)
    · exact fun h => h.imp (fun h => congrArg Subtype.val h.symm) (fun h => congrArg Subtype.val h.symm)
  simpa using grid_patch_bound s t hne simple B C hB hC hBB hCC touch

end OMA.Grid652

end


namespace OMA.Crossing

open Finset

private theorem samples_containing {V : Type*} [Fintype V] [DecidableEq V] (r : ℕ) (A : Finset V) :
    (univ.filter (fun f : V → Fin (r+1) => A ⊆ (univ.filter (fun v => f v = 0)))).card =
      (r+1)^(Fintype.card V-A.card) := by
  classical
  let t (v : V) : Finset (Fin (r+1)) := if v ∈ A then {0} else univ
  have he : univ.filter (fun f : V → Fin (r+1) => A ⊆ (univ.filter (fun v => f v = 0))) = Fintype.piFinset t := by
    ext f
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h v
      by_cases hv : v ∈ A
      · have hv' := h hv
        simpa [t,hv] using hv'
      · simp [t,hv]
    · intro h v hv
      have hv' := h v
      simpa [t,hv] using hv'
  rw [he, Fintype.card_piFinset]
  have hc (v : V) : (t v).card = if v ∈ A then 1 else r+1 := by
    by_cases hv : v ∈ A <;> simp [t,hv]
  simp_rw [hc]
  rw [prod_ite]
  simp [show (univ.filter fun v => v ∉ A) = Aᶜ by ext; simp, card_compl]

private theorem sum_surviving {V α : Type*} [Fintype V] [DecidableEq V]
    (r j : ℕ) (E : Finset α) (verts : α → Finset V) (hj : ∀ e ∈ E, (verts e).card = j) :
    ∑ f : V → Fin (r+1), (E.filter (fun e => verts e ⊆ (univ.filter (fun v => f v = 0)))).card =
      E.card * (r+1)^(Fintype.card V-j) := by
  classical
  calc
    _ = ∑ e ∈ E, (univ.filter (fun f : V → Fin (r+1) => verts e ⊆ (univ.filter (fun v => f v = 0)))).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := (univ : Finset (V → Fin (r+1)))) (t := E)
        (fun (f : V → Fin (r+1)) (e : α) => verts e ⊆ univ.filter (fun v => f v = 0))
    _ = _ := by
      simp only [samples_containing]
      rw [sum_congr rfl (fun e he => by rw [hj e he])]
      simp

/-- Suppose every induced subdrawing satisfies the linear planarization inequality:
the number of surviving edges is at most three times the vertices plus the surviving
crossings. For edges supported on pairs and crossings supported on four distinct vertices,
sampling a 1/r fraction of the vertices amplifies this to a cubic crossing bound. -/
theorem sample_crossing_bound {V α β : Type*} [Fintype V] [DecidableEq V]
    (E : Finset α) (C : Finset β) (edge : α → Finset V) (cross : β → Finset V)
    (he : ∀ e ∈ E, (edge e).card = 2) (hc : ∀ c ∈ C, (cross c).card = 4)
    (hV : 4 ≤ Fintype.card V)
    (planar : ∀ S : Finset V, (E.filter (fun e => edge e ⊆ S)).card ≤
        3 * S.card + (C.filter (fun c => cross c ⊆ S)).card)
    (r : ℕ) (hr : 1 ≤ r) :
    E.card * r^2 ≤ 3 * Fintype.card V * r^3 + C.card := by
  classical
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  let n := Fintype.card V
  have h := sum_le_sum (s := (univ : Finset (V → Fin (r+1)))) (fun f _ => planar ((univ.filter (fun v => f v = 0))))
  have hvertex (f : V → Fin (r+1)) :
      (univ.filter (fun e : V => ({e} : Finset V) ⊆ (univ.filter (fun v => f v = 0)))).card = ((univ.filter (fun v => f v = 0))).card := by simp
  have hvertices := sum_surviving (V := V) r 1 univ (fun e : V => {e}) (by simp)
  simp_rw [hvertex,card_univ] at hvertices
  rw [sum_add_distrib, ← mul_sum, hvertices, sum_surviving _ _ _ _ he, sum_surviving _ _ _ _ hc] at h
  have hpow (j : ℕ) (hj : j ≤ 4) :
      (r+1)^(Fintype.card V-j) = (r+1)^(4-j) * (r+1)^(Fintype.card V-4) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow 2 (by decide), hpow 1 (by decide)] at h
  norm_num at h
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < r+1) (n-4))
  simpa only [n, Nat.succ_eq_add_one, add_mul, mul_assoc] using h

/-- A drawing with at least 12 edges per vertex and the planarization inequality
has at least e³/(288 v²) crossings. -/
theorem cubic_crossing_bound {V α β : Type*} [Fintype V] [DecidableEq V]
    (E : Finset α) (C : Finset β) (edge : α → Finset V) (cross : β → Finset V)
    (he : ∀ e ∈ E, (edge e).card = 2) (hc : ∀ c ∈ C, (cross c).card = 4)
    (hV : 4 ≤ Fintype.card V) (hdense : 12 * Fintype.card V ≤ E.card)
    (planar : ∀ S : Finset V, (E.filter (fun e => edge e ⊆ S)).card ≤
        3 * S.card + (C.filter (fun c => cross c ⊆ S)).card) :
    E.card^3 ≤ 288 * (Fintype.card V)^2 * C.card := by
  let n := Fintype.card V
  let r := E.card / (6*n)
  have hn : 0 < n := by dsimp [n]; omega
  have hr : 1 ≤ r := (Nat.le_div_iff_mul_le (by omega)).mpr (by dsimp [n] at *; omega)
  have hsplit := sample_crossing_bound E C edge cross he hc hV planar r hr
  have hu : r * (6*n) ≤ E.card := Nat.div_mul_le_self _ _
  have hq : E.card ≤ 12*n*r := by
    have hlt : E.card < (r+1)*(6*n) := (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self r)
    have hrr : r+1 ≤ 2*r := by omega
    exact hlt.le.trans ((Nat.mul_le_mul_right _ hrr).trans_eq (by ring))
  have hcross : E.card*r^2 ≤ 2*C.card := by
    change E.card * r^2 ≤ 3*n*r^3 + C.card at hsplit
    nlinarith only [hsplit, Nat.mul_le_mul_right (r^2) hu]
  calc
    E.card^3 = E.card^2 * E.card := by ring
    _ ≤ (12*n*r)^2 * E.card := by gcongr
    _ = (144*n^2) * (E.card*r^2) := by ring
    _ ≤ (144*n^2) * (2*C.card) := Nat.mul_le_mul_left _ hcross
    _ = _ := by change _ = 288*n^2*C.card; ring

end OMA.Crossing

namespace OMA.R_Erdos1069_erdos_1069_R1

open Finset EuclideanGeometry
open scoped EuclideanGeometry Classical

/-- Euler's linear edge bound for a straight-line drawing with disjoint edge interiors. -/
def H1 : Prop :=
  ∀ (Q : Finset ℝ²) (S : Finset Q) (E : Finset ℕ) (edge : ℕ → Finset Q) (curve : ℕ → Set ℝ²),
  (∀ i ∈ E, ∃ x y : Q, x ≠ y ∧ edge i = {x,y} ∧
    curve i = segment ℝ (x : ℝ²) (y : ℝ²) ∧
      ∀ v : Q, (v : ℝ²) ∈ curve i → v ∈ edge i) →
  (∀ i ∈ E, edge i ⊆ S) → Set.InjOn edge (E : Set ℕ) →
  (∀ i ∈ E, ∀ j ∈ E, i ≠ j → curve i ∩ curve j ⊆ Subtype.val '' ((edge i ∩ edge j : Finset Q) : Set Q)) →
  E.card ≤ 3 * S.card

/-- Consecutive points on each line yield distinct edges. Two different
lines have at most one proper crossing, while segments on the same line have
disjoint interiors. The ordered exceptional pairs are counted here. -/
def H2 : Prop :=
  ∀ (Q : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)) (k : ℕ), 2 ≤ k →
  (∀ l ∈ L, IsLine l ∧ k ≤ ((Q : Set ℝ²) ∩ (l : Set ℝ²)).ncard) →
  ∃ (E : Finset ℕ) (edge : ℕ → Finset Q) (curve : ℕ → Set ℝ²) (C : Finset (ℕ × ℕ)),
  (∀ i ∈ E, ∃ x y : Q, x ≠ y ∧ edge i = {x,y} ∧
    curve i = segment ℝ (x : ℝ²) (y : ℝ²) ∧
    ∀ v : Q, (v : ℝ²) ∈ curve i → v ∈ edge i) ∧
  Set.InjOn edge (E : Set ℕ) ∧
  (∀ i ∈ E, ∀ j ∈ E, i ≠ j → (i,j) ∉ C → curve i ∩ curve j ⊆ Subtype.val '' ((edge i ∩ edge j : Finset Q) : Set Q)) ∧
  (∀ ij ∈ C, (edge ij.1 ∪ edge ij.2).card = 4) ∧
  (k-1)*L.card ≤ E.card ∧ C.card ≤ L.card^2

/-- Removing the first edge of each crossing suffices for every induced subdrawing. -/
theorem induced_edges {Q : Finset ℝ²} (planar : H1) (E : Finset ℕ) (edge : ℕ → Finset Q)
    (curve : ℕ → Set ℝ²) (C : Finset (ℕ × ℕ))
    (drawn : ∀ i ∈ E, ∃ x y : Q, x ≠ y ∧ edge i = {x,y} ∧
      curve i = segment ℝ (x : ℝ²) (y : ℝ²) ∧
        ∀ v : Q, (v : ℝ²) ∈ curve i → v ∈ edge i)
    (inj : Set.InjOn edge (E : Set ℕ))
    (meet : ∀ i ∈ E, ∀ j ∈ E, i ≠ j → (i,j) ∉ C → curve i ∩ curve j ⊆ Subtype.val '' ((edge i ∩ edge j : Finset Q) : Set Q))
    (S : Finset Q) : (E.filter (fun i => edge i ⊆ S)).card ≤ 3 * S.card +
      (C.filter (fun ij => edge ij.1 ∪ edge ij.2 ⊆ S)).card := by
  let F := E.filter (fun i => edge i ⊆ S)
  let K := C.filter (fun ij => edge ij.1 ∪ edge ij.2 ⊆ S)
  let G := F \ K.image Prod.fst
  have hsub {i} (hi : i ∈ G) : i ∈ F := (mem_sdiff.mp hi).1
  have hE {i} (hi : i ∈ G) : i ∈ E := (mem_filter.mp (hsub hi)).1
  have hgood : G.card ≤ 3 * S.card := by
    apply planar Q S G edge curve (fun i hi => drawn i (hE hi))
      (fun _ hi => (mem_filter.mp (hsub hi)).2) (fun _ hi _ hj eq => inj (hE hi) (hE hj) eq)
    intro i hi j hj hij
    apply meet i (hE hi) j (hE hj) hij
    intro hc
    exact (mem_sdiff.mp hi).2 (mem_image.mpr ⟨(i,j), mem_filter.mpr
      ⟨hc, union_subset (mem_filter.mp (hsub hi)).2 (mem_filter.mp (hsub hj)).2⟩, rfl⟩)
  calc F.card ≤ G.card + (K.image Prod.fst).card := card_le_card_sdiff_add_card
       _ ≤ 3 * S.card + K.card := Nat.add_le_add hgood card_image_le


end OMA.R_Erdos1069_erdos_1069_R1


/- Consecutive points on rich lines give the straight-line incidence drawing
in Székely's proof of the Szemerédi–Trotter theorem. -/

namespace OMA.Segments1069
open Finset EuclideanGeometry
open scoped EuclideanGeometry Classical

structure Chain (Q : Finset ℝ²) (l : AffineSubspace ℝ ℝ²) where
  n : ℕ
  map : ℝ →ᵃ[ℝ] ℝ²
  inj : Function.Injective map
  onLine : ∀ t, map t ∈ l
  param : Fin (n+1) ↪o ℝ
  vertex_mem : ∀ i, map (param i) ∈ Q
  covers : ∀ x ∈ Q, x ∈ l → ∃ i, map (param i) = x

noncomputable def build (Q : Finset ℝ²) (l : AffineSubspace ℝ ℝ²)
    (hl : IsLine l) (hcard : 2 ≤ ((Q : Set ℝ²) ∩ (l : Set ℝ²)).ncard) :
    {A : Chain Q l // A.n + 1 = ((Q : Set ℝ²) ∩ (l : Set ℝ²)).ncard} := by
  classical
  apply Classical.choice
  let U := Q.filter (fun p => p ∈ l)
  have size : ((Q : Set ℝ²) ∩ (l : Set ℝ²)).ncard = U.card := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext; simp [U]
  obtain ⟨a,_,b,_,hab,heq⟩ := Erdos211.mem_determinedLines.mp
    (Erdos211.determinedLines_eq.mpr ⟨hl,hcard⟩)
  let φ : ℝ →ᵃ[ℝ] ℝ² := AffineMap.lineMap a b
  have inj : Function.Injective φ := AffineMap.lineMap_injective _ hab
  have rep (x : U) : ∃ t : ℝ, φ t = x.val := by
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mp
    exact heq ▸ (mem_filter.mp x.property).2
  let t (x : U) := (rep x).choose
  have ht (x : U) : φ (t x) = x.val := (rep x).choose_spec
  have hinj : Function.Injective t := fun x y h => Subtype.ext ((ht x).symm.trans ((congrArg φ h).trans (ht y)))
  let F := (univ : Finset U).image t
  have count : F.card = U.card := (card_image_of_injective _ hinj).trans (by simp)
  let m := U.card - 1
  have hm : m+1 = U.card := by dsimp [m]; omega
  let θ := F.orderEmbOfFin (count.trans hm.symm)
  refine ⟨⟨⟨m,φ,inj,fun z => heq ▸ AffineMap.lineMap_mem_affineSpan_pair _ _ _,θ,?_,?_⟩,hm.trans size.symm⟩⟩
  · intro i
    obtain ⟨x,_,hx⟩ := mem_image.mp (F.orderEmbOfFin_mem (count.trans hm.symm) i)
    change φ (θ i) ∈ Q
    rw [← hx,ht]
    exact (mem_filter.mp x.property).1
  · intro x hx hxl
    let v : U := ⟨x,mem_filter.mpr ⟨hx,hxl⟩⟩
    have hf : t v ∈ F := mem_image.mpr ⟨v,mem_univ _,rfl⟩
    obtain ⟨i,hi⟩ := (F.orderIsoOfFin (count.trans hm.symm)).surjective ⟨t v,hf⟩
    exact ⟨i,(congrArg φ (congrArg Subtype.val hi)).trans (ht v)⟩

namespace Chain
variable {Q : Finset ℝ²} {l : AffineSubspace ℝ ℝ²} (A : Chain Q l)

noncomputable def pt (i : Fin (A.n+1)) : Q := ⟨_,A.vertex_mem i⟩

noncomputable def edge (i : Fin A.n) : Finset Q := {A.pt i.castSucc, A.pt i.succ}

def curve (i : Fin A.n) : Set ℝ² := segment ℝ (A.pt i.castSucc : ℝ²) (A.pt i.succ : ℝ²)

theorem pt_inj : Function.Injective A.pt := fun _ _ h => A.param.injective (A.inj (congrArg Subtype.val h))

theorem ends_ne (i : Fin A.n) : A.pt i.castSucc ≠ A.pt i.succ :=
  fun e => Fin.castSucc_lt_succ.ne (A.pt_inj e)

theorem edge_card (i : Fin A.n) : (A.edge i).card = 2 := by simp [edge,A.ends_ne]

theorem asInterval (i : Fin A.n) :
    A.curve i = A.map '' Set.Icc (A.param i.castSucc) (A.param i.succ) := by
  rw [← segment_eq_Icc (A.param.monotone Fin.castSucc_lt_succ.le), image_segment]
  rfl

theorem on (i : Fin A.n) {x : ℝ²} (hx : x ∈ A.curve i) : x ∈ l := by
  obtain ⟨r,_,rfl⟩ := A.asInterval i ▸ hx
  exact A.onLine r

theorem mem_iff (i : Fin A.n) (v : Q) : (v : ℝ²) ∈ A.curve i ↔ v ∈ A.edge i := by
  constructor
  · intro h
    obtain ⟨j,hj⟩ := A.covers v v.property (A.on i h)
    obtain ⟨r,hr,he⟩ := A.asInterval i ▸ h
    obtain rfl : r = A.param j := A.inj (he.trans hj.symm)
    have h₁ := A.param.le_iff_le.mp hr.1
    have h₂ := A.param.le_iff_le.mp hr.2
    have alleq : j = i.castSucc ∨ j = i.succ := by
      change i.val ≤ j.val at h₁
      change j.val ≤ i.val + 1 at h₂
      by_cases hj' : j.val = i.val
      · exact Or.inl (Fin.ext hj')
      · exact Or.inr (Fin.ext (by change j.val = i.val+1; omega))
    have e : A.pt j = v := Subtype.ext hj
    rcases alleq with rfl | rfl <;> simp [edge,← e]
  · intro h
    rcases mem_insert.mp h with rfl | h
    · exact left_mem_segment _ _ _
    obtain rfl := mem_singleton.mp h
    exact right_mem_segment _ _ _

theorem uniqueOutside {i j : Fin A.n} {x : ℝ²} (hx : x ∉ Q)
    (hi : x ∈ A.curve i) (hj : x ∈ A.curve j) : i = j := by
  obtain ⟨r,hr,rfl⟩ := A.asInterval i ▸ hi
  obtain ⟨s,hs,eq⟩ := A.asInterval j ▸ hj
  obtain rfl := A.inj eq
  have forbid {u v : Fin A.n} (hlt : u < v) (hu : s ≤ A.param u.succ)
      (hv : A.param v.castSucc ≤ s) : False := by
    have ord : A.param u.succ ≤ A.param v.castSucc := A.param.monotone (by simpa using hlt)
    have heq := le_antisymm hv (hu.trans ord)
    exact hx (heq ▸ A.vertex_mem v.castSucc)
  rcases lt_trichotomy i j with h | h | h
  · exact (forbid h hr.2 hs.1).elim
  · exact h
  · exact (forbid h hs.2 hr.1).elim

theorem simple {i j : Fin A.n} (he : A.edge i = A.edge j) : i = j := by
  have low (u v : Fin A.n) (h : A.edge u = A.edge v) : v ≤ u := by
    have hh : A.pt u.castSucc ∈ A.edge v := h ▸ mem_insert_self _ _
    rcases mem_insert.mp hh with hh | hh
    · exact le_of_eq ((Fin.castSucc_inj.mp (A.pt_inj hh)).symm)
    · have hv := congrArg Fin.val (A.pt_inj (mem_singleton.mp hh))
      change u.val = v.val + 1 at hv
      exact Fin.le_def.mpr (by omega)
  exact le_antisymm (low j i he.symm) (low i j he)

end Chain

private theorem unique_meet {l r : AffineSubspace ℝ ℝ²} (hl : IsLine l) (hr : IsLine r)
    (hne : l ≠ r) {x y : ℝ²} (xl : x ∈ l) (xr : x ∈ r) (yl : y ∈ l) (yr : y ∈ r) : x = y := by
  by_contra hxy
  exact hne ((Erdos211.line_pair_eq hl xl yl hxy).symm.trans (Erdos211.line_pair_eq hr xr yr hxy))

variable {Q : Finset ℝ²} {L : Finset (AffineSubspace ℝ ℝ²)}
  (A : (l : L) → Chain Q l.val)

private abbrev Tag := (l : L) × Fin (A l).n
private noncomputable abbrev endpoints (e : Tag A) := (A e.1).edge e.2
private abbrev carrier (e : Tag A) := (A e.1).curve e.2

private lemma tagged_simple (lines : ∀ l : L, IsLine l.val) : Function.Injective (endpoints A) := by
  rintro ⟨l,i⟩ ⟨r,j⟩ eq
  change (A l).edge i = (A r).edge j at eq
  have same : l = r := by
    by_contra h
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1 < ((A l).edge i).card by rw [Chain.edge_card]; decide)
    have onl (v : Q) (hv : v ∈ (A l).edge i) : v.val ∈ l.val := (A l).on i (((A l).mem_iff i v).mpr hv)
    have onr (v : Q) (hv : v ∈ (A l).edge i) : v.val ∈ r.val := (A r).on j (((A r).mem_iff j v).mpr (eq ▸ hv))
    exact hxy (Subtype.ext (unique_meet (lines l) (lines r) (fun e => h (Subtype.ext e))
      (onl x hx) (onr x hx) (onl y hy) (onr y hy)))
  subst r
  obtain rfl := (A l).simple eq
  rfl

private noncomputable def bad : Finset (Tag A × Tag A) :=
  univ.filter fun e => e.1 ≠ e.2 ∧ ∃ z : ℝ², z ∉ Q ∧ z ∈ carrier A e.1 ∧ z ∈ carrier A e.2

private lemma lines_ne {a b : Tag A} (h : (a,b) ∈ bad A) : a.1 ≠ b.1 := by
  rcases a with ⟨l,i⟩; rcases b with ⟨r,j⟩
  obtain ⟨hne,z,hz,hi,hj⟩ := (mem_filter.mp h).2
  change l ≠ r
  rintro rfl
  have eq : i = j := (A l).uniqueOutside hz hi hj
  subst j
  exact hne rfl

private lemma bad_card (lines : ∀ l : L, IsLine l.val) : (bad A).card ≤ L.card^2 := by
  let code (u : bad A) : L × L := (u.val.1.1,u.val.2.1)
  have inj : Function.Injective code := by
    rintro ⟨⟨⟨l,i⟩,⟨r,j⟩⟩,hu⟩ ⟨⟨⟨l',i'⟩,⟨r',j'⟩⟩,hv⟩ eq
    obtain ⟨e₁,e₂⟩ : l = l' ∧ r = r' := Prod.mk.inj eq
    subst l'; subst r'
    obtain ⟨_,x,hx,hi,hj⟩ := (mem_filter.mp hu).2
    obtain ⟨_,y,hy,hi',hj'⟩ := (mem_filter.mp hv).2
    have hne : l ≠ r := lines_ne A hu
    obtain rfl := unique_meet (lines l) (lines r) (fun e => hne (Subtype.ext e))
      ((A l).on i hi) ((A r).on j hj) ((A l).on i' hi') ((A r).on j' hj')
    obtain rfl := (A l).uniqueOutside hy hi hi'
    obtain rfl := (A r).uniqueOutside hy hj hj'
    rfl
  simpa [sq] using Fintype.card_le_of_injective code inj

private lemma four {a b : Tag A} (lines : ∀ l : L, IsLine l.val) (hab : (a,b) ∈ bad A) :
    (endpoints A a ∪ endpoints A b).card = 4 := by
  obtain ⟨_,z,hz,ha,hb⟩ := (mem_filter.mp hab).2
  have hd : Disjoint (endpoints A a) (endpoints A b) := by
    refine disjoint_left.mpr fun v hv hw => ?_
    have e : (v : ℝ²) = z := unique_meet (lines a.1) (lines b.1)
      (fun e => lines_ne A hab (Subtype.ext e))
      ((A _).on a.2 (((A _).mem_iff a.2 v).mpr hv)) ((A _).on b.2 (((A _).mem_iff b.2 v).mpr hw))
      ((A _).on a.2 ha) ((A _).on b.2 hb)
    exact hz (e ▸ v.property)
  rw [card_union_of_disjoint hd,Chain.edge_card,Chain.edge_card]


/-- Draw all segments and number them by natural numbers, as required by the reduction. -/
theorem drawing : ∀ (Q : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)) (k : ℕ), 2 ≤ k →
  (∀ l ∈ L, IsLine l ∧ k ≤ ((Q : Set ℝ²) ∩ (l : Set ℝ²)).ncard) →
  ∃ (E : Finset ℕ) (edge : ℕ → Finset Q) (curve : ℕ → Set ℝ²) (C : Finset (ℕ × ℕ)),
  (∀ i ∈ E, ∃ x y : Q, x ≠ y ∧ edge i = {x,y} ∧
    curve i = segment ℝ (x : ℝ²) (y : ℝ²) ∧
    ∀ v : Q, (v : ℝ²) ∈ curve i → v ∈ edge i) ∧
  Set.InjOn edge (E : Set ℕ) ∧
  (∀ i ∈ E, ∀ j ∈ E, i ≠ j → (i,j) ∉ C → curve i ∩ curve j ⊆ Subtype.val '' ((edge i ∩ edge j : Finset Q) : Set Q)) ∧
  (∀ ij ∈ C, (edge ij.1 ∪ edge ij.2).card = 4) ∧
  (k-1)*L.card ≤ E.card ∧ C.card ≤ L.card^2 := by
  intro Q L k hk hl
  let A (l : L) := (build Q l.val (hl l.val l.property).1 (hk.trans (hl l.val l.property).2)).val
  have hline (l : L) := (hl l.val l.property).1
  have count (l : L) : k-1 ≤ (A l).n := by
    have h := (build Q l.val (hl l.val l.property).1 (hk.trans (hl l.val l.property).2)).property
    change (A l).n + 1 = _ at h
    have := (hl l.val l.property).2
    omega
  let encode (e : Tag A) : ℕ := (Fintype.equivFin (Tag A) e).val
  have inj : Function.Injective encode := Fin.val_injective.comp (Fintype.equivFin _).injective
  let both := Prod.map encode encode
  let E := univ.image encode
  let C := (bad A).image both
  let edge := Function.extend encode (endpoints A) (fun _ => ∅)
  let curve := Function.extend encode (carrier A) (fun _ => ∅)
  have e_eq (x : Tag A) : edge (encode x) = endpoints A x := inj.extend_apply _ _ x
  have c_eq (x : Tag A) : curve (encode x) = carrier A x := inj.extend_apply _ _ x
  have hE : E.card = Fintype.card (Tag A) := (card_image_of_injective univ inj).trans card_univ
  refine ⟨E,edge,curve,C,?_,?_,?_,?_,?_,card_image_le.trans (bad_card A hline)⟩
  · intro i hi
    obtain ⟨⟨l,j⟩,_,rfl⟩ := mem_image.mp hi
    rw [e_eq,c_eq]
    exact ⟨_,_,(A l).ends_ne j,rfl,rfl,fun v => ((A l).mem_iff j v).mp⟩
  · intro i hi j hj he
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    obtain ⟨y,_,rfl⟩ := mem_image.mp hj
    rw [e_eq,e_eq] at he
    exact congrArg encode (tagged_simple A hline he)
  · intro i hi j hj hne he z hz
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    obtain ⟨b,_,rfl⟩ := mem_image.mp hj
    obtain ⟨ha,hb⟩ := hz
    rw [c_eq] at ha hb
    have hzQ : z ∈ Q := by
      by_contra h
      exact he (mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_univ _,fun eq => hne (congrArg encode eq),z,h,ha,hb⟩,rfl⟩)
    refine ⟨⟨z,hzQ⟩,?_,rfl⟩
    rw [e_eq,e_eq]
    exact mem_inter.mpr ⟨((A a.1).mem_iff _ _).mp ha,((A b.1).mem_iff _ _).mp hb⟩
  · intro ij hij
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hij
    change (edge (encode a) ∪ edge (encode b)).card = 4
    rw [e_eq,e_eq]
    exact four A hline hab
  · rw [hE,Fintype.card_sigma]
    calc (k-1)*L.card = ∑ _l : L, (k-1) := by simp [Nat.mul_comm]
         _ ≤ ∑ l : L, Fintype.card (Fin (A l).n) := sum_le_sum fun l _ => by simpa using count l

end OMA.Segments1069


namespace OMA.ST105
open Finset EuclideanGeometry
open scoped EuclideanGeometry Classical

theorem straight : OMA.R_Erdos1069_erdos_1069_R1.H1 := by
  intro Q S E edge curve drawn
  apply OMA.Grid652.plane_drawing_bound Q S E edge curve
  intro i hi
  obtain ⟨x,y,hne,he,hc,hv⟩ := drawn i hi
  refine ⟨x,y,hne,he,Path.segment x.val y.val,?_,hc.trans (Path.range_segment _ _).symm,hv⟩
  exact (AffineMap.lineMap_injective ℝ (fun h => hne (Subtype.ext h))).comp Subtype.val_injective

/-- Uniform rich-line estimate, including the sparse regime where k exceeds √n. -/
theorem rich (Q : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)) (k : ℕ) (hk : 2 ≤ k)
    (hl : ∀ l ∈ L, IsLine l ∧ k ≤ ((Q : Set ℝ²) ∩ (l : Set ℝ²)).ncard) :
    k^3 * L.card ≤ 2304 * (Q.card^2 + k^2 * Q.card) := by
  classical
  by_cases hm : L.card = 0
  · simp [hm]
  obtain ⟨l,hlL⟩ := Finset.card_pos.mp (by omega : 0 < L.card)
  have kn : k ≤ Q.card := (hl l hlL).2.trans (by
    simpa only [Set.ncard_coe_finset] using
      (Set.ncard_le_ncard (Set.inter_subset_left : (Q : Set ℝ²) ∩ (l : Set ℝ²) ⊆ Q) Q.finite_toSet))
  by_cases hv : 4 ≤ Q.card
  · obtain ⟨E,edge,curve,C,drawn,inj,meet,four,he,hc⟩ := OMA.Segments1069.drawing Q L k hk hl
    have hkm : k * L.card ≤ 2 * E.card := by
      have h := Nat.mul_le_mul_right L.card (show k ≤ 2*(k-1) by omega)
      nlinarith only [he,h]
    by_cases dense : 12 * Q.card ≤ E.card
    · have two (i) (hi : i ∈ E) : (edge i).card = 2 := by
        obtain ⟨x,y,hne,hed,_⟩ := drawn i hi
        simp [hed,hne]
      have cross := OMA.Crossing.cubic_crossing_bound E C edge
        (fun ij => edge ij.1 ∪ edge ij.2) two four
        (by simpa only [Fintype.card_coe] using hv) (by simpa only [Fintype.card_coe] using dense)
        (OMA.R_Erdos1069_erdos_1069_R1.induced_edges straight E edge curve C drawn inj meet)
      simp only [Fintype.card_coe] at cross
      have hbound := cross.trans (Nat.mul_le_mul_left _ hc)
      have hpow := Nat.pow_le_pow_left hkm 3
      have main : k^3 * L.card ≤ 2304 * Q.card^2 := by
        apply Nat.le_of_mul_le_mul_left (c := L.card^2) _ (by positivity)
        nlinarith only [hpow,hbound]
      omega
    · have hs : k * L.card ≤ 24 * Q.card := by omega
      calc k^3 * L.card = (k*L.card) * k^2 := by ring
           _ ≤ (24*Q.card) * k^2 := Nat.mul_le_mul_right _ hs
           _ ≤ _ := by nlinarith only [Nat.zero_le (k^2*Q.card), Nat.zero_le (Q.card^2)]
  · have ks : k^3 ≤ 3^3 := Nat.pow_le_pow_left (by omega) 3
    have hsub : L ⊆ Erdos211.determinedLines Q := fun l h =>
      Erdos211.determinedLines_eq.mpr ⟨(hl l h).1,hk.trans (hl l h).2⟩
    have hm' : L.card ≤ Q.card^2 := calc
      L.card ≤ (Erdos211.determinedLines Q).card := Finset.card_le_card hsub
      _ ≤ Q.offDiag.card := Finset.card_image_le
      _ ≤ Q.card^2 := by rw [Finset.offDiag_card, pow_two]; omega
    have small := Nat.mul_le_mul ks hm'
    nlinarith only [small, Nat.zero_le (Q.card^2), Nat.zero_le (k^2*Q.card)]
end OMA.ST105

/- Licence for the reproduced incidence proof from PR 2759.

Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/

/- Incidence, scalar and counting lemmas for four-colour marked line families. -/

namespace PencilLocal
open EuclideanGeometry Finset
open scoped Classical

theorem marked_injections {A : Finset (AffineSubspace ℝ ℝ²)} {S V0 V1 V2 V3 : Finset ℝ²}
    {x y z : AffineSubspace ℝ ℝ² → ℝ²}
    (hd : [V0,V1,V2,V3].Pairwise Disjoint)
    (hm : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      x L ∈ V0 ∧ x L ∈ L ∧ y L ∈ V1 ∧ y L ∈ L ∧ z L ∈ V2 ∧ z L ∈ L ∧
      (∃ w ∈ V3, w ∈ L) ∧ (x L) 0 ≠ (y L) 0) :
    Set.InjOn (fun L => (y L,z L)) (A : Set _) ∧
    Set.InjOn (fun L => (y L,x L)) (A : Set _) ∧
    Set.InjOn (fun L => (x L,z L)) (A : Set _) := by
  have ds : Disjoint V0 V1 ∧ Disjoint V0 V2 ∧ Disjoint V0 V3 ∧
      Disjoint V1 V2 ∧ Disjoint V1 V3 ∧ Disjoint V2 V3 := by
    simpa [List.pairwise_cons,and_assoc] using hd
  have inj (f g : AffineSubspace ℝ ℝ² → ℝ²)
      (h : ∀ L ∈ A, f L ∈ L ∧ g L ∈ L ∧ f L ≠ g L) :
      Set.InjOn (fun L => (f L,g L)) (A : Set _) := by
    intro L hL M hM e
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj e
    obtain ⟨hf,hg,hn⟩ := h L hL
    obtain ⟨hf',hg',hn'⟩ := h M hM
    have qL := OMA.R_Erdos101_erdos_101_R2_H1_R2.line_eq_of_mem_linesWithPointsFor
      (hm L hL).1 hf hg hn
    have qM := OMA.R_Erdos101_erdos_101_R2_H1_R2.line_eq_of_mem_linesWithPointsFor
      (hm M hM).1 hf' hg' hn'
    rw [← qL, ← qM, h₁, h₂]
  refine ⟨inj y z ?_,inj y x ?_,inj x z ?_⟩ <;> intro L hL <;>
    obtain ⟨_,hx,hxL,hy,hyL,hz,hzL,_,_⟩ := hm L hL
  · exact ⟨hyL,hzL,fun e => Finset.disjoint_left.mp ds.2.2.2.1 hy (e ▸ hz)⟩
  · exact ⟨hyL,hxL,fun e => Finset.disjoint_left.mp ds.1 hx (e ▸ hy)⟩
  · exact ⟨hxL,hzL,fun e => Finset.disjoint_left.mp ds.2.1 hx (e ▸ hz)⟩

end PencilLocal

/- Rich rows and pairs of rows with many common marked inputs and outputs. -/

open Finset
open scoped Classical
namespace PencilElekesPairs

private theorem threshold_sum {ι : Type*} (J : Finset ι) (f : ι → ℝ) {t M : ℝ}
    (ht : 0 ≤ t) (cap : ∀ i ∈ J, f i ≤ M) :
    (∑ i ∈ J, f i) ≤ (J.card:ℝ)*t + ((J.filter (fun i => t ≤ f i)).card:ℝ)*M := by
  classical
  calc
    _ ≤ ∑ i ∈ J, (t + if t ≤ f i then M else 0) := by
      refine Finset.sum_le_sum fun i hi => ?_
      split_ifs with h
      · linarith [cap i hi]
      · linarith
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_filter]; simp

theorem heavy_rows {ι α : Type*} [DecidableEq α] (E : Finset ι) (Y : Finset α)
    (row : ι → α) {n : ℕ} {θ : ℝ} (hn : 0 < n) (ht : 0 < θ) (hy : Y.card ≤ n)
    (inside : ∀ i ∈ E, row i ∈ Y) (cap : ∀ y ∈ Y, (E.filter (fun i => row i = y)).card ≤ n)
    (dense : 2*θ*(n:ℝ)^2 ≤ E.card) :
    θ*(n:ℝ) ≤ ((Y.filter (fun y => θ*(n:ℝ) ≤ ((E.filter (fun i => row i = y)).card:ℝ))).card:ℝ) := by
  classical
  let f (y : α) := (E.filter (fun i => row i = y)).card
  have sum : (E.card:ℝ) = ∑ y ∈ Y, (f y : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise (f := row) inside
  have total := threshold_sum Y (fun y => (f y : ℝ)) (t := θ*(n:ℝ)) (M := (n:ℝ))
    (by positivity) (fun y h => by exact_mod_cast cap y h)
  have sm : (Y.card:ℝ)*(θ*n) ≤ (n:ℝ)*(θ*n) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hy) (by positivity)
  apply le_of_mul_le_mul_right (a := (n:ℝ)) _ (by exact_mod_cast hn)
  change θ * n * n ≤ ((Y.filter (fun y => θ * n ≤ (f y:ℝ))).card:ℝ) * n
  rw [←sum] at total
  nlinarith

private theorem overlap {ι α : Type*} [DecidableEq α] (J : Finset ι) (W : Finset α)
    (D : ι → Finset α) (inside : ∀i∈J, D i ⊆ W) :
    (∑ i ∈ J, (D i).card)^2 ≤ W.card * ∑ p ∈ J ×ˢ J, (D p.1 ∩ D p.2).card := by
  classical
  let a (i : ι) (j : α) : ℕ := if j ∈ D i then 1 else 0
  have count : (∑ j ∈ W, ∑ i ∈ J, a i j) = ∑ i ∈ J, (D i).card := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i hi => (Finset.card_eq_sum_ite (inside i hi)).symm
  have pair (i j : ι) (hi : i ∈ J) :
      ∑ k ∈ W, a i k * a j k = (D i ∩ D j).card := by
    calc
      _ = ∑ k ∈ W, if k ∈ D i ∩ D j then 1 else 0 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [a, Finset.mem_inter]
        split_ifs <;> simp_all
      _ = _ := (Finset.card_eq_sum_ite (Finset.inter_subset_left.trans (inside i hi))).symm
  have squares : (∑ j ∈ W, (∑ i ∈ J, a i j)^2) = ∑ p ∈ J ×ˢ J, (D p.1 ∩ D p.2).card := by
    simp only [sq, Finset.sum_mul_sum, Finset.sum_product]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => pair i j hi
  have cs := sq_sum_le_card_mul_sum_sq (s := W) (f := fun j => ∑ i ∈ J, a i j)
  rw [count,squares] at cs
  exact_mod_cast cs

set_option maxHeartbeats 1200000 in
theorem good_pairs {ι α β : Type*} [DecidableEq α] [DecidableEq β]
    (T : Finset ι) (X : Finset α) (Z : Finset β) (I : ι → Finset α) (O : ι → Finset β)
    {n : ℕ} {θ : ℝ} (hn : 0 < n) (ht : 0 < θ) (hx : X.card ≤ n) (hz : Z.card ≤ n)
    (supp : ∀ i ∈ T, I i ⊆ X ∧ O i ⊆ Z)
    (rich : ∀ i ∈ T, θ*(n:ℝ) ≤ (I i).card ∧ θ*(n:ℝ) ≤ (O i).card) :
    (θ^4/2)*(T.card:ℝ)^2 ≤ (((T ×ˢ T).filter (fun p =>
      (θ^4/2)*(n:ℝ) ≤ ((I p.1 ∩ I p.2).card : ℝ) ∧
      (θ^4/2)*(n:ℝ) ≤ ((O p.1 ∩ O p.2).card : ℝ))).card : ℝ) := by
  classical
  let D (i : ι) := I i ×ˢ O i
  let J := T ×ˢ T
  let W := X ×ˢ Z
  let V (p : ι × ι) := (D p.1 ∩ D p.2).card
  let τ := θ^4/2
  have Dsub (i) (hi : i ∈ T) : D i ⊆ W := Finset.product_subset_product (supp i hi).1 (supp i hi).2
  have wcap : W.card ≤ n^2 := by simpa [W,pow_two] using Nat.mul_le_mul hx hz
  have vcap (p) (hp : p ∈ J) : (V p:ℝ) ≤ (n:ℝ)^2 := by
    have h : V p ≤ n^2 := (Finset.card_le_card (Finset.inter_subset_left.trans (Dsub p.1 (Finset.mem_product.mp hp).1))).trans wcap
    exact_mod_cast h
  have lower : (T.card:ℝ)*(θ*(n:ℝ))^2 ≤ ∑ i ∈ T, ((D i).card:ℝ) := by
    calc _ = ∑ _i ∈ T, (θ*(n:ℝ))^2 := by simp
         _ ≤ _ := by
           refine Finset.sum_le_sum fun i hi => ?_
           rw [show D i = I i ×ˢ O i by rfl, Finset.card_product, Nat.cast_mul, sq]
           exact mul_le_mul (rich i hi).1 (rich i hi).2 (by positivity) (by positivity)
  have cs : (∑ i ∈ T, ((D i).card:ℝ))^2 ≤ (W.card:ℝ) * ∑ p ∈ J, (V p:ℝ) := by
    exact_mod_cast overlap T W D Dsub
  have wreal : (W.card:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast wcap
  have non : 0 ≤ ∑ p ∈ J, (V p:ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have raw : θ^4*(T.card:ℝ)^2*(n:ℝ)^2 ≤ ∑ p ∈ J, (V p:ℝ) := by
    apply le_of_mul_le_mul_right (a := (n:ℝ)^2) _ (by positivity)
    calc _ = ((T.card:ℝ)*(θ*(n:ℝ))^2)^2 := by ring
         _ ≤ (∑ i ∈ T, ((D i).card:ℝ))^2 := pow_le_pow_left₀ (by positivity) lower 2
         _ ≤ _ := cs
         _ ≤ (n:ℝ)^2 * ∑ p ∈ J, (V p:ℝ) := mul_le_mul_of_nonneg_right wreal non
         _ = _ := mul_comm _ _
  let P := J.filter (fun p => τ*(n:ℝ)^2 ≤ (V p:ℝ))
  have high : τ*(T.card:ℝ)^2 ≤ (P.card:ℝ) := by
    have t := threshold_sum J (fun p => (V p:ℝ)) (t := τ*(n:ℝ)^2) (M := (n:ℝ)^2)
      (by dsimp [τ]; positivity) vcap
    have jc : (J.card:ℝ) = (T.card:ℝ)^2 := by simp [J,pow_two]
    rw [jc] at t
    change _ ≤ (T.card:ℝ)^2 * (τ*(n:ℝ)^2) + (P.card:ℝ)*(n:ℝ)^2 at t
    apply le_of_mul_le_mul_right (a := (n:ℝ)^2) _ (by positivity)
    dsimp only [τ] at t ⊢
    linarith only [t,raw]
  refine high.trans ?_
  exact_mod_cast (Finset.card_le_card (show P ⊆ (T ×ˢ T).filter (fun p =>
      τ*(n:ℝ) ≤ ((I p.1 ∩ I p.2).card : ℝ) ∧ τ*(n:ℝ) ≤ ((O p.1 ∩ O p.2).card : ℝ)) by
    intro p hp
    obtain ⟨pj,large⟩ := Finset.mem_filter.mp hp
    have hi := (Finset.mem_product.mp pj).1
    have capI : ((I p.1 ∩ I p.2).card:ℝ) ≤ n := by
      exact_mod_cast (Finset.card_le_card (Finset.inter_subset_left.trans (supp _ hi).1)).trans hx
    have capO : ((O p.1 ∩ O p.2).card:ℝ) ≤ n := by
      exact_mod_cast (Finset.card_le_card (Finset.inter_subset_left.trans (supp _ hi).2)).trans hz
    have eq : (V p:ℝ) = ((I p.1 ∩ I p.2).card:ℝ) * ((O p.1 ∩ O p.2).card:ℝ) := by
      simp only [V,D,Finset.product_inter_product,Finset.card_product,Nat.cast_mul]
    rw [eq] at large
    refine Finset.mem_filter.mpr ⟨pj, ?_, ?_⟩
    · apply le_of_mul_le_mul_right (a := (n:ℝ)) _ (by exact_mod_cast hn)
      calc τ*n*n = τ*(n:ℝ)^2 := by ring
           _ ≤ _ := large
           _ ≤ _ := mul_le_mul_of_nonneg_left capO (by positivity)
    · apply le_of_mul_le_mul_right (a := (n:ℝ)) _ (by exact_mod_cast hn)
      calc τ*n*n = τ*(n:ℝ)^2 := by ring
           _ ≤ _ := large
           _ ≤ (n:ℝ)*((O p.1 ∩ O p.2).card:ℝ) := mul_le_mul_of_nonneg_right capI (by positivity)
           _ = _ := mul_comm _ _))

end PencilElekesPairs

/- Common inputs and outputs give two rich homotheties. Their fixed vectors
pin both rows unless the original slopes agree. -/

namespace PencilVector
open Finset
open scoped Classical
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem common_output {s t : ℝ} {y z u v : V} (ht : t ≠ 0)
    (same : y+s • u=z+t • v) :
    v=(s/t) • u+t⁻¹ • (y-z) := by
  have h : t • v=s • u+(y-z) := by
    calc
      t • v = (z+t • v)-z := by abel
      _ = _ := by rw [←same]; abel
  calc
    v = t⁻¹ • (t • v) := by rw [smul_smul,inv_mul_cancel₀ ht,one_smul]
    _ = (s/t) • u+t⁻¹ • (y-z) := by rw [h,smul_add,smul_smul,div_eq_inv_mul]

theorem common_input {s t : ℝ} (ht : t ≠ 0) (y z u : V) :
    y+s • u=(s/t) • (z+t • u)+(y-(s/t) • z) := by
  rw [smul_add,smul_smul,div_mul_cancel₀ _ ht]; abel

/-- The input and output quotients have the same multiplier and locate a
simultaneous fixed input/output incidence of the two original rows. -/
theorem fixed_pair {s t m : ℝ} {y z b c : V} (ht : t≠0) (hm : m≠1)
    (hmst : m=s/t) (hb : b=t⁻¹ • (y-z)) (hc : c=y-m • z) :
    let u := (1-m)⁻¹ • b
    let v := (1-m)⁻¹ • c
    y=v-s • u ∧ z=v-t • u := by
  dsimp only
  have hn : 1-m≠0 := sub_ne_zero.mpr (Ne.symm hm)
  have hb' : t • b=y-z := by rw [hb,smul_smul,mul_inv_cancel₀ ht,one_smul]
  have hst : m*t=s := (eq_div_iff ht).mp hmst
  have hpin : ∀ (w : V) (k : ℝ), (1-m) • w=c-k • b → w=(1-m)⁻¹ • c-k • ((1-m)⁻¹ • b) := by
    intro w k h
    calc
      w=(1-m)⁻¹ • ((1-m) • w) := by rw [smul_smul,inv_mul_cancel₀ hn,one_smul]
      _=(1-m)⁻¹ • c-k • ((1-m)⁻¹ • b) := by rw [h,smul_sub,smul_comm (1-m)⁻¹ k]
  apply And.intro
  · apply hpin
    rw [←hst,←smul_smul,hb',hc,smul_sub,sub_smul,one_smul]
    abel
  · apply hpin
    rw [hb',hc,sub_smul,one_smul]
    abel

/-- Each fixed pair of quotients with multiplier different from one has
at most sixteen ordered preimages if every affine pencil has at most four rows. -/
theorem joint_fiber_cap {ι : Type*} [DecidableEq ι]
    (T : Finset ι) (G : Finset (ι × ι)) (hG : G ⊆ T ×ˢ T)
    (r : ι → ℝ) (Y : ι → V) (nz : ∀ i ∈ T, r i ≠ 0)
    (cap : ∀ U V' : V, (T.filter (fun i => Y i=V'-r i • U)).card≤4)
    (m : ℝ) (b c : V) (hm : m≠1) :
    (G.filter (fun ij => r ij.1/r ij.2=m ∧
      (r ij.2)⁻¹ • (Y ij.1-Y ij.2)=b ∧ Y ij.1-m • Y ij.2=c)).card ≤ 16 := by
  classical
  let D := T.filter fun i => Y i=(1-m)⁻¹ • c-r i • ((1-m)⁻¹ • b)
  have sub : G.filter (fun ij => r ij.1/r ij.2=m ∧
      (r ij.2)⁻¹ • (Y ij.1-Y ij.2)=b ∧ Y ij.1-m • Y ij.2=c) ⊆ D ×ˢ D := by
    intro ij hij
    obtain ⟨hij,h1,h2,h3⟩ := mem_filter.mp hij
    obtain ⟨hi,hj⟩ := mem_product.mp (hG hij)
    obtain ⟨fp,fq⟩ := fixed_pair (nz ij.2 hj) hm h1.symm h2.symm h3.symm
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hi,fp⟩,mem_filter.mpr ⟨hj,fq⟩⟩
  have bound : D.card≤4 := cap _ _
  calc
    _ ≤ (D ×ˢ D).card := card_le_card sub
    _ = D.card*D.card := card_product ..
    _ ≤ 16 := Nat.mul_le_mul bound bound

end PencilVector

/- Finite averaging for pairs of affine maps and their two compositions. -/

namespace PencilElekesCount

open Finset
open scoped Classical

theorem slope_mass {κ : Type*} (S : Finset κ) (m u v : κ → ℕ) {K M : ℕ}
    (capacity : ∀ i ∈ S, m i ≤ K*u i*v i) (peak : ∀ i ∈ S, m i ≤ M) :
    (∑ i ∈ S, m i)^2 ≤ K*M*(∑ i ∈ S, u i)*(∑ i ∈ S, v i) := by
  have hs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S
    (r := m) (f := fun i => (K*M)*u i) (g := v)
    (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _) (by
      intro i hi
      calc
        (m i)^2 = m i*m i := by ring
        _ ≤ (K*u i*v i)*M := Nat.mul_le_mul (capacity i hi) (peak i hi)
        _ = K*M*u i*v i := by ring)
  simpa only [← Finset.mul_sum] using hs

private theorem bounded_fibers {α β : Type*} (E : Finset α) (D : Finset β) (f : α → β)
    {K : ℕ} (hit : ∀ i ∈ E, f i ∈ D) (bound : ∀ j ∈ D, (E.filter (fun i => f i = j)).card ≤ K) :
    E.card ≤ D.card*K := by
  calc
    E.card = ∑ j ∈ D, (E.filter (fun i => f i = j)).card := Finset.card_eq_sum_card_fiberwise hit
    _ ≤ ∑ _ ∈ D, K := Finset.sum_le_sum bound
    _ = _ := by simp

theorem quotient_mass {α β γ κ : Type*} (E : Finset α) (U : Finset β) (V : Finset γ)
    (l : α → β) (r : α → γ) (s : β → κ) (t : γ → κ)
    (left : ∀ e ∈ E, l e ∈ U) (right : ∀ e ∈ E, r e ∈ V)
    (aligned : ∀ e ∈ E, s (l e) = t (r e)) {K M : ℕ}
    (joint : ∀ u ∈ U, ∀ v ∈ V, (E.filter fun e => l e=u ∧ r e=v).card ≤ K)
    (peak : ∀ k : κ, (E.filter fun e => s (l e)=k).card ≤ M) :
    E.card^2 ≤ K*M*U.card*V.card := by
  classical
  let S := U.image s ∪ V.image t
  have leftS : ∀ u ∈ U, s u ∈ S := fun u hu => mem_union_left _ (mem_image_of_mem _ hu)
  have rightS : ∀ v ∈ V, t v ∈ S := fun v hv => mem_union_right _ (mem_image_of_mem _ hv)
  let Es := fun k => E.filter fun e => s (l e) = k
  let Us := fun k => U.filter fun u => s u = k
  let Vs := fun k => V.filter fun v => t v = k
  have sizes : ∀ k ∈ S, (Es k).card ≤ K*(Us k).card*(Vs k).card := by
    intro k _
    have hit : ∀ e ∈ Es k, (l e,r e) ∈ Us k ×ˢ Vs k := by
      intro e he
      obtain ⟨he,hk⟩ := Finset.mem_filter.mp he
      exact Finset.mem_product.mpr ⟨mem_filter.mpr ⟨left e he,hk⟩,
        mem_filter.mpr ⟨right e he,(aligned e he).symm.trans hk⟩⟩
    have bound := bounded_fibers (K := K) (Es k) (Us k ×ˢ Vs k) (fun e => (l e,r e)) hit (by
      intro p hp
      obtain ⟨hu,hv⟩ := mem_product.mp hp
      refine (card_le_card ?_).trans (joint p.1 (mem_filter.mp hu).1 p.2 (mem_filter.mp hv).1)
      rintro e he
      simp only [Finset.mem_filter] at he ⊢
      exact ⟨(mem_filter.mp he.1).1,congrArg Prod.fst he.2,congrArg Prod.snd he.2⟩)
    simpa [card_product, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using bound
  have countE : E.card = ∑ k ∈ S, (Es k).card :=
    Finset.card_eq_sum_card_fiberwise (fun e he => leftS (l e) (left e he))
  have countU : U.card = ∑ k ∈ S, (Us k).card := Finset.card_eq_sum_card_fiberwise leftS
  have countV : V.card = ∑ k ∈ S, (Vs k).card := Finset.card_eq_sum_card_fiberwise rightS
  rw [countE,countU,countV]
  exact slope_mass S (fun k => (Es k).card) (fun k => (Us k).card) (fun k => (Vs k).card)
    sizes (fun k _ => peak k)

theorem fixed_ratio_pairs {ι : Type*} (R : Finset ι) (E : Finset (ι × ι)) (r : ι → ℝ)
    (sub : E ⊆ R ×ˢ R) (nonzero : ∀ i ∈ R, r i ≠ 0) {P : ℕ}
    (parallel : ∀ b : ℝ, (R.filter fun i => r i=b).card ≤ P) (ratio : ℝ) :
    (E.filter fun p => r p.1 / r p.2 = ratio).card ≤ R.card * P := by
  classical
  let F := E.filter fun p => r p.1 / r p.2 = ratio
  apply bounded_fibers F R Prod.snd (fun e he => (mem_product.mp (sub (mem_filter.mp he).1)).2)
  intro j hj
  have hsub (i : ι × ι) (hi : i ∈ F.filter (fun e => e.2=j)) :
      i.1 ∈ R.filter (fun x => r x=ratio*r j) := by
    obtain ⟨hi,hj'⟩ := mem_filter.mp hi
    obtain ⟨he,rat⟩ := mem_filter.mp hi
    rw [hj', div_eq_iff (nonzero _ hj)] at rat
    exact mem_filter.mpr ⟨(mem_product.mp (sub he)).1,rat⟩
  refine (Finset.card_le_card_of_injOn Prod.fst hsub ?_).trans (parallel _)
  intro i hi v hv eqn
  exact Prod.ext eqn ((mem_filter.mp hi).2.trans (mem_filter.mp hv).2.symm)

private theorem linear_from_square {δ C n H p : ℝ} (hδ : 0 < δ) (hC : 0 < C)
    (hn : 0 < n) (hit : (δ/2)*n^2 ≤ H) (cap : H^2 ≤ 16*n*p*(C*n)*(C*n)) :
    (δ^2/(64*C^2))*n ≤ p := by
  have he := (pow_le_pow_left₀ (by positivity : 0 ≤ (δ/2)*n^2) hit 2).trans cap
  have scaled : (δ^2*n)*n^3 ≤ (64*C^2*p)*n^3 := by nlinarith only [he]
  have main := le_of_mul_le_mul_right scaled (by positivity : 0 < n^3)
  calc
    _ = (δ^2*n)/(64*C^2) := by ring
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr (by rw [mul_comm p]; exact main)

/-- A dense set of row pairs with linearly many left and right compositions,
and at most sixteen witnesses per nontranslation composition pair, contains
a linear parallel class. The translation pairs need no multiplicity bound. -/
theorem concentrated_slope {ι β γ : Type*} (R : Finset ι) (E : Finset (ι × ι))
    (U : Finset β) (V : Finset γ) (r : ι → ℝ) (l : ι × ι → β) (q : ι × ι → γ)
    (s : β → ℝ) (t : γ → ℝ) (sub : E ⊆ R ×ˢ R) (nonzero : ∀ i ∈ R, r i ≠ 0)
    (left : ∀ e ∈ E, l e ∈ U) (right : ∀ e ∈ E, q e ∈ V)
    (lratio : ∀ e ∈ E, s (l e) = r e.1 / r e.2)
    (rratio : ∀ e ∈ E, t (q e) = r e.1 / r e.2)
    (joint : ∀ u ∈ U, ∀ v ∈ V, s u ≠ 1 →
      (E.filter fun e => l e=u ∧ q e=v).card ≤ 16)
    {n : ℕ} {δ C : ℝ} (hn : 0 < n) (hδ : 0 < δ) (hC : 0 < C)
    (size : R.card ≤ n) (dense : δ*(n : ℝ)^2 ≤ E.card)
    (uSize : (U.card : ℝ) ≤ C*n) (vSize : (V.card : ℝ) ≤ C*n) :
    ∃ i ∈ R, min (δ/2) (δ^2/(64*C^2)) * n ≤ ((R.filter fun j => r j=r i).card : ℝ) := by
  classical
  have nr : 0 < (n : ℝ) := by exact_mod_cast hn
  have epos : (0 : ℝ) < E.card := lt_of_lt_of_le (by positivity : (0:ℝ)<δ*(n:ℝ)^2) dense
  obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0 < E.card by exact_mod_cast epos)
  have rne : R.Nonempty := ⟨e.1,(mem_product.mp (sub he)).1⟩
  obtain ⟨i,hi,hmax⟩ := R.exists_max_image (fun i => (R.filter fun j => r j = r i).card) rne
  let P := (R.filter (fun j => r j=r i)).card
  have peakSlope (a : ℝ) : (R.filter (fun j => r j=a)).card ≤ P := by
    by_cases h : ∃ j ∈ R, r j=a
    · obtain ⟨j,hj,rfl⟩ := h
      exact hmax j hj
    · have hzero : R.filter (fun j => r j=a) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j hj
        exact h ⟨j,(mem_filter.mp hj).1,(mem_filter.mp hj).2⟩
      simp [hzero]
  refine ⟨i,hi,?_⟩
  change min (δ/2) (δ^2/(64*C^2)) * n ≤ (P : ℝ)
  let eqs := E.filter fun e => r e.1/r e.2=1
  let F := E.filter fun e => r e.1/r e.2≠1
  have partition : eqs.card + F.card = E.card :=
    Finset.card_filter_add_card_filter_not (s := E) (fun e => r e.1/r e.2=1)
  have rs : (R.card : ℝ) ≤ n := by exact_mod_cast size
  by_cases many : δ/2*(n:ℝ)^2 ≤ (eqs.card : ℝ)
  · have count : eqs.card ≤ n*P :=
      (fixed_ratio_pairs R E r sub nonzero peakSlope 1).trans (Nat.mul_le_mul_right P size)
    have hreal : (eqs.card : ℝ) ≤ (n:ℝ)*P := by exact_mod_cast count
    have trim : δ/2*n ≤ P := by
      apply le_of_mul_le_mul_left (a := (n:ℝ)) _ nr
      calc
        _ = δ/2*(n:ℝ)^2 := by ring
        _ ≤ _ := many.trans hreal
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) nr.le).trans trim
  · have positive : δ/2*(n:ℝ)^2 ≤ (F.card : ℝ) := by
      have ps : (eqs.card:ℝ)+(F.card:ℝ)=(E.card:ℝ) := by exact_mod_cast partition
      linarith only [dense,ps,lt_of_not_ge many]
    have jointF (u) (hu : u∈U) (v) (hv : v∈V) :
        (F.filter fun e => l e=u ∧ q e=v).card ≤ 16 := by
      by_cases h : s u=1
      · have empty : F.filter (fun e => l e=u ∧ q e=v) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro e he
          obtain ⟨hf,hq⟩ := mem_filter.mp he
          obtain ⟨he,hn⟩ := mem_filter.mp hf
          exact hn ((lratio e he).symm.trans ((congrArg s hq.1).trans h))
        simp [empty]
      · refine (card_le_card ?_).trans (joint u hu v hv h)
        intro e he
        exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp he).1).1,(mem_filter.mp he).2⟩
    have peakF (k : ℝ) :
        (F.filter fun e => s (l e)=k).card ≤ R.card*P := by
      refine (card_le_card ?_).trans (fixed_ratio_pairs R E r sub nonzero peakSlope k)
      intro e he
      obtain ⟨hf,hk⟩ := mem_filter.mp he
      have hm := (mem_filter.mp hf).1
      exact mem_filter.mpr ⟨hm,(lratio e hm).symm.trans hk⟩
    have total := quotient_mass F U V l q s t
      (fun e he => left e (mem_filter.mp he).1) (fun e he => right e (mem_filter.mp he).1)
      (fun e he => (lratio e (mem_filter.mp he).1).trans (rratio e (mem_filter.mp he).1).symm)
      jointF peakF
    have cap : (F.card:ℝ)^2 ≤ 16*((R.card:ℝ)*P)*U.card*V.card := by exact_mod_cast total
    have upper : (F.card:ℝ)^2 ≤ 16*n*P*(C*n)*(C*n) := by
      calc
        _ ≤ 16*((R.card:ℝ)*P)*U.card*V.card := cap
        _ ≤ 16*((n:ℝ)*P)*(C*n)*(C*n) := by gcongr
        _ = _ := by ring
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) nr.le).trans
      (linear_from_square hδ hC nr positive upper)

end PencilElekesCount

/- Dense partial homotheties on a finite set have many parallel rows when
no five rows map a common input to a common output. -/

namespace PencilHomothety
open Finset EuclideanGeometry
open scoped Classical

abbrev HPoint := ℝ × ℝ²
abbrev RichBound := ∀ β : ℝ, 0<β → ∃ K : ℝ, 0<K ∧ ∃ N : ℕ,
  ∀ n : ℕ, N≤n → ∀ X : Finset HPoint, X.card≤n → ∀ G : Finset (ℝ × HPoint),
  (∀ g ∈ G, β*(n:ℝ)≤(X.filter (fun u => g.1 • u+g.2 ∈ X)).card) →
  (G.card:ℝ)≤K*n

abbrev ParallelRows := ∀ θ : ℝ, 0<θ → ∃ c : ℝ, 0<c ∧ ∃ N : ℕ,
  ∀ n : ℕ, N≤n → ∀ (T : Finset ℝ²) (X Z : Finset HPoint) (r : ℝ²→ℝ) (Y : ℝ²→HPoint),
    T.card≤n → X.card≤n → Z.card≤n → θ*(n:ℝ)≤T.card →
    (∀ i∈T, r i≠0) →
    (∀ U V : HPoint,(T.filter fun i => Y i=V-r i • U).card≤4) →
    (∀ i∈T, θ*(n:ℝ)≤(X.filter (fun x => Y i+r i • x∈Z)).card) →
    ∃ s : ℝ, c*(n:ℝ)≤(T.filter fun i=>r i=s).card

theorem quotient_rich {ι : Type*} (T : Finset ι) (X Z : Finset HPoint)
    (r : ι→ℝ) (Y : ι→HPoint) (τ : ℝ) (nz : ∀ i∈T,r i≠0) :
    let f (i : ι) (u : HPoint) := Y i+r i • u
    let I (i : ι) := X.filter (fun u => f i u ∈ Z)
    let O (i : ι) := (I i).image (f i)
    let G := (T ×ˢ T).filter (fun ij => τ≤((I ij.1∩I ij.2).card:ℝ) ∧ τ≤((O ij.1∩O ij.2).card:ℝ))
    let l (ij : ι × ι) := (r ij.1/r ij.2, (r ij.2)⁻¹ • (Y ij.1-Y ij.2))
    let v (ij : ι × ι) := (r ij.1/r ij.2, Y ij.1-(r ij.1/r ij.2) • Y ij.2)
    (∀ a ∈ G.image l, τ ≤ (X.filter (fun u => a.1 • u+a.2 ∈ X)).card) ∧
    (∀ a ∈ G.image v, τ ≤ (Z.filter (fun u => a.1 • u+a.2 ∈ Z)).card) := by
  classical
  intro f I O G l v
  have inj (i : ι) (hi : i∈T) : Function.Injective (f i) := by
    intro u v h
    apply (smul_right_injective _ (nz i hi))
    exact add_left_cancel h
  constructor
  · intro a ha
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp ha
    obtain ⟨ht,_,large⟩ := mem_filter.mp hij
    obtain ⟨hi,hj⟩ := mem_product.mp ht
    apply large.trans
    exact_mod_cast (show (O i ∩ O j).card ≤ (X.filter (fun u => (l (i,j)).1 • u+(l (i,j)).2 ∈ X)).card from by
      let pick (w : HPoint) := (r i)⁻¹ • (w-Y i)
      apply card_le_card_of_injOn pick
      · intro w hw
        obtain ⟨hwi,hwj⟩ := mem_inter.mp hw
        obtain ⟨u,hu,hu'⟩ := mem_image.mp hwi
        obtain ⟨v,hv,hv'⟩ := mem_image.mp hwj
        have hp : pick w=u := by
          rw [← hu']
          dsimp [pick,f]
          rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ (nz i hi),one_smul]
        rw [hp]
        apply mem_filter.mpr
        refine ⟨(mem_filter.mp hu).1,?_⟩
        have he := PencilVector.common_output (nz j hj) (hu'.trans hv'.symm : Y i+r i • u=Y j+r j • v)
        change (r i/r j) • u+(r j)⁻¹ • (Y i-Y j) ∈ X
        rw [←he]
        exact (mem_filter.mp hv).1
      · intro a _ b _ h
        have hab : a-Y i=b-Y i := (smul_right_injective _ (inv_ne_zero (nz i hi))) h
        exact sub_left_inj.mp hab)
  · intro a ha
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp ha
    obtain ⟨ht,large,_⟩ := mem_filter.mp hij
    obtain ⟨hi,hj⟩ := mem_product.mp ht
    apply large.trans
    exact_mod_cast (show (I i ∩ I j).card ≤ (Z.filter (fun u => (v (i,j)).1 • u+(v (i,j)).2 ∈ Z)).card from by
      apply card_le_card_of_injOn (f j)
      · intro u hu
        obtain ⟨hui,huj⟩ := mem_inter.mp hu
        refine mem_filter.mpr ⟨(mem_filter.mp huj).2,?_⟩
        change (r i/r j) • (Y j+r j • u)+(Y i-(r i/r j) • Y j) ∈ Z
        rw [←PencilVector.common_input (nz j hj)]
        exact (mem_filter.mp hui).2
      · exact (inj j hj).injOn)

end PencilHomothety

/- Parallel classes among finite families of rich partial homotheties. -/

namespace PencilHomothety
open Finset EuclideanGeometry
open scoped Classical

/-- Uniform bounds for rich individual homotheties force many partial rows
to have the same slope when at most four rows join any two given points. -/
theorem parallel_of_rich (st : RichBound) : ParallelRows := by
  classical
  intro θ ht
  let β := θ^4/2
  let δ := β*θ^2
  have hb : 0 < β := by dsimp [β]; positivity
  have hd : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨K,hK,N,bound⟩ := st β hb
  refine ⟨min (δ/2) (δ^2/(64*K^2)), lt_min (by positivity) (by positivity), max N 1, ?_⟩
  intro n hn T X Z r Y ts xs zs tr nz cap rows
  have n0 : 0 < n := by omega
  have nN : N ≤ n := (le_max_left N 1).trans hn
  let f (i : ℝ²) (u : HPoint) := Y i+r i • u
  let I (i : ℝ²) := X.filter (fun u => f i u ∈ Z)
  let O (i : ℝ²) := (I i).image (f i)
  let G := (T ×ˢ T).filter (fun ij =>
    β*(n:ℝ) ≤ ((I ij.1 ∩ I ij.2).card:ℝ) ∧ β*(n:ℝ) ≤ ((O ij.1 ∩ O ij.2).card:ℝ))
  let l (ij : ℝ² × ℝ²) := (r ij.1/r ij.2, (r ij.2)⁻¹ • (Y ij.1-Y ij.2))
  let v (ij : ℝ² × ℝ²) := (r ij.1/r ij.2, Y ij.1-(r ij.1/r ij.2) • Y ij.2)
  have inj (i : ℝ²) (hi : i ∈ T) : Function.Injective (f i) := by
    intro u w h
    exact (smul_right_injective _ (nz i hi)) (add_left_cancel h)
  have supp : ∀ i ∈ T, I i ⊆ X ∧ O i ⊆ Z := by
    intro i _
    refine ⟨filter_subset _ _, ?_⟩
    intro w hw
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
    exact (mem_filter.mp hu).2
  have both : ∀ i ∈ T, θ*(n:ℝ) ≤ (I i).card ∧ θ*(n:ℝ) ≤ (O i).card := by
    intro i hi
    refine ⟨rows i hi, ?_⟩
    have hcard : (O i).card = (I i).card := card_image_of_injective _ (inj i hi)
    rw [hcard]
    exact rows i hi
  have pairs : β*(T.card:ℝ)^2 ≤ (G.card:ℝ) :=
    PencilElekesPairs.good_pairs T X Z I O n0 ht xs zs supp both
  have dense : δ*(n:ℝ)^2 ≤ (G.card:ℝ) := calc
    _ = β*(θ*(n:ℝ))^2 := by dsimp only [δ]; ring
    _ ≤ β*(T.card:ℝ)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) tr 2) hb.le
    _ ≤ _ := pairs
  have sub : G ⊆ T ×ˢ T := filter_subset _ _
  have qr : (∀ a ∈ G.image l, β*(n:ℝ) ≤ (X.filter (fun u => a.1 • u+a.2 ∈ X)).card) ∧
      (∀ a ∈ G.image v, β*(n:ℝ) ≤ (Z.filter (fun u => a.1 • u+a.2 ∈ Z)).card) :=
    quotient_rich T X Z r Y (β*(n:ℝ)) nz
  have ub := bound n nN X xs (G.image l) qr.1
  have vb := bound n nN Z zs (G.image v) qr.2
  have joint : ∀ a ∈ G.image l, ∀ b ∈ G.image v, a.1 ≠ 1 →
      (G.filter fun ij => l ij=a ∧ v ij=b).card ≤ 16 := by
    intro a _ b _ hm
    refine (card_le_card ?_).trans
      (PencilVector.joint_fiber_cap T G sub r Y nz (fun U V =>
        (card_le_card (fun i hi => by simpa only [mem_filter] using hi)).trans
          (cap U V)) a.1 a.2 b.2 hm)
    intro p hp
    simp only [mem_filter] at hp ⊢
    obtain ⟨pg,hl,hv⟩ := hp
    have rr : r p.1/r p.2=a.1 := congrArg Prod.fst hl
    have bl : (r p.2)⁻¹ • (Y p.1-Y p.2)=a.2 := congrArg Prod.snd hl
    have bv : Y p.1-(r p.1/r p.2) • Y p.2=b.2 := congrArg Prod.snd hv
    exact ⟨pg,rr,bl,rr ▸ bv⟩
  obtain ⟨i,_,hi⟩ := PencilElekesCount.concentrated_slope T G (G.image l) (G.image v) r l v
    Prod.fst Prod.fst sub nz (fun e he => mem_image_of_mem _ he) (fun e he => mem_image_of_mem _ he)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun u hu w hw hm => (card_le_card (fun i hi => by simpa only [mem_filter] using hi)).trans
      (joint u hu w hw hm))
    n0 hd hK ts dense ub vb
  exact ⟨r i,hi⟩

end PencilHomothety

/- Generic linear projections of lifted points and a bound for homotheties with a common image. -/

namespace PencilProject

open EuclideanGeometry Finset
open scoped Classical

/-- All nonzero vectors in a finite family survive a single explicit quadratic-curve projection. -/
theorem avoiding (V : Finset (ℝ × ℝ²)) : ∃ t : ℝ, ∀ v ∈ V, v ≠ 0 →
    v.1 + t*(v.2 0) + t^2*(v.2 1) ≠ 0 := by
  classical
  let f (v : ℝ × ℝ²) : Polynomial ℝ := Polynomial.C v.1 +
    Polynomial.C (v.2 0) * Polynomial.X + Polynomial.C (v.2 1) * Polynomial.X^2
  let R := V.biUnion (fun v => (f v).roots.toFinset)
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset R
  refine ⟨t, ?_⟩
  intro v hv hn h
  have nz : f v ≠ 0 := by
    intro hf
    have h0 := congrArg (fun p : Polynomial ℝ => p.coeff 0) hf
    have h1 := congrArg (fun p : Polynomial ℝ => p.coeff 1) hf
    have h2 := congrArg (fun p : Polynomial ℝ => p.coeff 2) hf
    norm_num [f,Polynomial.coeff_C_mul,Polynomial.coeff_X,Polynomial.coeff_X_pow,Polynomial.coeff_C]
      at h0 h1 h2
    apply hn
    apply Prod.ext h0
    ext i
    fin_cases i <;> assumption
  apply ht
  apply Finset.mem_biUnion.mpr
  refine ⟨v,hv,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nz).mpr ?_)⟩
  change Polynomial.eval t (f v) = 0
  simp only [f, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow]
  linear_combination h

/-- A single real linear functional is injective on any given finite set of lifts. -/
theorem separate (S : Finset (ℝ × ℝ²)) :
    ∃ φ : (ℝ × ℝ²) →ₗ[ℝ] ℝ, Set.InjOn φ (S : Set _) := by
  classical
  let differences := (S ×ˢ S).image (fun pair => pair.1-pair.2)
  obtain ⟨t,ht⟩ := avoiding differences
  let φ : (ℝ × ℝ²) →ₗ[ℝ] ℝ := {
    toFun := fun v => v.1 + t*(v.2 0) + t^2*(v.2 1)
    map_add' := by intro v w; change (v.1+w.1)+t*(v.2 0+w.2 0)+t^2*(v.2 1+w.2 1)=_; ring
    map_smul' := by intro m v; change m*v.1+t*(m*v.2 0)+t^2*(m*v.2 1)=m*_; ring }
  refine ⟨φ,?_⟩
  intro v hv w hw he
  by_contra hne
  have d : v-w ∈ differences := Finset.mem_image.mpr ⟨(v,w),Finset.mem_product.mpr ⟨hv,hw⟩,rfl⟩
  apply ht _ d (sub_ne_zero.mpr hne)
  change φ (v-w)=0
  rw [map_sub,he,sub_self]

end PencilProject

/- Real homotheties rich on a finite set of lifts, via the planar rich-line estimate. -/

namespace PencilProjectRich

open EuclideanGeometry Finset
open scoped Classical


private theorem graph_point {m b u v : ℝ} : (WithLp.toLp 2 ![(u : ℝ), (v : ℝ)] : ℝ²) ∈ line[ℝ,(WithLp.toLp 2 ![(0 : ℝ), (b : ℝ)] : ℝ²),(WithLp.toLp 2 ![(1 : ℝ), ((b)+(m) : ℝ)] : ℝ²)] ↔ v=m*u+b := by
  have param (t : ℝ) : AffineMap.lineMap (WithLp.toLp 2 ![(0 : ℝ), (b : ℝ)] : ℝ²) (WithLp.toLp 2 ![(1 : ℝ), (b+m : ℝ)] : ℝ²) t = (WithLp.toLp 2 ![(t : ℝ), (m*t+b : ℝ)] : ℝ²) := by
    rw [AffineMap.lineMap_apply_module]
    ext i
    fin_cases i
    · change (1-t)*0+t*1=t
      ring
    · change (1-t)*b+t*(b+m)=m*t+b
      ring
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t,h⟩
    rw [param] at h
    have hu : t=u := congrArg (fun X : ℝ² => X 0) h
    exact hu ▸ (congrArg (fun X : ℝ² => X 1) h).symm
  · rintro rfl
    exact ⟨u,param u⟩

private theorem genuine (m b : ℝ) : IsLine line[ℝ,(WithLp.toLp 2 ![(0 : ℝ), (b : ℝ)] : ℝ²),(WithLp.toLp 2 ![(1 : ℝ), ((b)+(m) : ℝ)] : ℝ²)] := by
  have h : (WithLp.toLp 2 ![(0 : ℝ), (b : ℝ)] : ℝ²) ≠ (WithLp.toLp 2 ![(1 : ℝ), (b+m : ℝ)] : ℝ²) := fun e => zero_ne_one (congrArg (fun X : ℝ² => X 0) e)
  unfold IsLine
  rw [direction_affineSpan,vectorSpan_pair]
  exact finrank_span_singleton (vsub_ne_zero.mpr h)

private theorem coefficients {m b m' b' : ℝ} (eqn : line[ℝ,(WithLp.toLp 2 ![(0 : ℝ), (b : ℝ)] : ℝ²),(WithLp.toLp 2 ![(1 : ℝ), ((b)+(m) : ℝ)] : ℝ²)]=line[ℝ,(WithLp.toLp 2 ![(0 : ℝ), (b' : ℝ)] : ℝ²),(WithLp.toLp 2 ![(1 : ℝ), ((b')+(m') : ℝ)] : ℝ²)]) : m=m' ∧ b=b' := by
  have zero : (WithLp.toLp 2 ![(0 : ℝ), (b : ℝ)] : ℝ²) ∈ line[ℝ,(WithLp.toLp 2 ![(0 : ℝ), (b' : ℝ)] : ℝ²),(WithLp.toLp 2 ![(1 : ℝ), ((b')+(m') : ℝ)] : ℝ²)] := eqn ▸ left_mem_affineSpan_pair ℝ _ _
  have one : (WithLp.toLp 2 ![(1 : ℝ), (b+m : ℝ)] : ℝ²) ∈ line[ℝ,(WithLp.toLp 2 ![(0 : ℝ), (b' : ℝ)] : ℝ²),(WithLp.toLp 2 ![(1 : ℝ), ((b')+(m') : ℝ)] : ℝ²)] := eqn ▸ right_mem_affineSpan_pair ℝ _ _
  have z := graph_point.mp zero
  have o := graph_point.mp one
  constructor <;> linarith

variable (st : ∀ (Q : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)) (k : ℕ),
  2 ≤ k → (∀ l ∈ L, IsLine l ∧ k ≤ ((Q : Set ℝ²) ∩ (l : Set ℝ²)).ncard) →
    k^3*L.card ≤ 2304*(Q.card^2+k^2*Q.card))

include st

/-- All distinct slopes and intercepts are counted, including constant maps when present. -/
theorem rich (X : Finset (ℝ × ℝ²)) (G : Finset (ℝ × (ℝ × ℝ²)))
    (k : ℕ) (hk : 2 ≤ k) (h : ∀ g ∈ G, k ≤ (X.filter (fun u => g.1 • u+g.2 ∈ X)).card) :
    k^3*G.card ≤ 2304*(X.card^4+k^2*X.card^2) := by
  classical
  obtain ⟨φ,hi⟩ := PencilProject.separate (X ∪ G.image Prod.snd)
  let embed (p : (ℝ × ℝ²) × (ℝ × ℝ²)) := (WithLp.toLp 2 ![(φ p.1 : ℝ), (φ p.2 : ℝ)] : ℝ²)
  let Q := (X ×ˢ X).image embed
  let lineOf (g : ℝ × (ℝ × ℝ²)) := line[ℝ,(WithLp.toLp 2 ![(0 : ℝ), (φ g.2 : ℝ)] : ℝ²),(WithLp.toLp 2 ![(1 : ℝ), ((φ g.2)+(g.1) : ℝ)] : ℝ²)]
  have li : Set.InjOn lineOf (G : Set _) := by
    intro f hf g hg same
    obtain ⟨he,hb⟩ := coefficients same
    exact Prod.ext he (hi (Finset.mem_union_right _ (mem_image_of_mem _ hf))
      (Finset.mem_union_right _ (mem_image_of_mem _ hg)) hb)
  have qsize : Q.card ≤ X.card^2 := by
    simpa [Q,pow_two] using (card_image_le : (Finset.image embed (X ×ˢ X)).card ≤ _)
  have lsize : (G.image lineOf).card=G.card := card_image_of_injOn li
  have bound := st Q (G.image lineOf) k hk (by
    intro l hl
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hl
    refine ⟨genuine _ _,?_⟩
    have conv : (Q.filter (fun p => p ∈ lineOf g)).card=((Q : Set ℝ²) ∩ (lineOf g : Set ℝ²)).ncard := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext p
      simp
    rw [←conv]
    apply (h g hg).trans
    apply Finset.card_le_card_of_injOn (fun u => embed (u,g.1 • u+g.2))
    · intro u hu
      obtain ⟨hu,hv⟩ := mem_filter.mp hu
      refine mem_filter.mpr ⟨mem_image.mpr ⟨_,mem_product.mpr ⟨hu,hv⟩,rfl⟩,?_⟩
      apply graph_point.mpr
      simp
    · intro u hu v hv same
      apply hi (Finset.mem_union_left _ (mem_filter.mp hu).1) (Finset.mem_union_left _ (mem_filter.mp hv).1)
      exact congrArg (fun p : ℝ² => p 0) same)
  rw [lsize] at bound
  refine bound.trans (Nat.mul_le_mul_left _ (Nat.add_le_add ?_ (Nat.mul_le_mul_left _ qsize)))
  calc Q.card^2 ≤ (X.card^2)^2 := Nat.pow_le_pow_left qsize _
       _ = X.card^4 := by ring

/-- A fixed positive density of overlaps gives only linearly many distinct homotheties. -/
theorem rich_linear (β : ℝ) (hβ : 0 < β) :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ X : Finset (ℝ × ℝ²), X.card ≤ n →
      ∀ G : Finset (ℝ × (ℝ × ℝ²)),
      (∀ g ∈ G, β*(n : ℝ) ≤ (X.filter (fun u => g.1 • u+g.2 ∈ X)).card) →
        (G.card : ℝ) ≤ K*n := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2/β)
  refine ⟨4608/β^3,by positivity,N,?_⟩
  intro n hn X hX G hd
  have nn : 2/β < (n : ℝ) := hN.trans_le (by exact_mod_cast hn)
  have hn' : 0 < (n : ℝ) := (by positivity : 0 < 2/β).trans nn
  have cut : 2 < β*(n : ℝ) := by linarith only [(div_lt_iff₀ hβ).mp nn]
  let k := ⌈β*(n : ℝ)⌉₊
  have hk : β*(n : ℝ) ≤ k := Nat.le_ceil _
  have two : 2 ≤ k := by exact_mod_cast (cut.le.trans hk)
  have each : ∀ g ∈ G, k ≤ (X.filter (fun u => g.1 • u+g.2 ∈ X)).card :=
    fun g hg => Nat.ceil_le.mpr (hd g hg)
  by_cases eg : G.Nonempty
  · obtain ⟨g,hg⟩ := eg
    have kn : k ≤ n := (each g hg).trans ((card_filter_le _ _).trans hX)
    have br := rich st X G k two each
    have intBound : k^3*G.card ≤ 4608*n^4 := calc
      _ ≤ 2304*(X.card^4+k^2*X.card^2) := br
      _ ≤ 2304*(n^4+n^2*n^2) := by gcongr
      _ = _ := by ring
    have realBound : (k:ℝ)^3*(G.card:ℝ) ≤ 4608*(n:ℝ)^4 := by exact_mod_cast intBound
    have low : (β*(n:ℝ))^3*(G.card:ℝ) ≤ (k:ℝ)^3*(G.card:ℝ) := by gcongr
    apply (le_of_mul_le_mul_left (a := (β*(n:ℝ))^3) _ (by positivity))
    calc (β*(n:ℝ))^3*(G.card:ℝ) ≤ 4608*(n:ℝ)^4 := low.trans realBound
         _ = (β*(n:ℝ))^3*((4608/β^3)*n) := by field_simp
  · rw [Finset.not_nonempty_iff_eq_empty.mp eg]
    simp only [Finset.card_empty,Nat.cast_zero]
    positivity

end PencilProjectRich

/- Nonconcurrent lifted rows and their contribution to the energy on the original lines. -/

namespace PencilProjectiveRows
open EuclideanGeometry Finset
open scoped Classical

theorem homogeneous_cap (T S : Finset ℝ²) (sub : T ⊆ S) (no5 : NonCollinearFor 5 (S : Set ℝ²))
    (P r : ℝ² → ℝ) (nz : ∀ y ∈ T, P y ≠ 0) (U V : ℝ × ℝ²) :
    (T.filter (fun y => (P y,P y • y) = V-r y • U)).card ≤ 4 := by
  classical
  by_contra! many
  obtain ⟨F,hF,card⟩ := Finset.exists_subset_card_eq (by exact many)
  apply no5 (F : Set ℝ²) (fun p h => sub (Finset.mem_filter.mp (hF h)).1) F.finite_toSet (by simpa using card)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  have data (p) (hp : p ∈ F) : P p ≠ 0 ∧ P p = V.1-r p*U.1 ∧
      ∀ j : Fin 2, P p*p j = V.2 j-r p*U.2 j := by
    obtain ⟨pm,e⟩ := Finset.mem_filter.mp (hF hp)
    exact ⟨nz p pm, congrArg Prod.fst e, fun j => congrArg (fun z : ℝ × ℝ² => z.2 j) e⟩
  by_cases hu : U.1 = 0
  · refine ⟨V.1⁻¹ • V.2, U.2, ?_⟩
    intro p hp
    obtain ⟨pn,sc,coord⟩ := data p hp
    rw [hu,mul_zero,sub_zero] at sc
    have vn : V.1 ≠ 0 := sc ▸ pn
    refine ⟨-r p / V.1, ?_⟩
    ext j
    change p j = (-r p / V.1) * U.2 j + V.1⁻¹ * V.2 j
    have e := coord j
    rw [sc] at e
    field_simp [vn]
    linarith
  · refine ⟨U.1⁻¹ • U.2, V.2-V.1 • (U.1⁻¹ • U.2), ?_⟩
    intro p hp
    obtain ⟨pn,sc,coord⟩ := data p hp
    refine ⟨(P p)⁻¹, ?_⟩
    ext j
    change p j = (P p)⁻¹ * (V.2 j - V.1 * (U.1⁻¹ * U.2 j)) + U.1⁻¹ * U.2 j
    field_simp [pn,hu]
    linear_combination U.1 * coord j - U.2 j * sc

private theorem common_row_energy {ι α β δ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq δ]
    (A B : Finset ι) (T : Finset α) (S : Finset β) (y : ι → α) (x : ι → β)
    (label : ι → δ) (value : β → δ) (sub : B ⊆ A) (inside : ∀i∈B,x i∈S)
    {c θ : ℝ} (hc : 0 < c) (ht : 0 < θ) (hn : 0 < S.card)
    (hT : c*(S.card:ℝ) ≤ T.card)
    (deg : ∀ u ∈ T, θ*(S.card:ℝ) ≤ ((B.filter (fun i => y i = u)).card:ℝ))
    (same : ∀i∈B,y i ∈ T → label i = value (x i)) :
    (c*θ)^2*(S.card:ℝ)^3 ≤ ((∑ i ∈ A,(A.filter (fun j => label j = label i)).card : ℕ):ℝ) := by
  classical
  let C := B.filter (fun i => y i ∈ T)
  have mapC : Set.MapsTo y (C : Set ι) (T : Set α) := fun _ h => (Finset.mem_filter.mp h).2
  have fibers (u) (hu : u ∈ T) : C.filter (fun i => y i = u) = B.filter (fun i => y i = u) := by
    ext i
    constructor
    · intro e
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp e).1).1,(Finset.mem_filter.mp e).2⟩
    · intro e
      obtain ⟨hi,hp⟩ := Finset.mem_filter.mp e
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hi,hp ▸ hu⟩,hp⟩
  have low : c*θ*(S.card:ℝ)^2 ≤ C.card := by
    calc _ = (c*(S.card:ℝ))*(θ*S.card) := by ring
         _ ≤ (T.card:ℝ)*(θ*S.card) := mul_le_mul_of_nonneg_right hT (by positivity)
         _ = ∑ _u ∈ T, θ*(S.card:ℝ) := by simp
         _ ≤ ∑ u ∈ T, ((C.filter (fun i => y i=u)).card : ℝ) := Finset.sum_le_sum fun u hu => by rw [fibers u hu]; exact deg u hu
         _ = (C.card:ℝ) := by exact_mod_cast (Finset.card_eq_sum_card_fiberwise mapC).symm
  have mapX : Set.MapsTo x (C : Set ι) (S : Set β) := fun _ h => inside _ (Finset.mem_filter.mp h).1
  let f (p : β) := (C.filter (fun i => x i = p)).card
  have csum : C.card = ∑ u ∈ S, f u := Finset.card_eq_sum_card_fiberwise mapX
  have pairs : (∑ u ∈ S, (f u)^2) = ∑ i ∈ C, f (x i) := by
    rw [← Finset.sum_fiberwise_of_maps_to mapX]
    refine Finset.sum_congr rfl fun u _ => ?_
    calc _ = ∑ _i ∈ C.filter (fun i => x i = u), f u := by simp [f,sq]
         _ = _ := Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
  have csa : C.card^2 ≤ S.card * ∑ i ∈ C, f (x i) := by
    have q := sq_sum_le_card_mul_sum_sq (s := S) (f := f)
    rw [←csum,pairs] at q
    exact_mod_cast q
  have dom : ∑ i ∈ C, f (x i) ≤ ∑ i ∈ A,(A.filter (fun j => label j = label i)).card := by
    apply (Finset.sum_le_sum ?_).trans (Finset.sum_le_sum_of_subset (show C ⊆ A from (Finset.filter_subset _ _).trans sub))
    intro i hi
    apply Finset.card_le_card
    intro j hj
    obtain ⟨jc,eq⟩ := Finset.mem_filter.mp hj
    obtain ⟨jb,jt⟩ := Finset.mem_filter.mp jc
    obtain ⟨ib,it⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨sub jb,(same j jb jt).trans ((congrArg value eq).trans (same i ib it).symm)⟩
  have finish : (C.card:ℝ)^2 ≤ (S.card:ℝ)*((∑ i ∈ A,(A.filter (fun j => label j = label i)).card:ℕ):ℝ) := by
    exact_mod_cast csa.trans (Nat.mul_le_mul_left S.card dom)
  apply le_of_mul_le_mul_right (a := (S.card:ℝ)) _ (by exact_mod_cast hn)
  calc _ = (c*θ*(S.card:ℝ)^2)^2 := by ring
       _ ≤ (C.card:ℝ)^2 := pow_le_pow_left₀ (by positivity) low 2
       _ ≤ _ := finish
       _ = _ := mul_comm _ _

set_option maxHeartbeats 1500000 in
/-- Parallelism of many rich homotheties forces cubic energy for the given endpoint lifts. -/
theorem projective_rows {ι : Type*}
    (parallel : ∀ θ : ℝ, 0 < θ → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ (T : Finset ℝ²) (X Z : Finset (ℝ × ℝ²)) (r : ℝ² → ℝ) (Y : ℝ² → ℝ × ℝ²),
      T.card ≤ n → X.card ≤ n → Z.card ≤ n → θ*(n:ℝ) ≤ T.card →
      (∀ i ∈ T, r i ≠ 0) → (∀ U V : ℝ × ℝ², (T.filter (fun i => Y i=V-r i • U)).card ≤ 4) →
      (∀ i ∈ T, θ*(n:ℝ) ≤ (X.filter (fun u => Y i+r i • u∈Z)).card) →
      ∃ s : ℝ, c*(n:ℝ) ≤ (T.filter (fun i => r i=s)).card)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ (S : Finset ℝ²) (A B : Finset ι) (x y z : ι → ℝ²)
      (P Q h r : ℝ² → ℝ), N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) → B ⊆ A →
      ρ*(S.card:ℝ)^2 ≤ B.card → (∀ L∈B, x L∈S ∧ y L∈S ∧ z L∈S) →
      Set.InjOn (fun L => (y L,x L)) (B : Set ι) →
      (∀ L ∈ B, h (x L) ≠ 0 ∧ r (y L) ≠ 0 ∧ P (y L) ≠ 0 ∧
        Q (z L)-P (y L) = r (y L)*h (x L) ∧
        Q (z L) • z L-P (y L) • y L=(Q (z L)-P (y L)) • x L) →
      let diff := fun L => (Q (z L),Q (z L) • z L) - (P (y L),P (y L) • y L)
      c*(S.card:ℝ)^3 ≤ ((∑ L ∈ A,(A.filter (fun M => diff M=diff L)).card : ℕ):ℝ) := by
  classical
  let θ := ρ/2
  have ht : 0 < θ := by dsimp [θ]; positivity
  obtain ⟨k,hk,N,H⟩ := parallel θ ht
  refine ⟨(k*θ)^2,by positivity,max N 1,?_⟩
  intro S A B x y z P Q h r hS no5 sub dense inside iyx weights
  dsimp only
  have hn : 0 < S.card := by omega
  let F (p : ℝ²) := B.filter (fun i => y i=p)
  let T := S.filter (fun p => θ*(S.card:ℝ) ≤ ((F p).card:ℝ))
  let Xv (p : ℝ²) : ℝ × ℝ² := (h p,h p • p)
  let Yv (p : ℝ²) : ℝ × ℝ² := (P p,P p • p)
  let Zv (p : ℝ²) : ℝ × ℝ² := (Q p,Q p • p)
  let X := S.image Xv
  let Z := S.image Zv
  have fiber_inj (p : ℝ²) : Set.InjOn x ((F p) : Set ι) := by
    intro L hL M hM eq
    obtain ⟨lb,ly⟩ := Finset.mem_filter.mp hL
    obtain ⟨mb,my⟩ := Finset.mem_filter.mp hM
    exact iyx lb mb (Prod.ext (ly.trans my.symm) eq)
  have cap (p : ℝ²) (_ : p ∈ S) : (F p).card ≤ S.card :=
    Finset.card_le_card_of_injOn x (fun L hL => (inside _ (Finset.mem_filter.mp hL).1).1) (fiber_inj p)
  have high : θ*(S.card:ℝ) ≤ T.card := PencilElekesPairs.heavy_rows B S y hn ht le_rfl
    (fun L hL => (inside L hL).2.1) cap (by dsimp only [θ]; linarith only [dense])
  have exists_mem (p) (hp : p ∈ T) : ∃L∈B, y L = p := by
    have degree := (Finset.mem_filter.mp hp).2
    have non : (F p).Nonempty := by
      rw [←Finset.card_pos]
      have hr : 0 < ((F p).card:ℝ) := lt_of_lt_of_le (by positivity) degree
      exact_mod_cast hr
    obtain ⟨L,hL⟩ := non
    exact ⟨L,Finset.mem_filter.mp hL⟩
  have nzr (p) (hp : p ∈ T) : r p ≠ 0 := by
    obtain ⟨L,hL,rfl⟩ := exists_mem p hp
    exact (weights L hL).2.1
  have nzP (p) (hp : p ∈ T) : P p ≠ 0 := by
    obtain ⟨L,hL,rfl⟩ := exists_mem p hp
    exact (weights L hL).2.2.1
  have relation (L) (hl : L ∈ B) : Yv (y L)+r (y L) • Xv (x L) = Zv (z L) := by
    obtain ⟨_,_,_,scale,geom⟩ := weights L hl
    refine Prod.ext ?_ ?_
    · change P (y L)+r (y L)*h (x L)=Q (z L)
      linarith
    · change P (y L) • y L+r (y L) • (h (x L) • x L)=Q (z L) • z L
      rw [smul_smul,←scale,add_comm]
      exact (sub_eq_iff_eq_add.mp geom).symm
  have rich (p) (hp : p∈T) : θ*(S.card:ℝ) ≤ (X.filter (fun u => Yv p+r p • u∈Z)).card := by
    refine (Finset.mem_filter.mp hp).2.trans ?_
    have bound : (F p).card ≤ (X.filter (fun u => Yv p+r p • u∈Z)).card := by
      apply Finset.card_le_card_of_injOn (fun i => Xv (x i))
      · intro L hL
        obtain ⟨lb,ly⟩ := Finset.mem_filter.mp hL
        refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem Xv (inside _ lb).1,?_⟩
        rw [←ly,relation L lb]
        exact Finset.mem_image_of_mem Zv (inside L lb).2.2
      · intro L hL M hM eq
        apply fiber_inj p hL hM
        exact (OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R1_H2_R3_H3_R1.same_difference
          (weights _ (Finset.mem_filter.mp hM).1).1 eq).1
    exact_mod_cast bound
  obtain ⟨s,hs⟩ := H S.card (by omega) T X Z r Yv (Finset.card_le_card (Finset.filter_subset _ _))
    Finset.card_image_le Finset.card_image_le high nzr
    (homogeneous_cap T S (Finset.filter_subset _ _) no5 P r nzP) rich
  apply common_row_energy A B (T.filter (fun p => r p=s)) S y x
    (fun L => (Q (z L), Q (z L) • z L) - (P (y L), P (y L) • y L))
    (fun u => (s*h u,(s*h u) • u)) sub (fun _ e => (inside _ e).1) hk ht hn hs
    (fun u hu => (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2)
  intro i hi hy
  obtain ⟨_,_,_,scale,geom⟩ := weights i hi
  rw [(Finset.mem_filter.mp hy).2] at scale
  exact Prod.ext scale (geom.trans (congrArg (fun t : ℝ => t • x i) scale))

end PencilProjectiveRows

/- Place the marked lines in the bipartite endpoint table used by the projective wedge count. -/
namespace PencilRowsInput
open Finset EuclideanGeometry
open scoped Classical
abbrev Pt := ℝ²
abbrev H := ℝ × Pt
abbrev TableFactor := ∀ ρ : ℝ, 0 < ρ → ∃ η : ℝ, 0<η ∧ ∃ N : ℕ,
  ∀ S : Finset Pt, N≤S.card → NonCollinearFor 5 (S:Set Pt) →
  ∀ (E : Finset (Pt × Pt)) (x : Pt × Pt → Pt) (P Q : Pt → ℝ),
    E ⊆ S ×ˢ S → ρ*(S.card:ℝ)^2≤E.card →
    (∀ e∈E, x e∈S) →
    Set.InjOn (fun e : Pt×Pt => (e.1,x e)) (E:Set _) →
    Set.InjOn (fun e : Pt×Pt => (e.2,x e)) (E:Set _) →
    (∀ e∈E, P e.1≠0 ∧ Q e.2≠0 ∧ Q e.2-P e.1≠0 ∧
      (Q e.2,Q e.2 • e.2)-(P e.1,P e.1 • e.1)=(Q e.2-P e.1) • (1,x e)) →
    ∃ D⊆E, η*(S.card:ℝ)^2≤D.card ∧ ∃ h r:Pt→ℝ, ∀ e∈D,
      h (x e) ≠ 0 ∧ r e.1 ≠ 0 ∧ Q e.2-P e.1=r e.1*h (x e)

theorem direct (factor : TableFactor) (parallel : PencilHomothety.ParallelRows) :
    OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R1_H2_R3_H3_R1.H2 := by
  classical
  intro ρ hρ
  obtain ⟨η,hη,M,extract⟩ := factor ρ hρ
  obtain ⟨c,hc,N,energy⟩ := PencilProjectiveRows.projective_rows
    (ι := AffineSubspace ℝ ℝ²) parallel hη
  refine ⟨c,hc,max M N,?_⟩
  intro S V0 V1 V2 V3 hn no5 allS dis A x y z density marks P Q gap
  let e (L : AffineSubspace ℝ ℝ²) := (y L,z L)
  let E := A.image e
  let lineOf (v : Pt × Pt) := line[ℝ,v.1,v.2]
  let X (v : Pt × Pt) := x (lineOf v)
  have ds : Disjoint V0 V1 ∧ Disjoint V0 V2 ∧ Disjoint V0 V3 ∧
      Disjoint V1 V2 ∧ Disjoint V1 V3 ∧ Disjoint V2 V3 := by
    simpa [List.pairwise_cons,and_assoc] using dis
  have coordinates (L) (hL : L∈A) : x L∈S ∧ y L∈S ∧ z L∈S := by
    obtain ⟨_,hx,_,hy,_,hz,_,_,_⟩ := marks L hL
    exact ⟨allS (by simp [hx]),allS (by simp [hy]),allS (by simp [hz])⟩
  have recov (L) (hL : L∈A) : lineOf (e L)=L := by
    obtain ⟨good,_,_,hy,hyl,hz,hzl,_,_⟩ := marks L hL
    have different : y L ≠ z L := fun q => Finset.disjoint_left.mp ds.2.2.2.1 hy (q ▸ hz)
    exact OMA.R_Erdos101_erdos_101_R2_H1_R2.line_eq_of_mem_linesWithPointsFor good hyl hzl different
  have xx (L) (hL : L∈A) : X (e L)=x L := congrArg x (recov L hL)
  obtain ⟨injYZ,injYX,injXZ⟩ := PencilLocal.marked_injections dis marks
  have cs : E.card=A.card := card_image_of_injOn injYZ
  have contained : E⊆S ×ˢ S := by
    intro v hv
    obtain ⟨L,hl,rfl⟩ := mem_image.mp hv
    exact mem_product.mpr (coordinates L hl).2
  have mks : ∀ v∈E,X v∈S := by
    intro v hv
    obtain ⟨L,hl,rfl⟩ := mem_image.mp hv
    exact (xx L hl).symm ▸ (coordinates L hl).1
  have ixy : Set.InjOn (fun v : Pt×Pt => (v.1,X v)) (E:Set _) := by
    intro a ha b hb h
    obtain ⟨L,hl,rfl⟩ := mem_image.mp ha
    obtain ⟨M,hm,rfl⟩ := mem_image.mp hb
    apply congrArg e
    apply injYX hl hm
    change (y L,X (e L))=(y M,X (e M)) at h
    obtain ⟨ex,mx⟩ := Prod.mk.inj h
    exact Prod.ext ex ((xx L hl).symm.trans (mx.trans (xx M hm)))
  have ixz : Set.InjOn (fun v : Pt×Pt => (v.2,X v)) (E:Set _) := by
    intro a ha b hb h
    obtain ⟨L,hl,rfl⟩ := mem_image.mp ha
    obtain ⟨M,hm,rfl⟩ := mem_image.mp hb
    apply congrArg e
    apply injXZ hl hm
    exact Prod.ext ((xx L hl).symm.trans ((congrArg Prod.snd h).trans (xx M hm))) (congrArg Prod.fst h)
  have wts (v) (hv : v∈E) : P v.1≠0 ∧ Q v.2≠0 ∧ Q v.2-P v.1≠0 ∧
      (Q v.2,Q v.2 • v.2)-(P v.1,P v.1 • v.1)=(Q v.2-P v.1) • (1,X v) := by
    obtain ⟨L,hl,rfl⟩ := mem_image.mp hv
    obtain ⟨hp,hq,hd,geom⟩ := gap L hl
    refine ⟨hp,hq,hd,Prod.ext ?_ ?_⟩
    · change Q _-P _=(Q _-P _)*1
      rw [mul_one]
    · rw [xx L hl]
      exact geom
  obtain ⟨D,subD,rich,h,r,weights⟩ := extract S (by omega) no5 E X P Q contained
    (cs.symm ▸ density) mks ixy ixz wts
  let B := D.image lineOf
  have linj : Set.InjOn lineOf (E:Set _) := by
    intro a ha b hb q
    obtain ⟨L,hl,rfl⟩ := mem_image.mp ha
    obtain ⟨M,hm,rfl⟩ := mem_image.mp hb
    exact congrArg e ((recov L hl).symm.trans (q.trans (recov M hm)))
  have cardB : B.card=D.card := card_image_of_injOn (linj.mono (coe_subset.mpr subD))
  have belong (L) (hl : L∈B) : L∈A ∧ e L∈D := by
    obtain ⟨v,hv,vl⟩ := mem_image.mp hl
    obtain ⟨M,hm,em⟩ := mem_image.mp (subD hv)
    have ml : M=L := (recov M hm).symm.trans ((congrArg lineOf em).trans vl)
    rw [←ml]
    exact ⟨hm,em.symm ▸ hv⟩
  have sub : B⊆A := fun L hl => (belong L hl).1
  apply energy S A B x y z P Q h r (by omega) no5 sub (cardB ▸ rich)
    (fun L hl => coordinates L (sub hl)) (injYX.mono (coe_subset.mpr sub))
  intro L hl
  obtain ⟨la,ld⟩ := belong L hl
  obtain ⟨hnz,rnz,g⟩ := weights _ ld
  rw [xx L la] at hnz g
  exact ⟨hnz,rnz,(gap _ la).1,g,(gap _ la).2.2.2⟩
end PencilRowsInput

/- Normalized representatives for finitely many real projective points and coefficient lines. -/
namespace PencilNewRep
open Finset EuclideanGeometry
open scoped Classical
abbrev H := ℝ × ℝ²

theorem nonvanishing (W : Finset H) : ∃ φ : H →ₗ[ℝ] ℝ, ∀ w∈W,w≠0 → φ w≠0 := by
  classical
  obtain ⟨φ,inj⟩ := PencilProject.separate (insert 0 W)
  refine ⟨φ,fun w hw hn h => hn (inj (mem_insert_of_mem hw) (mem_insert_self ..) ?_)⟩
  simpa using h

noncomputable def rep (φ : H →ₗ[ℝ] ℝ) (w : H) := (φ w)⁻¹ • w

theorem level {φ : H →ₗ[ℝ] ℝ} {w : H} (h : φ w≠0) : φ (rep φ w)=1 := by
  simp [rep,h]

theorem nonzero {φ : H →ₗ[ℝ] ℝ} {w : H} (h : φ w≠0) : rep φ w≠0 := by
  intro e
  have q := level h
  rw [e,map_zero] at q
  exact zero_ne_one q

theorem recover {φ : H →ₗ[ℝ] ℝ} {w : H} (h : φ w≠0) : (φ w) • rep φ w=w := by
  simp [rep,smul_smul,h]

theorem scalar_unique (φ : H →ₗ[ℝ] ℝ) {a b : H} (ha : φ a=1) (hb : φ b=1)
    {k : ℝ} (e : a=k • b) : a=b := by
  have hk : k=1 := by
    have h := congrArg φ e
    simpa [ha,hb] using h.symm
  simpa [hk] using e

theorem spans (φ : H →ₗ[ℝ] ℝ) {a b : H} (ha : φ a≠0) (hb : φ b≠0)
    (e : rep φ a=rep φ b) : Submodule.span ℝ {a}=Submodule.span ℝ {b} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro x hx
    have z := Set.mem_singleton_iff.mp hx
    rw [z,←recover ha,e]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · apply Submodule.span_le.mpr
    intro x hx
    have z := Set.mem_singleton_iff.mp hx
    rw [z,←recover hb,←e]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

end PencilNewRep

/- Rich direction classes of the weighted common-endpoint pairs. -/
namespace PencilWantedDirections
open Finset EuclideanGeometry
open scoped Classical
abbrev Pt := ℝ²
abbrev H := ℝ × Pt
abbrev Bound := ∀ (α : ℝ), 0<α → ∃ K : ℝ, 0<K ∧ ∃ N : ℕ,
  ∀ (S : Finset Pt), N≤S.card → NonCollinearFor 5 (S:Set Pt) →
  ∀ (E : Finset (Pt×Pt)) (W : Finset (Pt×Pt×Pt)) (x : Pt×Pt→Pt) (Y Z : Pt→H)
      (gap : Pt×Pt→ℝ),
    E⊆S×ˢS → (∀e∈E,x e∈S) →
    Set.InjOn (fun e : Pt×Pt => (e.1,x e)) (E:Set _) →
    Set.InjOn (fun e : Pt×Pt => (e.2,x e)) (E:Set _) →
    (∀e∈E,gap e≠0 ∧ Z e.2-Y e.1=gap e • ((1:ℝ), x e)) →
    (∀w∈W, (w.1,w.2.1)∈E ∧ (w.1,w.2.2)∈E ∧ w.2.1≠w.2.2 ∧ Z w.2.1≠Z w.2.2 ∧
      α*(S.card:ℝ)≤((S.filter fun i => (i,w.2.1)∈E ∧ (i,w.2.2)∈E).card:ℝ)) →
    ((W.image fun w => Submodule.span ℝ ({Z w.2.1-Z w.2.2}:Set H)).card:ℝ)≤K*S.card
end PencilWantedDirections

/- Simultaneous primal and dual affine charts for incidences of projective directions and secants. -/

namespace PencilNewDirection

noncomputable section

open EuclideanGeometry Finset
open scoped Classical

abbrev V := ℝ × ℝ²

def dot (u v : V) : ℝ := u.1*v.1+u.2 0*v.2 0+u.2 1*v.2 1

/-- A finite choice of projective representatives. -/
def representatives (T : Finset V) : Prop :=
  (∀ u ∈ T, u ≠ 0) ∧ ∀ u ∈ T, ∀ v ∈ T, ∀ c : ℝ, c ≠ 0 → u=c • v → u=v

private def dual (t s : ℝ) (v : V) : V :=
  (v.1+t*v.2 0+t^2*v.2 1,(WithLp.toLp 2 ![(v.2 1-s*v.2 0 : ℝ), (v.2 0 : ℝ)] : ℝ²))

private def primal (t s : ℝ) (v : V) : V :=
  (v.2 0-t*v.1+s*(v.2 1-t^2*v.1),(WithLp.toLp 2 ![(-(v.2 1-t^2*v.1) : ℝ), (-v.1 : ℝ)] : ℝ²))

private def coords (v : V) : ℝ × ℝ := (v.2 0/v.1,v.2 1/v.1)

private theorem dual_scale (t s c : ℝ) (u v : V) (h : dual t s u=c • dual t s v) : u=c • v := by
  have a : u.1+t*u.2 0+t^2*u.2 1=c*(v.1+t*v.2 0+t^2*v.2 1) := congrArg Prod.fst h
  have b : u.2 1-s*u.2 0=c*(v.2 1-s*v.2 0) := congrArg (fun p : V => p.2 0) h
  have k : u.2 0=c*v.2 0 := congrArg (fun p : V => p.2 1) h
  apply Prod.ext
  · change u.1=c*v.1
    linear_combination a-t*k-t^2*b-t^2*s*k
  · ext i; fin_cases i
    · exact k
    · change u.2 1=c*v.2 1
      linear_combination b+s*k

private theorem primal_scale (t s c : ℝ) (u v : V) (h : primal t s u=c • primal t s v) : u=c • v := by
  have a : u.2 0-t*u.1+s*(u.2 1-t^2*u.1)=c*(v.2 0-t*v.1+s*(v.2 1-t^2*v.1)) := congrArg Prod.fst h
  have b : -(u.2 1-t^2*u.1)=c*(-(v.2 1-t^2*v.1)) := congrArg (fun p : V => p.2 0) h
  have k : -u.1=c*(-v.1) := congrArg (fun p : V => p.2 1) h
  apply Prod.ext
  · change u.1=c*v.1
    linear_combination -k
  · ext i; fin_cases i
    · change u.2 0=c*v.2 0
      linear_combination a+s*b-t*k
    · change u.2 1=c*v.2 1
      linear_combination -b-t^2*k

private theorem normalized_inj (T : Finset V) (hT : representatives T) (f : V → V)
    (hn : ∀ v ∈ T, (f v).1 ≠ 0) (reflect : ∀ (c : ℝ) (v w : V), f v=c • f w → v=c • w) :
    Set.InjOn (fun v => coords (f v)) (T : Set V) := by
  intro v hv w hw eqn
  let c := (f v).1/(f w).1
  have hv' := hn v hv
  have hw' := hn w hw
  refine hT.2 v hv w hw c (div_ne_zero hv' hw') (reflect c v w ?_)
  apply Prod.ext
  · exact (div_mul_cancel₀ _ hw').symm
  · ext i
    have one (i : Fin 2) (e : (f v).2 i/(f v).1=(f w).2 i/(f w).1) : (f v).2 i=c*(f w).2 i := by
      dsimp [c]; field_simp [hw']; linear_combination (div_eq_div_iff hv' hw').mp e
    fin_cases i
    · exact one 0 (congrArg Prod.fst eqn)
    · exact one 1 (congrArg Prod.snd eqn)

private theorem graph_point {m b u v : ℝ} : (WithLp.toLp 2 ![(u : ℝ), (v : ℝ)] : ℝ²) ∈ line[ℝ,(WithLp.toLp 2 ![(0 : ℝ), (b : ℝ)] : ℝ²),(WithLp.toLp 2 ![(1 : ℝ), ((b)+(m) : ℝ)] : ℝ²)] ↔ v=m*u+b := by
  have param (t : ℝ) : AffineMap.lineMap (WithLp.toLp 2 ![(0 : ℝ), (b : ℝ)] : ℝ²) (WithLp.toLp 2 ![(1 : ℝ), (b+m : ℝ)] : ℝ²) t = (WithLp.toLp 2 ![(t : ℝ), (m*t+b : ℝ)] : ℝ²) := by
    rw [AffineMap.lineMap_apply_module]
    ext i; fin_cases i
    · change (1-t)*0+t*1=t; ring
    · change (1-t)*b+t*(b+m)=m*t+b; ring
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t,h⟩
    rw [param] at h
    have hu : t=u := congrArg (fun X : ℝ² => X 0) h
    exact hu ▸ (congrArg (fun X : ℝ² => X 1) h).symm
  · rintro rfl; exact ⟨u,param u⟩

private theorem counts (m b : ℝ) : IsLine line[ℝ,(WithLp.toLp 2 ![(0 : ℝ), (b : ℝ)] : ℝ²),(WithLp.toLp 2 ![(1 : ℝ), ((b)+(m) : ℝ)] : ℝ²)] := by
  have h : (WithLp.toLp 2 ![(0 : ℝ), (b : ℝ)] : ℝ²) ≠ (WithLp.toLp 2 ![(1 : ℝ), (b+m : ℝ)] : ℝ²) := fun e => zero_ne_one (congrArg (fun X : ℝ² => X 0) e)
  unfold IsLine
  rw [direction_affineSpan,vectorSpan_pair]
  exact finrank_span_singleton (vsub_ne_zero.mpr h)

private theorem coefficients {m b m' b' : ℝ} (eqn : line[ℝ,(WithLp.toLp 2 ![(0 : ℝ), (b : ℝ)] : ℝ²),(WithLp.toLp 2 ![(1 : ℝ), ((b)+(m) : ℝ)] : ℝ²)]=line[ℝ,(WithLp.toLp 2 ![(0 : ℝ), (b' : ℝ)] : ℝ²),(WithLp.toLp 2 ![(1 : ℝ), ((b')+(m') : ℝ)] : ℝ²)]) : m=m' ∧ b=b' := by
  have zero : (WithLp.toLp 2 ![(0 : ℝ), (b : ℝ)] : ℝ²) ∈ line[ℝ,(WithLp.toLp 2 ![(0 : ℝ), (b' : ℝ)] : ℝ²),(WithLp.toLp 2 ![(1 : ℝ), ((b')+(m') : ℝ)] : ℝ²)] := eqn ▸ left_mem_affineSpan_pair ℝ _ _
  have one : (WithLp.toLp 2 ![(1 : ℝ), (b+m : ℝ)] : ℝ²) ∈ line[ℝ,(WithLp.toLp 2 ![(0 : ℝ), (b' : ℝ)] : ℝ²),(WithLp.toLp 2 ![(1 : ℝ), ((b')+(m') : ℝ)] : ℝ²)] := eqn ▸ right_mem_affineSpan_pair ℝ _ _
  have z := graph_point.mp zero
  have o := graph_point.mp one
  constructor <;> linarith

private theorem affine_incidence {q l : V} {t s : ℝ} (hq : (primal t s q).1≠0)
    (hl : (dual t s l).1≠0) (ann : dot q l=0) :
    (coords (dual t s l)).2=(coords (primal t s q)).1*(coords (dual t s l)).1+(coords (primal t s q)).2 := by
  have convert {d B H ξ η F : ℝ} (u : F≠0) (v : H≠0)
      (h : d*H+B*ξ+F*η=0) : η/H=(-B/F)*(ξ/H)+(-d/F) := by
    field_simp [u,v]
    linear_combination h
  apply convert hq hl
  dsimp [dot] at ann
  change q.1*(l.1+t*l.2 0+t^2*l.2 1)+(q.2 1-t^2*q.1)*(l.2 1-s*l.2 0)+
    (q.2 0-t*q.1+s*(q.2 1-t^2*q.1))*l.2 0=0
  linear_combination ann

variable (st : ∀ (Q : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)) (k : ℕ),
  2 ≤ k → (∀ l ∈ L, IsLine l ∧ k ≤ ((Q : Set ℝ²) ∩ (l : Set ℝ²)).ncard) →
    k^3*L.card ≤ 2304*(Q.card^2+k^2*Q.card))

include st

/-- The same rich-line bound holds in the real projective plane by choosing two compatible affine charts. -/
theorem rich (D L : Finset V) (hd : representatives D) (hl : representatives L) (k : ℕ) (hk : 2≤k)
    (hr : ∀ q∈D, k ≤ (L.filter (fun l => dot q l=0)).card) :
    k^3*D.card ≤ 2304*(L.card^2+k^2*L.card) := by
  classical
  obtain ⟨t,ht⟩ := PencilProject.avoiding L
  let A (q : V) := q.2 0-t*q.1
  let B (q : V) := q.2 1-t^2*q.1
  let pair (q : V) : V := (A q,(WithLp.toLp 2 ![(B q : ℝ), (0 : ℝ)] : ℝ²))
  have alive (q : V) (hq : q∈D) : pair q≠0 := by
    intro zero
    have a : A q=0 := congrArg Prod.fst zero
    have b : B q=0 := congrArg (fun v : V => v.2 0) zero
    have some : (L.filter (fun l => dot q l=0)).Nonempty := Finset.card_pos.mp (by have := hr q hq; omega)
    obtain ⟨l,hh⟩ := some
    obtain ⟨hL,eqn⟩ := mem_filter.mp hh
    have nz := ht l hL (hl.1 _ hL)
    have eq : q.1*(l.1+t*l.2 0+t^2*l.2 1)=0 := by
      dsimp [A] at a; dsimp [B] at b; dsimp [dot] at eqn
      linear_combination eqn-l.2 0*a-l.2 1*b
    have hq0 := (mul_eq_zero.mp eq).resolve_right nz
    apply hd.1 _ hq
    apply Prod.ext hq0
    ext i; fin_cases i
    · simpa [A,hq0] using a
    · simpa [B,hq0] using b
  obtain ⟨s,hs⟩ := PencilProject.avoiding (D.image pair)
  have dn (q : V) (hq : q∈D) : (primal t s q).1 ≠ 0 := by
    have h := hs _ (mem_image_of_mem pair hq) (alive q hq)
    change A q+s*B q+s^2*0 ≠ 0 at h
    change A q+s*B q ≠ 0
    simpa only [mul_zero,add_zero] using h
  have ln (l : V) (hL : l∈L) : (dual t s l).1 ≠ 0 := ht l hL (hl.1 _ hL)
  let U (l : V) := coords (dual t s l)
  let C (q : V) := coords (primal t s q)
  have injU := normalized_inj L hl (dual t s) ln (dual_scale t s)
  have injC := normalized_inj D hd (primal t s) dn (primal_scale t s)
  let point (l : V) := (WithLp.toLp 2 ![((U l).1 : ℝ), ((U l).2 : ℝ)] : ℝ²)
  let lineOf (q : V) := line[ℝ,(WithLp.toLp 2 ![(0 : ℝ), ((C q).2 : ℝ)] : ℝ²),(WithLp.toLp 2 ![(1 : ℝ), (((C q).2)+((C q).1) : ℝ)] : ℝ²)]
  have pin : Set.InjOn point (L : Set _) := by
    intro l hL l' hL' e
    exact injU hL hL' (Prod.ext (congrArg (fun p : ℝ² => p 0) e) (congrArg (fun p : ℝ² => p 1) e))
  have lin : Set.InjOn lineOf (D : Set _) := by
    intro q hq z hz eqn
    have ce := coefficients eqn
    exact injC hq hz (Prod.ext ce.1 ce.2)
  have bound := st (L.image point) (D.image lineOf) k hk (by
    rintro l hline
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hline
    refine ⟨counts _ _,?_⟩
    have conv : ((L.image point).filter (fun p => p ∈ lineOf q)).card=
        (((L.image point : Finset ℝ²) : Set ℝ²) ∩ (lineOf q : Set ℝ²)).ncard := by
      rw [←Set.ncard_coe_finset]; congr 1; ext p; simp
    rw [←conv]
    apply (hr q hq).trans
    apply card_le_card_of_injOn point
    · intro v hv
      obtain ⟨hv,eqn⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨mem_image_of_mem _ hv,graph_point.mpr (affine_incidence (dn q hq) (ln v hv) eqn)⟩
    · exact pin.mono (coe_subset.mpr (filter_subset _ _)))
  simpa only [card_image_of_injOn pin, card_image_of_injOn lin] using bound

/-- A quadratically sized family of secants supports only linearly many rich directions. -/
theorem rich_linear (α : ℝ) (hα : 0 < α) :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ D L : Finset V,
      representatives D → representatives L → L.card ≤ n^2 →
      (∀ q ∈ D, α*(n : ℝ) ≤ (L.filter (fun l => dot q l=0)).card) →
      (D.card : ℝ) ≤ K*n := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2/α)
  refine ⟨2304*(1+(α+1)^2)/α^3,by positivity,N,?_⟩
  intro n hn D L hd hl ls hr
  have nn : 2/α < (n : ℝ) := hN.trans_le (by exact_mod_cast hn)
  have hn' : 0 < (n : ℝ) := (by positivity : 0 < 2/α).trans nn
  have npos : 0 < n := by exact_mod_cast hn'
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have cut : 2 < α*(n : ℝ) := by linarith only [(div_lt_iff₀ hα).mp nn]
  let k := ⌈α*(n : ℝ)⌉₊
  have hk : α*(n : ℝ) ≤ k := Nat.le_ceil _
  have two : 2 ≤ k := by exact_mod_cast (cut.le.trans hk)
  have each : ∀ q ∈ D, k ≤ (L.filter (fun l => dot q l=0)).card :=
    fun q hq => Nat.ceil_le.mpr (hr q hq)
  have hceil : (k:ℝ) < α*(n:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
  have top : (k:ℝ) ≤ (α+1)*n := by linarith
  have ls' : (L.card : ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast ls
  have count : (k:ℝ)^3*(D.card:ℝ) ≤ 2304*((L.card:ℝ)^2+(k:ℝ)^2*(L.card:ℝ)) := by
    exact_mod_cast rich st D L hd hl k two each
  apply (le_of_mul_le_mul_left (a := (α*(n:ℝ))^3) _ (by positivity))
  calc (α*(n:ℝ))^3*(D.card:ℝ) ≤ (k:ℝ)^3*(D.card:ℝ) := by gcongr
       _ ≤ 2304*((L.card:ℝ)^2+(k:ℝ)^2*(L.card:ℝ)) := count
       _ ≤ 2304*(((n:ℝ)^2)^2+((α+1)*n)^2*(n:ℝ)^2) := by gcongr
       _ = (α*(n:ℝ))^3*((2304*(1+(α+1)^2)/α^3)*n) := by field_simp

end
end PencilNewDirection

/- Homogeneous secant directions for weighted wedges in a point set with no five collinear. -/

namespace PencilNewWedgeGeom
open EuclideanGeometry Finset
open scoped Classical

lemma same_row {Z W Y : ℝ × ℝ²} {u v : ℝ²} {a b : ℝ}
    (e : Z-Y = a • ((1:ℝ),u)) (f : W-Y = b • ((1:ℝ),v)) :
    Z-W = a • ((1:ℝ),u) - b • ((1:ℝ),v) := by
  rw [← e, ← f]
  abel

private lemma independent {u v : ℝ²} (uv : u ≠ v) {a b c d : ℝ}
    (e : a • ((1:ℝ),u) - b • ((1:ℝ),v) =
      c • ((1:ℝ),u) - d • ((1:ℝ),v)) : a = c ∧ b = d := by
  obtain ⟨j,hn⟩ : ∃ j : Fin 2, u j ≠ v j := by
    by_contra! h
    apply uv
    ext j
    exact h j
  have bare := congrArg Prod.fst e
  change a*1-b*1 = c*1-d*1 at bare
  have first : a-b = c-d := by simpa only [mul_one] using bare
  have spatial := congrArg (fun p : ℝ × ℝ² => p.2 j) e
  change a*u j-b*v j = c*u j-d*v j at spatial
  have zero : (a-c)*(u j-v j) = 0 := by linear_combination spatial - v j * first
  have ac : a = c := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right (sub_ne_zero.mpr hn))
  exact ⟨ac, by linarith⟩

private lemma multiple_of_span_eq {A B : ℝ × ℝ²}
    (e : Submodule.span ℝ ({A} : Set (ℝ × ℝ²)) = Submodule.span ℝ {B}) :
    ∃ t : ℝ, A = t • B := by
  have hm : A ∈ Submodule.span ℝ ({B} : Set (ℝ × ℝ²)) := by
    rw [← e]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hm
  exact ⟨t,ht.symm⟩

lemma collision {A B C D : ℝ × ℝ²} {u v : ℝ²} {a b c d : ℝ} (uv : u ≠ v)
    (first : A-B = a • ((1:ℝ),u) - b • ((1:ℝ),v))
    (second : C-D = c • ((1:ℝ),u) - d • ((1:ℝ),v))
    (dirs : Submodule.span ℝ ({A-B} : Set (ℝ × ℝ²)) = Submodule.span ℝ {C-D}) :
    a*d = b*c := by
  obtain ⟨t,rel⟩ := multiple_of_span_eq dirs
  rw [first,second,smul_sub,smul_smul,smul_smul] at rel
  obtain ⟨left,right⟩ := independent uv rel
  rw [left,right]
  ring

lemma row_collision {A B C D Y Y' : ℝ × ℝ²} {u v : ℝ²} {a b c d : ℝ} (uv : u ≠ v)
    (au : A-Y = a • ((1:ℝ),u)) (bv : B-Y = b • ((1:ℝ),v))
    (cu : C-Y' = c • ((1:ℝ),u)) (dv : D-Y' = d • ((1:ℝ),v))
    (dirs : Submodule.span ℝ ({A-B} : Set (ℝ × ℝ²)) = Submodule.span ℝ {C-D}) :
    a*d = b*c := collision uv (same_row au bv) (same_row cu dv) dirs

private lemma parametrization {u v : ℝ²} {W : ℝ × ℝ²} {a b t : ℝ}
    (hb : b ≠ 0) (e : a • ((1:ℝ),u)-b • ((1:ℝ),v) = t • W) :
    ∃ c : ℝ, v = c • (W.2 - W.1 • u) +ᵥ u := by
  refine ⟨-t/b, ?_⟩
  have bare := congrArg Prod.fst e
  change a*1-b*1 = t*W.1 at bare
  have first : a-b = t*W.1 := by simpa only [mul_one] using bare
  ext j
  change v j = (-t/b)*(W.2 j-W.1*u j)+u j
  have spatial := congrArg (fun p : ℝ × ℝ² => p.2 j) e
  change a*u j - b*v j = t*W.2 j at spatial
  field_simp [hb]
  linear_combination u j * first - spatial

lemma fiber_card (S : Finset ℝ²) (no5 : NonCollinearFor 5 (S : Set ℝ²))
    (u : ℝ²) (D : Submodule ℝ (ℝ × ℝ²)) :
    (S.filter (fun v => ∃ a b : ℝ, b ≠ 0 ∧
      Submodule.span ℝ ({a • ((1:ℝ),u)-b • ((1:ℝ),v)} : Set (ℝ × ℝ²)) = D)).card ≤ 4 := by
  classical
  by_contra! many
  obtain ⟨F,hF,card⟩ := Finset.exists_subset_card_eq (by exact many)
  obtain ⟨v₀,hv₀⟩ := Finset.card_pos.mp (show 0 < F.card by omega)
  obtain ⟨_,a₀,b₀,_,d₀⟩ := Finset.mem_filter.mp (hF hv₀)
  let W : ℝ × ℝ² := a₀ • ((1:ℝ),u)-b₀ • ((1:ℝ),v₀)
  apply no5 (F : Set ℝ²) (fun v hv => (Finset.mem_filter.mp (hF hv)).1)
    F.finite_toSet (by simpa using card)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨u,W.2-W.1 • u,?_⟩
  intro v hv
  obtain ⟨_,a,b,hb,vd⟩ := Finset.mem_filter.mp (hF hv)
  obtain ⟨t,et⟩ := multiple_of_span_eq (vd.trans d₀.symm)
  exact parametrization hb et

lemma secant_coords {u v : ℝ²} (uv : u ≠ v) :
    let N : ℝ × ℝ² := (u 0*v 1-u 1*v 0, !₂[u 1-v 1, v 0-u 0])
    N ≠ 0 ∧ N.1 + N.2 0*u 0 + N.2 1*u 1 = 0 ∧
      N.1 + N.2 0*v 0 + N.2 1*v 1 = 0 := by
  dsimp
  refine ⟨?_,by ring,by ring⟩
  intro h
  have h₀ := congrArg (fun t : ℝ × ℝ² => t.2 1) h
  have h₁ := congrArg (fun t : ℝ × ℝ² => t.2 0) h
  change v 0-u 0 = 0 at h₀
  change u 1-v 1 = 0 at h₁
  apply uv
  ext j
  fin_cases j
  · exact (sub_eq_zero.mp h₀).symm
  · exact sub_eq_zero.mp h₁

lemma secant_normal {u v : ℝ²} (uv : u ≠ v) : ∃ N : ℝ × ℝ², N ≠ 0 ∧
    (N.1 + N.2 0*u 0 + N.2 1*u 1 = 0) ∧ (N.1 + N.2 0*v 0 + N.2 1*v 1 = 0) :=
  ⟨_,secant_coords uv⟩

lemma dot_gap (N : ℝ × ℝ²) {A B : ℝ × ℝ²} {u v : ℝ²} {a b : ℝ}
    (e : A-B = a • ((1:ℝ),u)-b • ((1:ℝ),v)) :
    N.1*(A-B).1 + N.2 0*(A-B).2 0 + N.2 1*(A-B).2 1 =
      a*(N.1 + N.2 0*u 0 + N.2 1*u 1) - b*(N.1 + N.2 0*v 0 + N.2 1*v 1) := by
  rw [e]
  change N.1*(a*1-b*1) + N.2 0*(a*u 0-b*v 0)+N.2 1*(a*u 1-b*v 1) = _
  ring

lemma span_dot_zero (N : ℝ × ℝ²) {A B : ℝ × ℝ²}
    (e : Submodule.span ℝ ({A} : Set (ℝ × ℝ²)) = Submodule.span ℝ {B})
    (zero : N.1*B.1 + N.2 0*B.2 0 + N.2 1*B.2 1 = 0) :
    N.1*A.1 + N.2 0*A.2 0 + N.2 1*A.2 1 = 0 := by
  obtain ⟨t,rfl⟩ := multiple_of_span_eq e
  change N.1*(t*B.1) + N.2 0*(t*B.2 0) + N.2 1*(t*B.2 1) = 0
  linear_combination t * zero

lemma normal_card (S : Finset ℝ²) (no5 : NonCollinearFor 5 (S : Set ℝ²))
    (N : ℝ × ℝ²) (hn : N ≠ 0) :
    (S.filter (fun x => N.1 + N.2 0*x 0 + N.2 1*x 1 = 0)).card ≤ 4 := by
  classical
  by_contra! many
  obtain ⟨F,hF,card⟩ := Finset.exists_subset_card_eq (by exact many)
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < F.card by omega)
  have lineEq (x) (hx : x ∈ F) : N.1 + N.2 0*x 0 + N.2 1*x 1 = 0 :=
    (Finset.mem_filter.mp (hF hx)).2
  apply no5 (F : Set ℝ²) (fun _ hv => (Finset.mem_filter.mp (hF hv)).1)
    F.finite_toSet (by simpa using card)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨u, (!₂[-N.2 1,N.2 0] : ℝ²), ?_⟩
  intro v hv
  have ev := lineEq v hv
  have eu := lineEq u hu
  by_cases hc : N.2 0 = 0
  · have hd : N.2 1 ≠ 0 := by
      intro h
      apply hn
      apply Prod.ext
      · simpa [hc,h] using eu
      · ext j
        fin_cases j <;> assumption
    refine ⟨-(v 0-u 0)/N.2 1, ?_⟩
    ext j
    fin_cases j
    · change v 0 = (-(v 0-u 0)/N.2 1)*(-N.2 1)+u 0
      field_simp [hd]
      ring
    · change v 1 = (-(v 0-u 0)/N.2 1)*N.2 0+u 1
      rw [hc,mul_zero,zero_add]
      have z : N.2 1*(v 1-u 1)=0 := by rw [hc] at ev eu; linear_combination ev - eu
      exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left hd)
  · refine ⟨(v 1-u 1)/N.2 0, ?_⟩
    ext j
    fin_cases j
    · change v 0 = ((v 1-u 1)/N.2 0)*(-N.2 1)+u 0
      field_simp [hc]
      linear_combination ev - eu
    · change v 1 = ((v 1-u 1)/N.2 0)*N.2 0+u 1
      field_simp [hc]
      ring

end PencilNewWedgeGeom

/- Colliding marked wedges and a multiplicatively separated subsystem. -/

open Finset
open scoped Classical
namespace PencilNewCollision

/-- Cauchy--Schwarz for the exact number of ordered coincidences of a label. -/
theorem label_collisions {α σ : Type*} (W : Finset α) (label : α → σ) :
    W.card^2 ≤ (W.image label).card *
      ((W ×ˢ W).filter (fun p => label p.1=label p.2)).card := by
  classical
  let S := W.image label
  let C := (W ×ˢ W).filter fun p => label p.1=label p.2
  let F (s : σ) := W.filter fun w => label w=s
  have partition : W.card = ∑ s ∈ S, (F s).card :=
    card_eq_sum_card_fiberwise (f := label) (fun w hw => mem_image_of_mem _ hw)
  have cp : C.card = ∑ s ∈ S, (F s).card^2 := by
    calc
      _ = ∑ s ∈ S, (C.filter fun p => label p.1=s).card := by
        apply card_eq_sum_card_fiberwise
        intro p hp
        exact mem_image_of_mem _ (mem_product.mp (mem_filter.mp hp).1).1
      _ = _ := by
        refine sum_congr rfl fun s _ => ?_
        have h : (C.filter fun p => label p.1=s) = F s ×ˢ F s := by
          ext p
          simp only [C,F,mem_filter,mem_product]
          grind
        rw [h, card_product, pow_two]
  change W.card^2 ≤ S.card*C.card
  rw [partition,cp]
  exact_mod_cast sq_sum_le_card_mul_sum_sq (s := S) (f := fun s => (F s).card)

/-- For a collection of marked wedges, suppose equal signatures preserve the
two column marks and force the corresponding minor of the weight matrix to
vanish. Then the weights factor on many of the original edges. -/
theorem factored {R Z C D : Type*} (E : Finset (R × Z)) (W : Finset (R × Z × Z))
    (mark : R × Z → C) (g : R → C → ℝ) (sig : R × Z × Z → D)
    (nonempty : W.Nonempty)
    (edges : ∀ w ∈ W, (w.1,w.2.1) ∈ E ∧ (w.1,w.2.2) ∈ E)
    (unique : Set.InjOn (fun e : R × Z => (e.1,mark e)) (E : Set (R × Z)))
    (nz : ∀ e ∈ E, g e.1 (mark e) ≠ 0)
    (matching : ∀ w ∈ W, ∀ v ∈ W, sig w=sig v →
      mark (w.1,w.2.1)=mark (v.1,v.2.1) ∧ mark (w.1,w.2.2)=mark (v.1,v.2.2) ∧
      g w.1 (mark (w.1,w.2.1))*g v.1 (mark (v.1,v.2.2)) =
        g w.1 (mark (v.1,v.2.2))*g v.1 (mark (w.1,w.2.1))) :
    ∃ U ⊆ E, W.card^2 ≤ (W.image sig).card*(E.card*U.card) ∧
      ∃ r : R → ℝ, ∃ h : C → ℝ, (∀ x, h x≠0) ∧
        ∀ e ∈ U, r e.1≠0 ∧ g e.1 (mark e)=r e.1*h (mark e) := by
  classical
  let Q := (W ×ˢ W).filter (fun p => sig p.1=sig p.2)
  let U (p : R × Z) := E.filter fun e =>
    g p.1 (mark p)*g e.1 (mark e)=g p.1 (mark e)*g e.1 (mark p)
  let B := (E ×ˢ E).filter (fun p => p.2 ∈ U p.1)
  let corners (p : (R × Z × Z) × (R × Z × Z)) : (R × Z) × (R × Z) :=
    ((p.1.1,p.1.2.1),(p.2.1,p.2.2.2))
  have features {w v : R × Z × Z} (h : (w,v) ∈ Q) :
      w∈W ∧ v∈W ∧ mark (w.1,w.2.1)=mark (v.1,v.2.1) ∧
      mark (w.1,w.2.2)=mark (v.1,v.2.2) ∧
      g w.1 (mark (w.1,w.2.1))*g v.1 (mark (v.1,v.2.2)) =
        g w.1 (mark (v.1,v.2.2))*g v.1 (mark (w.1,w.2.1)) := by
    obtain ⟨hprod,hs⟩ := mem_filter.mp h
    obtain ⟨hw,hv⟩ := mem_product.mp hprod
    exact ⟨hw,hv,matching w hw v hv hs⟩
  have into : Q.card ≤ B.card := by
    apply card_le_card_of_injOn corners
    · rintro ⟨w,v⟩ hp
      obtain ⟨hw,hv,_,_,hbal⟩ := features hp
      exact mem_filter.mpr ⟨mem_product.mpr ⟨(edges w hw).1,(edges v hv).2⟩,
        mem_filter.mpr ⟨(edges v hv).2,hbal⟩⟩
    · rintro ⟨⟨i,a,b⟩,⟨j,c,d⟩⟩ hp ⟨⟨i',a',b'⟩,⟨j',c',d'⟩⟩ hp' heq
      change ((i,a),(j,d)) = ((i',a'),(j',d')) at heq
      cases heq
      obtain ⟨hw,hv,hx,hy,_⟩ := features hp
      obtain ⟨hw',hv',hx',hy',_⟩ := features hp'
      have hb : (i,b)=(i,b') := unique (edges _ hw).2 (edges _ hw').2
        (Prod.ext rfl (hy.trans hy'.symm))
      have hc : (j,c)=(j,c') := unique (edges _ hv).1 (edges _ hv').1
        (Prod.ext rfl (hx.symm.trans hx'))
      cases hb
      cases hc
      rfl
  obtain ⟨w,hw⟩ := nonempty
  have ene : E.Nonempty := ⟨_,(edges w hw).1⟩
  obtain ⟨p,hp,largest⟩ := E.exists_max_image (fun e => (U e).card) ene
  have bcap : B.card ≤ E.card*(U p).card := by
    calc
      _ = ∑ e ∈ E, (B.filter fun q => q.1=e).card := by
        apply card_eq_sum_card_fiberwise
        intro q hq
        exact (mem_product.mp (mem_filter.mp hq).1).1
      _ ≤ ∑ e ∈ E, (U p).card := by
        refine sum_le_sum fun e he => le_trans ?_ (largest e he)
        apply card_le_card_of_injOn Prod.snd
        · intro q hq
          obtain ⟨hq,heq⟩ := mem_filter.mp hq
          exact heq ▸ (mem_filter.mp hq).2
        · intro x hx y hy h
          exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) h
      _ = _ := by simp
  refine ⟨U p, filter_subset _ _, (label_collisions W sig).trans
    (Nat.mul_le_mul_left _ (into.trans bcap)), ?_⟩
  refine ⟨fun i => g i (mark p)/g p.1 (mark p),
    fun c => if g p.1 c=0 then 1 else g p.1 c, ?_, ?_⟩
  · intro c
    change (if g p.1 c=0 then (1:ℝ) else g p.1 c) ≠ 0
    split_ifs with h
    · exact one_ne_zero
    · exact h
  intro e he
  obtain ⟨he,hbal⟩ := mem_filter.mp he
  have hprod : g p.1 (mark e)*g e.1 (mark p) ≠ 0 := hbal ▸ mul_ne_zero (nz p hp) (nz e he)
  have hc := left_ne_zero_of_mul hprod
  have hr := right_ne_zero_of_mul hprod
  simp only [if_neg hc]
  refine ⟨div_ne_zero hr (nz p hp), ?_⟩
  field_simp [nz p hp]
  linarith only [hbal]

end PencilNewCollision

/- Abundance of distinct endpoint pairs with many common rows. -/

open Finset
open scoped Classical
namespace PencilNewCollision

theorem frequent_wedges {R Z : Type*} (T : Finset R) (S : Finset Z) (E : Finset (R × Z))
    {n : ℕ} {ρ : ℝ} (hn : 0<n) (hr : 0<ρ) (ht : T.card≤n) (hs : S.card≤n)
    (inc : E ⊆ T ×ˢ S) (dense : ρ*(n:ℝ)^2 ≤ E.card) (big : 4 ≤ ρ^2*(n:ℝ)) :
    ∃ W : Finset (R × Z × Z), (ρ^2/2)*(n:ℝ)^3 ≤ W.card ∧
      ∀ w ∈ W, (w.1,w.2.1) ∈ E ∧ (w.1,w.2.2) ∈ E ∧ w.2.1≠w.2.2 ∧
        (ρ^2/4)*(n:ℝ) ≤ ((T.filter fun i => (i,w.2.1)∈E ∧ (i,w.2.2)∈E).card:ℝ) := by
  classical
  let P := S ×ˢ S
  let N (i : R) := S.filter fun z => (i,z)∈E
  let M (p : Z × Z) := T.filter fun i => (i,p.1)∈E ∧ (i,p.2)∈E
  let τ := (ρ^2/4)*(n:ℝ)
  let A := (T ×ˢ P).filter fun w => (w.1,w.2.1)∈E ∧ (w.1,w.2.2)∈E
  let W := A.filter fun w => w.2.1≠w.2.2 ∧ τ≤((M w.2).card:ℝ)
  let D := A.filter fun w => w.2.1=w.2.2
  let H := A.filter fun w => ((M w.2).card:ℝ)<τ
  have hτ : 0 ≤ τ := by dsimp only [τ]; positivity
  have nr : (0:ℝ) < n := by exact_mod_cast hn
  have es : E.card = ∑ i ∈ T, (N i).card := by
    have he : (T ×ˢ S).filter (fun p => p∈E) = E := by
      ext p
      simp
      exact fun h => mem_product.mp (inc h)
    calc
      _ = ((T ×ˢ S).filter (fun p => p∈E)).card := congrArg card he.symm
      _ = _ := by simp only [N,card_filter,sum_product]
  have na (i : R) : P.filter (fun p => (i,p.1)∈E ∧ (i,p.2)∈E) = N i ×ˢ N i := by
    ext p
    simp only [P,N,mem_filter,mem_product]
    tauto
  have ac : A.card = ∑ i ∈ T, (N i).card^2 := by
    change ((T ×ˢ P).filter _).card=_
    rw [card_filter,sum_product]
    refine sum_congr rfl fun i _ => ?_
    change (∑ p ∈ P, if (i,p.1)∈E ∧ (i,p.2)∈E then 1 else 0)=(N i).card^2
    rw [←card_filter,na,card_product,pow_two]
  have cs : E.card^2 ≤ T.card*A.card := by
    rw [es,ac]
    exact_mod_cast sq_sum_le_card_mul_sum_sq (s := T) (f := fun i => (N i).card)
  have lower : ρ^2*(n:ℝ)^3 ≤ A.card := by
    have cc : (E.card:ℝ)^2 ≤ (n:ℝ)*A.card := by
      exact_mod_cast cs.trans (Nat.mul_le_mul_right _ ht)
    have sqe := pow_le_pow_left₀ (by positivity : (0:ℝ)≤ρ*(n:ℝ)^2) dense 2
    apply le_of_mul_le_mul_left (a := (n:ℝ)) _ nr
    linarith only [show (ρ*(n:ℝ)^2)^2 ≤ (n:ℝ)*A.card from sqe.trans cc,
      show (n:ℝ)*(ρ^2*(n:ℝ)^3)=(ρ*(n:ℝ)^2)^2 by ring]
  have dc : D.card ≤ E.card := by
    apply card_le_card_of_injOn (fun w : R × Z × Z => (w.1,w.2.1))
    · intro w hw
      exact (mem_filter.mp (mem_filter.mp hw).1).2.1
    · rintro ⟨i,a,b⟩ h ⟨j,c,d⟩ h' heq
      change (i,a)=(j,c) at heq
      cases heq
      have hab : a=b := (mem_filter.mp h).2
      have had : a=d := (mem_filter.mp h').2
      cases hab
      cases had
      rfl
  have hc : (H.card:ℝ) ≤ (n:ℝ)^2*τ := by
    have part : H.card = ∑ p ∈ P, (H.filter fun q => q.2=p).card := by
      apply card_eq_sum_card_fiberwise
      intro q hq
      exact (mem_product.mp (mem_filter.mp (mem_filter.mp hq).1).1).2
    have fiber (p : Z × Z) : ((H.filter fun q => q.2=p).card:ℝ) ≤ τ := by
      by_cases h : ((M p).card:ℝ)<τ
      · apply le_trans _ h.le
        exact_mod_cast (show (H.filter fun q => q.2=p).card ≤ (M p).card from by
          apply card_le_card_of_injOn Prod.fst
          · intro q hq
            have hqH : q∈H := (mem_filter.mp hq).1
            have hqp : q.2=p := (mem_filter.mp hq).2
            have hqA : q∈A := (mem_filter.mp hqH).1
            have hqT : q.1∈T := (mem_product.mp (mem_filter.mp hqA).1).1
            rw [←hqp]
            exact mem_filter.mpr ⟨hqT,(mem_filter.mp hqA).2⟩
          · intro x hx y hy hxy
            exact Prod.ext hxy ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))
      · have he : (H.filter fun q => q.2=p) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro q hq
          obtain ⟨hq,he⟩ := mem_filter.mp hq
          exact h (he ▸ (mem_filter.mp hq).2)
        simpa only [he,card_empty,Nat.cast_zero] using hτ
    have pc : (P.card:ℝ) ≤ (n:ℝ)^2 := by
      dsimp [P]
      rw [card_product]
      exact_mod_cast (show S.card*S.card≤n^2 by simpa [pow_two] using Nat.mul_le_mul hs hs)
    calc
      _ = ∑ p ∈ P, ((H.filter fun q => q.2=p).card:ℝ) := by exact_mod_cast part
      _ ≤ ∑ _p ∈ P, τ := sum_le_sum fun p _ => fiber p
      _ = (P.card:ℝ)*τ := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right pc hτ
  have cover : A ⊆ (W ∪ D) ∪ H := by
    intro w hw
    by_cases d : w.2.1=w.2.2
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hw,d⟩))
    by_cases low : ((M w.2).card:ℝ)<τ
    · exact mem_union_right _ (mem_filter.mpr ⟨hw,low⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hw,d,le_of_not_gt low⟩))
  have upper : A.card ≤ W.card+D.card+H.card :=
    (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  have dd : (D.card:ℝ) ≤ (n:ℝ)^2 := by
    exact_mod_cast dc.trans ((card_le_card inc).trans (by rw [card_product,pow_two]; exact Nat.mul_le_mul ht hs))
  refine ⟨W,?_,?_⟩
  · have up : (A.card:ℝ) ≤ W.card+D.card+H.card := by exact_mod_cast upper
    have diag := mul_le_mul_of_nonneg_right big (sq_nonneg (n:ℝ))
    dsimp only [τ] at hc
    nlinarith only [lower,up,dd,hc,diag]
  · intro w hw
    obtain ⟨ha,hh⟩ := mem_filter.mp hw
    exact ⟨(mem_filter.mp ha).2.1,(mem_filter.mp ha).2.2,hh⟩

end PencilNewCollision

/- Density constants for the finite collision estimate. -/

open Finset
open scoped Classical
namespace PencilNewCollision

theorem density_out {w s e u n : ℕ} {ρ K : ℝ} (hn : 0<n) (hr : 0<ρ) (hk : 0<K)
    (wedges : (ρ^2/2)*(n:ℝ)^3 ≤ w) (labels : (s:ℝ)≤K*(n:ℝ)^2)
    (edgecap : (e:ℝ) ≤ (n:ℝ)^2) (count : w^2 ≤ s*(e*u)) :
    (ρ^4/(4*K))*(n:ℝ)^2 ≤ u := by
  have nr : (0:ℝ)<n := by exact_mod_cast hn
  have rounded : (w:ℝ)^2 ≤ s*(e*u) := by exact_mod_cast count
  have lower := pow_le_pow_left₀ (by positivity : (0:ℝ)≤(ρ^2/2)*(n:ℝ)^3) wedges 2
  have upper : (s:ℝ)*(e*u) ≤ (K*(n:ℝ)^2)*((n:ℝ)^2*u) :=
    mul_le_mul labels (mul_le_mul_of_nonneg_right edgecap (Nat.cast_nonneg _))
      (by positivity) (by positivity)
  apply le_of_mul_le_mul_left (a := K*(n:ℝ)^4) _ (by positivity)
  calc
    _ = ((ρ^2/2)*(n:ℝ)^3)^2 := by field_simp [ne_of_gt hk]; ring
    _ ≤ (K*(n:ℝ)^2)*((n:ℝ)^2*u) := lower.trans (rounded.trans upper)
    _ = _ := by ring

end PencilNewCollision

/- Counting feasible projective labels and their two endpoint marks. -/

open Finset
open scoped Classical
namespace PencilNewCollision

theorem card_labels {ι δ α : Type*} (W : Finset ι) (D : Finset δ) (S : Finset α)
    (d : ι → δ) (u v : ι → α) (possible : δ → α → Finset α)
    (ds : ∀ w ∈ W, d w ∈ D) (us : ∀ w ∈ W, u w ∈ S)
    (vs : ∀ w ∈ W, v w ∈ possible (d w) (u w))
    (cap : ∀ j ∈ D, ∀ a ∈ S, (possible j a).card ≤ 4) :
    (W.image (fun w => (d w,u w,v w))).card ≤ D.card*S.card*4 := by
  classical
  let A := W.image (fun w => (d w,u w,v w))
  let key (a : δ × α × α) := (a.1,a.2.1)
  have hit : ∀ a ∈ A, key a ∈ D ×ˢ S := by
    intro a ha
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ha
    exact mem_product.mpr ⟨ds w hw,us w hw⟩
  have thin : ∀ t ∈ D ×ˢ S, (A.filter (fun a => key a=t)).card ≤ 4 := by
    rintro ⟨j,b⟩ ht
    obtain ⟨hj,hb⟩ := mem_product.mp ht
    refine le_trans ?_ (cap j hj b hb)
    apply card_le_card_of_injOn (fun a : δ × α × α => a.2.2)
    · intro a ha
      obtain ⟨ha,h⟩ := mem_filter.mp ha
      obtain ⟨w,hw,rfl⟩ := mem_image.mp ha
      change (d w,u w)=(j,b) at h
      cases h
      exact vs w hw
    · rintro ⟨i,x,y⟩ h ⟨i',x',y'⟩ h' hy
      have eqn : (i,x)=(i',x') := (mem_filter.mp h).2.trans (mem_filter.mp h').2.symm
      cases eqn
      cases hy
      rfl
  have c := card_le_mul_card_image_of_maps_to hit 4 thin
  simpa only [A,card_product,Nat.mul_comm 4] using c

end PencilNewCollision

/- Density of multiplicatively factored lift gaps from rich projective directions. -/
namespace PencilCleanTable
open Finset EuclideanGeometry
open scoped Classical
abbrev Pt := ℝ²
abbrev H := ℝ × Pt

private theorem image_irrel {ι α : Type*} (W : Finset ι) (f : ι→α) (d e : DecidableEq α) :
    (@Finset.image ι α d f W).card=(@Finset.image ι α e f W).card := by
  rw [Subsingleton.elim d e]

private theorem filter_irrel {ι : Type*} (W : Finset ι) (p : ι→Prop) (d e : DecidablePred p) :
    (@Finset.filter ι p d W).card=(@Finset.filter ι p e W).card := by
  rw [Subsingleton.elim d e]

set_option maxHeartbeats 1800000 in
theorem factor (direction_bound : PencilWantedDirections.Bound) : PencilRowsInput.TableFactor := by
  classical
  intro ρ hρ
  let τ := ρ^2/4
  let β := ρ^2/2
  have ht : 0 < τ := by dsimp [τ]; positivity
  have hb : 0 < β := by dsimp [β]; positivity
  obtain ⟨K,hK,N,bound⟩ := direction_bound τ ht
  obtain ⟨M,hM⟩ := exists_nat_gt (4/ρ^2)
  let η := β^2/(4*K)
  have hη : 0<η := by dsimp [η]; positivity
  refine ⟨η,hη,max (max M N) 1,?_⟩
  intro S hn no5 E x P Q contained dense marks iu iz data
  let n := S.card
  have hn' : 0<n := by dsimp [n]; omega
  have npos : 0<(n:ℝ) := by exact_mod_cast hn'
  have hlarge : 4≤ρ^2*(n:ℝ) := by
    have a : M≤n := by dsimp [n]; omega
    have b : 4/ρ^2 ≤ (n:ℝ) := hM.le.trans (by exact_mod_cast a)
    simpa only [mul_comm] using (div_le_iff₀ (sq_pos_of_pos hρ)).mp b
  obtain ⟨W,many,good⟩ := PencilNewCollision.frequent_wedges S S E hn' hρ le_rfl le_rfl contained dense hlarge
  let Y (i : Pt) : H := (P i,P i • i)
  let Z (q : Pt) : H := (Q q,Q q • q)
  let gap (e : Pt×Pt) := Q e.2-P e.1
  let d (w : Pt×Pt×Pt) := Submodule.span ℝ ({Z w.2.1-Z w.2.2}:Set H)
  let u (w : Pt×Pt×Pt) := x (w.1,w.2.1)
  let v (w : Pt×Pt×Pt) := x (w.1,w.2.2)
  let D := W.image d
  have weights (e) (he : e∈E) : gap e≠0 ∧ Z e.2-Y e.1=gap e • ((1:ℝ),x e) := (data e he).2.2
  have unequal (w) (hw : w∈W) : u w≠v w := by
    intro he
    obtain ⟨a,b,ne,_⟩ := good w hw
    exact ne (congrArg Prod.snd (iu a b (Prod.ext rfl he)))
  have zg (w) (hw : w∈W) : Z w.2.1≠Z w.2.2 := by
    intro e
    obtain ⟨_,other,ne,_⟩ := good w hw
    exact ne (OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R1_H2_R3_H3_R1.same_difference
      (data _ other).2.1 e).1
  have dc : (D.card:ℝ) ≤ K*n := by
    apply bound S (by omega) no5 E W x Y Z gap contained marks iu iz weights
    intro w hw
    obtain ⟨a,b,ne,rich⟩ := good w hw
    refine ⟨a,b,ne,zg w hw,?_⟩
    dsimp only [τ,n] at rich ⊢
    convert rich using 1
    first | rfl | (congr 1; apply filter_irrel)
  let poss (k : Submodule ℝ H) (a : Pt) := S.filter (fun b => ∃ s t : ℝ, t≠0 ∧
    Submodule.span ℝ ({s • ((1:ℝ),a)-t • ((1:ℝ),b)}:Set H)=k)
  have belongs (w) (hw : w∈W) : v w∈poss (d w) (u w) := by
    obtain ⟨he,hf,_,_⟩ := good w hw
    obtain ⟨_,y⟩ := weights _ he
    obtain ⟨nz,z⟩ := weights _ hf
    refine mem_filter.mpr ⟨marks _ hf,gap (w.1,w.2.1),gap (w.1,w.2.2),nz,?_⟩
    dsimp only [d,u,v]
    rw [PencilNewWedgeGeom.same_row y z]
  let sig (w : Pt×Pt×Pt) := (d w,u w,v w)
  have count : (W.image sig).card ≤ D.card*S.card*4 := by
    have raw := PencilNewCollision.card_labels W D S d u v poss (fun w hw => mem_image_of_mem d hw)
      (fun w hw => marks _ (good w hw).1) belongs
      (fun k _ a _ => PencilNewWedgeGeom.fiber_card S no5 a k)
    exact (image_irrel W sig _ _).trans_le raw
  let lookup (i a : Pt) := if h : ∃ e∈E,e.1=i ∧ x e=a then gap h.choose else 1
  have read (e) (he : e∈E) : lookup e.1 (x e)=gap e := by
    let hh : ∃ f∈E,f.1=e.1 ∧ x f=x e := ⟨e,he,rfl,rfl⟩
    have same : hh.choose=e := iu hh.choose_spec.1 he (Prod.ext hh.choose_spec.2.1 hh.choose_spec.2.2)
    simp only [lookup,dif_pos hh,same]
  have nonempty : W.Nonempty := by
    rw [←card_pos]
    exact_mod_cast lt_of_lt_of_le (by positivity : (0:ℝ)<β*(n:ℝ)^3) many
  obtain ⟨U,sub,ineq,r,h,nz,balanced⟩ := PencilNewCollision.factored E W x lookup sig nonempty
    (fun w hw => ⟨(good w hw).1,(good w hw).2.1⟩) iu
    (fun e he => (read e he).symm ▸ (weights e he).1) (by
      intro w hw w' hw' hs
      obtain ⟨hd,hx⟩ := Prod.mk.inj hs
      obtain ⟨ha,hb'⟩ := Prod.mk.inj hx
      obtain ⟨a,b,_,_⟩ := good w hw
      obtain ⟨a',b',_,_⟩ := good w' hw'
      refine ⟨ha,hb',?_⟩
      have cross₁ : lookup w.1 (x (w'.1,w'.2.2))=gap (w.1,w.2.2) :=
        (congrArg (lookup w.1) hb'.symm).trans (read _ b)
      have cross₂ : lookup w'.1 (x (w.1,w.2.1))=gap (w'.1,w'.2.1) :=
        (congrArg (lookup w'.1) ha).trans (read _ a')
      rw [read _ a,read _ b',cross₁,cross₂]
      have e₁ := (weights _ a).2
      have e₂ := (weights _ b).2
      have e₃ := (weights _ a').2
      have e₄ := (weights _ b').2
      change Z _-Y _=gap _ • ((1:ℝ),u w') at e₃
      change Z _-Y _=gap _ • ((1:ℝ),v w') at e₄
      rw [←ha] at e₃
      rw [←hb'] at e₄
      exact PencilNewWedgeGeom.row_collision (unequal w hw) e₁ e₂ e₃ e₄ hd)
  have ecount : E.card ≤ n^2 := (card_le_card contained).trans_eq (by simp [n,pow_two])
  have scount : ((W.image sig).card:ℝ) ≤ 4*K*(n:ℝ)^2 := calc
    _ ≤ (D.card:ℝ)*n*4 := by exact_mod_cast count
    _ ≤ (K*n)*n*4 := by gcongr
    _ = _ := by ring
  have combo : W.card^2≤(W.image sig).card*(E.card*U.card) := ineq.trans_eq (congrArg (fun t => t*(E.card*U.card)) (image_irrel W sig _ _))
  have ud : η*(n:ℝ)^2 ≤ U.card := by
    have hu := PencilNewCollision.density_out hn' hρ (show 0<4*K by positivity) many scount
      (by exact_mod_cast ecount) combo
    convert hu using 1
    dsimp [η,β]
    ring
  refine ⟨U,sub,ud,h,r,?_⟩
  intro e he
  obtain ⟨rn,f⟩ := balanced e he
  exact ⟨nz _,rn,(read e (sub he)).symm.trans f⟩

end PencilCleanTable

/- Incidence multiplicities for the secant directions of common rows. -/

namespace PencilCommonDirections
open EuclideanGeometry Finset
open scoped Classical
open PencilNewRep (rep)

private lemma rep_set (T : Finset (ℝ × ℝ²)) (φ : (ℝ × ℝ²) →ₗ[ℝ] ℝ)
    (nz : ∀ t ∈ T, φ t ≠ 0) : PencilNewDirection.representatives (T.image (rep φ)) := by
  classical
  have level (u) (hu : u ∈ T.image (rep φ)) : φ u = 1 := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
    exact PencilNewRep.level (nz t ht)
  refine ⟨?_,fun u hu v hv c _ eqn => PencilNewRep.scalar_unique φ (level u hu) (level v hv) eqn⟩
  intro u hu z
  have val := level u hu
  rw [z,map_zero] at val
  exact zero_ne_one val

private lemma norm_inc (φ : (ℝ × ℝ²) →ₗ[ℝ] ℝ) {p l : ℝ × ℝ²}
    (e : l.1*p.1+l.2 0*p.2 0+l.2 1*p.2 1=0) :
    PencilNewDirection.dot (rep φ p) (rep φ l) = 0 := by
  change ((φ p)⁻¹*p.1)*((φ l)⁻¹*l.1)+((φ p)⁻¹*p.2 0)*((φ l)⁻¹*l.2 0)+
    ((φ p)⁻¹*p.2 1)*((φ l)⁻¹*l.2 1)=0
  linear_combination ((φ p)⁻¹*(φ l)⁻¹)*e

private lemma norm_affine (φ : (ℝ × ℝ²) →ₗ[ℝ] ℝ) {l : ℝ × ℝ²} {u : ℝ²}
    (e : l.1+l.2 0*u 0+l.2 1*u 1 = 0) :
    (rep φ l).1+(rep φ l).2 0*u 0+(rep φ l).2 1*u 1 = 0 := by
  change (φ l)⁻¹*l.1+((φ l)⁻¹*l.2 0)*u 0+((φ l)⁻¹*l.2 1)*u 1=0
  linear_combination (φ l)⁻¹*e

private lemma span_rep (φ : (ℝ × ℝ²) →ₗ[ℝ] ℝ) {p : ℝ × ℝ²} (nz : φ p ≠ 0) :
    Submodule.span ℝ ({rep φ p} : Set (ℝ × ℝ²)) = Submodule.span ℝ {p} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro u hu
    rw [Set.mem_singleton_iff.mp hu]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self p)
  · apply Submodule.span_le.mpr
    rintro u hu
    rw [Set.mem_singleton_iff.mp hu]
    exact Submodule.mem_span_singleton.mpr ⟨_,PencilNewRep.recover nz⟩

theorem common_directions (st : ∀ (Q : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)) (k : ℕ),
    2 ≤ k → (∀ l ∈ L, IsLine l ∧ k ≤ ((Q : Set ℝ²) ∩ (l : Set ℝ²)).ncard) →
    k^3*L.card ≤ 2304*(Q.card^2+k^2*Q.card)) : PencilWantedDirections.Bound := by
  classical
  intro α hα
  obtain ⟨K,hK,N,hN⟩ := PencilNewDirection.rich_linear st (α/4) (by positivity)
  refine ⟨K,hK,N,?_⟩
  intro S size no5 E W x Y Z gap _ inside injRow injEnd edge wedges
  let pairs := (S ×ˢ S).filter fun p => p.1 ≠ p.2
  let norm (p : ℝ² × ℝ²) : ℝ × ℝ² :=
    (p.1 0*p.2 1-p.1 1*p.2 0, !₂[p.1 1-p.2 1, p.2 0-p.1 0])
  let diff (w : ℝ² × ℝ² × ℝ²) := Z w.2.1-Z w.2.2
  let normals := pairs.image norm
  let deltas := W.image diff
  obtain ⟨φ,avoid⟩ := PencilNewRep.nonvanishing (normals ∪ deltas)
  have nonN (p) (hp : p ∈ normals) : φ p ≠ 0 := by
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hp
    exact avoid _ (mem_union_left _ (mem_image_of_mem norm hs))
      (PencilNewWedgeGeom.secant_coords (mem_filter.mp hs).2).1
  have nonD (p) (hp : p ∈ deltas) : φ p ≠ 0 := by
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hp
    exact avoid _ (mem_union_right _ (mem_image_of_mem diff hw))
      (sub_ne_zero.mpr (wedges _ hw).2.2.2.1)
  let L := normals.image (rep φ)
  let D := deltas.image (rep φ)
  have smallL : L.card ≤ S.card^2 := by
    calc L.card ≤ normals.card := card_image_le
         _ ≤ pairs.card := card_image_le
         _ ≤ (S ×ˢ S).card := card_le_card (filter_subset _ _)
         _ = _ := by simp [sq]
  have incid (q) (hq : q ∈ D) :
      (α/4)*(S.card:ℝ) ≤ ((L.filter fun l => PencilNewDirection.dot q l = 0).card:ℝ) := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hp
    let a := w.2.1
    let b := w.2.2
    let I := S.filter fun i => (i,a) ∈ E ∧ (i,b) ∈ E
    let J := L.filter fun l => PencilNewDirection.dot (rep φ (diff w)) l = 0
    let s (i : ℝ²) := (x (i,a),x (i,b))
    let f (i : ℝ²) := rep φ (norm (s i))
    have valid (i) (hi : i ∈ I) : s i ∈ pairs := by
      obtain ⟨_,hiA,hiB⟩ := mem_filter.mp hi
      refine mem_filter.mpr ⟨mem_product.mpr ⟨inside _ hiA,inside _ hiB⟩,?_⟩
      intro eqn
      have eqpair : (i,a)=(i,b) := injRow hiA hiB (Prod.ext rfl eqn)
      exact (wedges w hw).2.2.1 (congrArg Prod.snd eqpair)
    have maps (i) (hi : i ∈ I) : f i ∈ J := by
      have vp := valid i hi
      obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hi
      have coords := PencilNewWedgeGeom.secant_coords (mem_filter.mp vp).2
      have de := PencilNewWedgeGeom.same_row (edge _ h₁).2 (edge _ h₂).2
      have zero := PencilNewWedgeGeom.dot_gap (norm (s i)) de
      change _ = gap (i,a)*((norm (s i)).1+(norm (s i)).2 0*(s i).1 0+
        (norm (s i)).2 1*(s i).1 1)-gap (i,b)*((norm (s i)).1+(norm (s i)).2 0*(s i).2 0+
        (norm (s i)).2 1*(s i).2 1) at zero
      have top : (norm (s i)).1+(norm (s i)).2 0*(s i).1 0+(norm (s i)).2 1*(s i).1 1=0 := coords.2.1
      have bot : (norm (s i)).1+(norm (s i)).2 0*(s i).2 0+(norm (s i)).2 1*(s i).2 1=0 := coords.2.2
      rw [top,bot,mul_zero,mul_zero,sub_zero] at zero
      exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_image_of_mem norm vp),norm_inc φ zero⟩
    have four (l) (hl : l ∈ J) : (I.filter fun i => f i=l).card ≤ 4 := by
      have ln := (rep_set normals φ nonN).1 l (mem_filter.mp hl).1
      apply le_trans _ (PencilNewWedgeGeom.normal_card S no5 l ln)
      apply card_le_card_of_injOn (fun i => x (i,a))
      · intro i hi
        obtain ⟨hi,eqn⟩ := mem_filter.mp hi
        have vp := valid i hi
        have coords := PencilNewWedgeGeom.secant_coords (mem_filter.mp vp).2
        apply mem_filter.mpr
        refine ⟨inside _ (mem_filter.mp hi).2.1,?_⟩
        rw [←eqn]
        exact norm_affine φ coords.2.1
      · intro i hi j hj same
        have left := (mem_filter.mp (mem_filter.mp hi).1).2.1
        have right := (mem_filter.mp (mem_filter.mp hj).1).2.1
        exact congrArg Prod.fst (injEnd left right (Prod.ext rfl same))
    have count : I.card ≤ 4*J.card := by
      calc I.card = ∑ l ∈ J, (I.filter (fun i => f i=l)).card :=
                card_eq_sum_card_fiberwise (fun i hi => maps i hi)
           _ ≤ ∑ _l ∈ J, 4 := sum_le_sum four
           _ = _ := by simp [Nat.mul_comm]
    have count' : (I.card:ℝ) ≤ 4*J.card := by exact_mod_cast count
    have low : α*(S.card:ℝ) ≤ I.card := (wedges w hw).2.2.2.2
    change _ ≤ (J.card:ℝ)
    linarith
  have rich := hN S.card size D L (rep_set _ _ nonD) (rep_set _ _ nonN) smallL incid
  apply le_trans _ rich
  apply Nat.cast_le.mpr
  apply le_trans _ (Finset.card_image_le (s:=D)
    (f:=fun p : ℝ × ℝ² => Submodule.span ℝ ({p} : Set (ℝ × ℝ²))))
  apply card_le_card
  intro p hp
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hp
  have hd := mem_image_of_mem diff hw
  exact mem_image.mpr ⟨_,mem_image_of_mem (rep φ) hd,span_rep φ (nonD _ hd)⟩

end PencilCommonDirections

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R1_H2_R3_H3_R1.H2 :=
  PencilRowsInput.direct (PencilCleanTable.factor
    (PencilCommonDirections.common_directions OMA.ST105.rich))
    (PencilHomothety.parallel_of_rich (PencilProjectRich.rich_linear OMA.ST105.rich))
