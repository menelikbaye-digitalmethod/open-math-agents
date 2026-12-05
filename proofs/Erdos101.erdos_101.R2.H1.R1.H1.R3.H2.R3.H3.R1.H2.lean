import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3_H3_R1
import Mathlib

/-!
Paired balanced rectangles through common marked triples.

An averaged rectangle fixes a factorization of the first gain on a dense
subfamily. Swapping the second and third coordinates lets the geometric
gain transfer factor the second gain on a further dense subfamily.
The inherited paired-rectangle estimate then gives the required sixth-power
count. Every retained carrier line occurs in the original input family.

This adapts AlfredMelson's checked geometric transfer in PR49833,
commit 21f814f313ea72c26c30daab36fc6445de0d2aa0, to expose the dense
factorized subfamily directly. The reused incidence estimate is due to
JaviSoto; its source and license credits are retained below. The imported
reduction PR54160 supplies the finite averaging, role thinning, and paired
rectangle count. The new role-swap adapters and exact H2 integration are by
AlfredMelson with Codex, GPT-6 Astra Pro, November 2026.
-/

/-! # Beck–Szemerédi–Trotter: a linear lower bound for blocking all determined lines

We prove the crossing inequality by finite sampling, realize planar drawings as grid minors,
and sum the rich-line bound over multiplicity thresholds. Credit: @JaviSoto. -/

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
Credit: @JaviSoto. -/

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

open scoped EuclideanGeometry Classical

namespace OMA.Erdos101Rich

/-- A real projective point in the standard affine chart or on its line at infinity. -/
inductive Direction where
  | finite (u v : ℝ)
  | infinite (slope : Option ℝ)

/-- A line through affine points, with the vertical case represented separately. -/
inductive Secant where
  | vertical (u : ℝ)
  | graph (slope intercept : ℝ)

def incident : Direction → Secant → Prop
  | .finite u _, .vertical a => u = a
  | .finite u v, .graph m b => v = m * u + b
  | .infinite none, .vertical _ => True
  | .infinite (some s), .graph m _ => s = m
  | .infinite _, _ => False

noncomputable def Secant.fromPair (p q : ℝ²) : Secant :=
  if p 0 = q 0 then .vertical (p 0)
  else let m := (q 1 - p 1) / (q 0 - p 0); .graph m (p 1 - m * p 0)

theorem fromPair_left (p q : ℝ²) :
    incident (.finite (p 0) (p 1)) (Secant.fromPair p q) := by
  unfold Secant.fromPair
  split
  · rfl
  · simp only [incident]
    ring

theorem fromPair_right (p q : ℝ²) :
    incident (.finite (q 0) (q 1)) (Secant.fromPair p q) := by
  unfold Secant.fromPair
  split <;> simp only [incident]
  · exact ‹p 0 = q 0›.symm
  · have hn : q 0 - p 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm ‹p 0 ≠ q 0›)
    field_simp [hn]
    ring

private theorem finite_finite_unique {u v u' v' : ℝ} {l l' : Secant}
    (h : Direction.finite u v ≠ Direction.finite u' v')
    (h1 : incident (.finite u v) l) (h2 : incident (.finite u' v') l)
    (h1' : incident (.finite u v) l') (h2' : incident (.finite u' v') l') : l = l' := by
  cases l with
  | vertical a =>
    cases l' with
    | vertical a' =>
        simp only [incident] at h1 h1'
        exact congrArg Secant.vertical (h1.symm.trans h1')
    | graph m b =>
        simp only [incident] at h1 h2 h1' h2'
        have hx := h1.trans h2.symm
        have hy : v = v' := by rw [h1', h2', hx]
        exact False.elim (h (by simp [hx, hy]))
  | graph m b =>
    cases l' with
    | vertical a =>
        simp only [incident] at h1 h2 h1' h2'
        have hx := h1'.trans h2'.symm
        have hy : v = v' := by rw [h1, h2, hx]
        exact False.elim (h (by simp [hx, hy]))
    | graph m' b' =>
        simp only [incident] at h1 h2 h1' h2'
        have hx : u ≠ u' := by
          intro hx
          have hy : v = v' := by rw [h1, h2, hx]
          exact h (by simp [hx, hy])
        have he : (m - m') * (u - u') = 0 := by
          linear_combination -h1 + h2 + h1' - h2'
        have hm : m = m' := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hx))
        rw [hm] at h1
        have hb : b = b' := add_left_cancel (h1.symm.trans h1')
        simp [hm, hb]

private theorem finite_infinite_unique {u v : ℝ} {s : Option ℝ} {l l' : Secant}
    (h1 : incident (.finite u v) l) (h2 : incident (.infinite s) l)
    (h1' : incident (.finite u v) l') (h2' : incident (.infinite s) l') : l = l' := by
  cases s with
  | none =>
    cases l with
    | graph _ _ => exact False.elim h2
    | vertical a =>
      cases l' with
      | graph _ _ => exact False.elim h2'
      | vertical a' =>
        exact congrArg Secant.vertical ((show u = a from h1).symm.trans h1')
  | some s =>
    cases l with
    | vertical _ => exact False.elim h2
    | graph m b =>
      cases l' with
      | vertical _ => exact False.elim h2'
      | graph m' b' =>
        simp only [incident] at h1 h2 h1' h2'
        have hm : m = m' := h2.symm.trans h2'
        rw [hm] at h1
        have hb : b = b' := add_left_cancel (h1.symm.trans h1')
        simp [hm, hb]

def Secant.infinitySlope : Secant → Option ℝ
  | .vertical _ => none
  | .graph m _ => some m

theorem incident_infinite_iff (s : Option ℝ) (l : Secant) :
    incident (.infinite s) l ↔ s = l.infinitySlope := by
  cases s <;> cases l <;> simp [incident, Secant.infinitySlope]

/-- Two distinct directions determine at most one secant of affine points. -/
theorem secant_unique {q q' : Direction} (hne : q ≠ q') {l l' : Secant}
    (h1 : incident q l) (h2 : incident q' l)
    (h1' : incident q l') (h2' : incident q' l') : l = l' := by
  cases q with
  | finite u v =>
    cases q' with
    | finite u' v' => exact finite_finite_unique hne h1 h2 h1' h2'
    | infinite s => exact finite_infinite_unique h1 h2 h1' h2'
  | infinite s =>
    cases q' with
    | finite u v => exact finite_infinite_unique h2 h1 h2' h1'
    | infinite s' =>
        have e := ((incident_infinite_iff s l).mp h1).trans ((incident_infinite_iff s' l).mp h2).symm
        exact False.elim (hne (congrArg Direction.infinite e))

def planePoint (u v : ℝ) : ℝ² := WithLp.toLp 2 ![u, v]

@[simp] theorem planePoint_zero (u v : ℝ) : planePoint u v 0 = u := rfl
@[simp] theorem planePoint_one (u v : ℝ) : planePoint u v 1 = v := rfl

private theorem point_ext {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  apply PiLp.ext
  intro i
  fin_cases i
  · exact h0
  · exact h1

noncomputable def Secant.toAffineLine : Secant → AffineSubspace ℝ ℝ²
  | .vertical a => line[ℝ, planePoint a 0, planePoint a 1]
  | .graph m b => line[ℝ, planePoint 0 b, planePoint 1 (m+b)]

private theorem linemap_coord (p q : ℝ²) (t : ℝ) (i : Fin 2) :
    AffineMap.lineMap p q t i = (1-t)*p i+t*q i := by
  rw [AffineMap.lineMap_apply_module]
  rfl

theorem mem_toAffineLine_iff (p : ℝ²) (l : Secant) :
    p ∈ l.toAffineLine ↔ incident (.finite (p 0) (p 1)) l := by
  cases l with
  | vertical a =>
      rw [Secant.toAffineLine, mem_affineSpan_pair_iff_exists_lineMap_eq]
      constructor
      · rintro ⟨t, rfl⟩
        simp only [incident, linemap_coord, planePoint_zero]
        ring
      · intro h
        change p 0 = a at h
        refine ⟨p 1, point_ext ?_ ?_⟩
        · simp only [linemap_coord, planePoint_zero, h]; ring
        · simp only [linemap_coord, planePoint_one]; ring
  | graph m b =>
      rw [Secant.toAffineLine, mem_affineSpan_pair_iff_exists_lineMap_eq]
      constructor
      · rintro ⟨t, rfl⟩
        simp only [incident, linemap_coord, planePoint_zero, planePoint_one]
        ring
      · intro h
        change p 1 = m * p 0 + b at h
        refine ⟨p 0, point_ext ?_ ?_⟩
        · simp only [linemap_coord, planePoint_zero]; ring
        · simp only [linemap_coord, planePoint_one, h]; ring

theorem Secant.isLine (l : Secant) : EuclideanGeometry.IsLine l.toAffineLine := by
  have line_isLine {p q : ℝ²} (hne : p ≠ q) : EuclideanGeometry.IsLine (line[ℝ, p,q]) := by
    unfold EuclideanGeometry.IsLine
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hne)
  cases l with
  | vertical a =>
      apply line_isLine
      intro h
      have e := congrArg (fun p : ℝ² => p 1) h
      norm_num at e
  | graph m b =>
      apply line_isLine
      intro h
      have e := congrArg (fun p : ℝ² => p 0) h
      norm_num at e

theorem secant_cap (S : Finset ℝ²) (hS : EuclideanGeometry.NonCollinearFor 5 (S : Set ℝ²))
    (l : Secant) :
    (S.filter fun (p : ℝ²) => incident (.finite (p 0) (p 1)) l).card ≤ 4 := by
  classical
  by_contra! h
  obtain ⟨A, hA, hcard⟩ := Finset.exists_subset_card_eq
    (show 5 ≤ (S.filter fun (p : ℝ²) => incident (.finite (p 0) (p 1)) l).card by omega)
  have hAS : (A : Set ℝ²) ⊆ S := fun a ha => (Finset.mem_filter.mp (hA ha)).1
  have hAL : (A : Set ℝ²) ⊆ l.toAffineLine := fun a ha =>
    (mem_toAffineLine_iff a l).mpr (Finset.mem_filter.mp (hA ha)).2
  apply hS A hAS A.finite_toSet (by simpa using hcard)
  rw [collinear_iff_finrank_le_one]
  have hdir : vectorSpan ℝ (A : Set ℝ²) ≤ l.toAffineLine.direction := by
    rw [← direction_affineSpan]
    exact AffineSubspace.direction_le ((affineSpan_le).mpr hAL)
  exact (Submodule.finrank_mono hdir).trans_eq (l.isLine)

end OMA.Erdos101Rich

open scoped EuclideanGeometry Classical

namespace OMA.Erdos101Rich

open Finset

def RichLineEstimate : Prop :=
  ∀ (Q : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)) (k : ℕ), 2 ≤ k →
    (∀ l ∈ L, EuclideanGeometry.IsLine l ∧ k ≤ ((Q : Set ℝ²) ∩ (l : Set ℝ²)).ncard) →
    k^3 * L.card ≤ 2304 * (Q.card^2 + k^2 * Q.card)

def Direction.isFinite : Direction → Prop
  | .finite _ _ => True
  | .infinite _ => False

def Secant.isGraph : Secant → Prop
  | .vertical _ => False
  | .graph _ _ => True

def Secant.dualPoint : Secant → ℝ²
  | .vertical _ => planePoint 0 0
  | .graph m b => planePoint m b

noncomputable def Direction.dualLine : Direction → AffineSubspace ℝ ℝ²
  | .finite u v => (Secant.graph (-u) v).toAffineLine
  | .infinite _ => ⊥

private theorem dualPoint_inj : ∀ {l l' : Secant}, l.isGraph → l'.isGraph →
    l.dualPoint = l'.dualPoint → l = l' := by
  intro l l' hl hl' e
  cases l with
  | vertical _ => exact False.elim hl
  | graph m b =>
    cases l' with
    | vertical _ => exact False.elim hl'
    | graph m' b' =>
      change planePoint m b = planePoint m' b' at e
      have h0 := congrArg (fun p : ℝ² => p 0) e
      have h1 := congrArg (fun p : ℝ² => p 1) e
      simp only [planePoint_zero] at h0
      simp only [planePoint_one] at h1
      simp [h0, h1]

private theorem dualLine_inj : ∀ {q q' : Direction}, q.isFinite → q'.isFinite →
    q.dualLine = q'.dualLine → q = q' := by
  intro q q' hq hq' e
  cases q with
  | infinite _ => exact False.elim hq
  | finite u v =>
    cases q' with
    | infinite _ => exact False.elim hq'
    | finite u' v' =>
      have hz : planePoint 0 v ∈ (Direction.finite u v).dualLine := by
        change planePoint 0 v ∈ (Secant.graph (-u) v).toAffineLine
        rw [mem_toAffineLine_iff, planePoint_zero, planePoint_one]
        simp [incident]
      have ho : planePoint 1 (-u+v) ∈ (Direction.finite u v).dualLine := by
        change planePoint 1 (-u+v) ∈ (Secant.graph (-u) v).toAffineLine
        rw [mem_toAffineLine_iff, planePoint_zero, planePoint_one]
        simp [incident]
      rw [e] at hz ho
      change planePoint 0 v ∈ (Secant.graph (-u') v').toAffineLine at hz
      change planePoint 1 (-u+v) ∈ (Secant.graph (-u') v').toAffineLine at ho
      simp only [mem_toAffineLine_iff, planePoint_zero, planePoint_one, incident, mul_zero,
        zero_add, mul_one] at hz ho
      have hu : u = u' := by linarith only [hz, ho]
      simp [hu, hz]

private theorem finite_rich (st : RichLineEstimate) (Q : Finset Direction) (L : Finset Secant)
    {k : ℕ} (hk : 3 ≤ k) (hr : ∀ q ∈ Q, k ≤ (L.filter (incident q)).card) :
    (k-1)^3 * (Q.filter Direction.isFinite).card ≤ 2304 * (L.card^2 + (k-1)^2 * L.card) := by
  classical
  let Qf := Q.filter Direction.isFinite
  let Lg := L.filter Secant.isGraph
  let V := Lg.image Secant.dualPoint
  let E := Qf.image Direction.dualLine
  have hEc : E.card = Qf.card := card_image_of_injOn (fun q hq q' hq' e =>
    dualLine_inj (mem_filter.mp hq).2 (mem_filter.mp hq').2 e)
  have hVc : V.card ≤ L.card := card_image_le.trans (card_le_card (filter_subset _ _))
  have help : ∀ l ∈ E, EuclideanGeometry.IsLine l ∧ k-1 ≤ ((V : Set ℝ²) ∩ (l : Set ℝ²)).ncard := by
    intro line hline
    rcases mem_image.mp hline with ⟨q,hq,rfl⟩
    obtain ⟨hqQ, hqf⟩ := mem_filter.mp hq
    cases q with
    | infinite _ => exact False.elim hqf
    | finite u v =>
      refine ⟨(Secant.graph (-u) v).isLine, ?_⟩
      let I := L.filter (incident (.finite u v))
      let G := I.filter Secant.isGraph
      let B := I.filter (fun l => ¬ l.isGraph)
      have hB : B.card ≤ 1 := by
        rw [card_le_one]
        intro l hl l' hl'
        obtain ⟨hlI, hn⟩ := mem_filter.mp hl
        obtain ⟨hlI', hn'⟩ := mem_filter.mp hl'
        have hi := (mem_filter.mp hlI).2
        have hi' := (mem_filter.mp hlI').2
        cases l with
        | graph _ _ => exact False.elim (hn trivial)
        | vertical a =>
          cases l' with
          | graph _ _ => exact False.elim (hn' trivial)
          | vertical a' => exact congrArg Secant.vertical (hi.symm.trans hi')
      have hsum : G.card + B.card = I.card := card_filter_add_card_filter_not _
      have hI : k ≤ I.card := hr (.finite u v) hqQ
      have hG : k-1 ≤ G.card := by omega
      have hgin : ∀ l ∈ G, l.dualPoint ∈ V.filter (fun w => w ∈ (Direction.finite u v).dualLine) := by
        intro l hl
        obtain ⟨hlI, hg⟩ := mem_filter.mp hl
        obtain ⟨hlL, hi⟩ := mem_filter.mp hlI
        refine mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mpr ⟨hlL, hg⟩), ?_⟩
        cases l with
        | vertical _ => exact False.elim hg
        | graph m b =>
          change planePoint m b ∈ (Secant.graph (-u) v).toAffineLine
          rw [mem_toAffineLine_iff, planePoint_zero, planePoint_one]
          simp only [incident] at hi ⊢
          linarith
      have hcard : G.card ≤ (V.filter fun w => w ∈ (Direction.finite u v).dualLine).card :=
        card_le_card_of_injOn _ hgin (fun l hl l' hl' e =>
          dualPoint_inj (mem_filter.mp hl).2 (mem_filter.mp hl').2 e)
      have hbound := hG.trans hcard
      have hset : (↑(V.filter fun w => w ∈ (Direction.finite u v).dualLine) : Set ℝ²) =
          (V : Set ℝ²) ∩ ((Direction.finite u v).dualLine : Set ℝ²) := by
        ext w
        simp
      rwa [← Set.ncard_coe_finset, hset] at hbound
  have hmain := st V E (k-1) (by omega) help
  rw [hEc] at hmain
  exact hmain.trans (Nat.mul_le_mul_left _ (Nat.add_le_add
    (Nat.pow_le_pow_left hVc _) (Nat.mul_le_mul_left _ hVc)))

private theorem infinite_rich (Q : Finset Direction) (L : Finset Secant) {k : ℕ}
    (hk : 0 < k) (hr : ∀ q ∈ Q, k ≤ (L.filter (incident q)).card) :
    k * (Q.filter (fun q => ¬ q.isFinite)).card ≤ L.card := by
  classical
  let I := Q.filter (fun q => ¬ q.isFinite)
  let f (l : Secant) := Direction.infinite l.infinitySlope
  have hI : ∀ q ∈ I, ∃ s : Option ℝ, q = Direction.infinite s := by
    intro q hq
    cases q with
    | finite _ _ => exact False.elim ((mem_filter.mp hq).2 trivial)
    | infinite s => exact ⟨s,rfl⟩
  have hF : ∀ q ∈ I, L.filter (incident q) = L.filter (fun l => f l = q) := by
    intro q hq
    obtain ⟨s,rfl⟩ := hI q hq
    ext l
    simp [incident_infinite_iff, f, eq_comm]
  have hsub : I ⊆ L.image f := by
    intro q hq
    have hpos := hk.trans_le (hr q (mem_filter.mp hq).1)
    rw [hF q hq] at hpos
    obtain ⟨l,hl⟩ := card_pos.mp hpos
    exact mem_image.mpr ⟨l,(mem_filter.mp hl).1,(mem_filter.mp hl).2⟩
  calc
    k * I.card = ∑ _q ∈ I, k := by simp [Nat.mul_comm]
    _ ≤ ∑ q ∈ I, (L.filter (fun l => f l = q)).card := by
      apply sum_le_sum
      intro q hq
      rw [← hF q hq]
      exact hr q (mem_filter.mp hq).1
    _ ≤ ∑ q ∈ L.image f, (L.filter (fun l => f l = q)).card :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    _ = L.card := (card_eq_sum_card_image f L).symm

/-- In the projective plane, finitely many secants support few rich directions.
The finite part uses affine duality, while directions at infinity have disjoint parallel classes. -/
theorem rich_directions (st : RichLineEstimate) (Q : Finset Direction) (L : Finset Secant)
    {k : ℕ} (hk : 3 ≤ k) (hr : ∀ q ∈ Q, k ≤ (L.filter (incident q)).card) :
    (k-1)^3 * Q.card ≤ 2305 * (L.card^2 + (k-1)^2 * L.card) := by
  have hf := finite_rich st Q L hk hr
  have hi := infinite_rich Q L (by omega : 0 < k) hr
  set t := k-1
  have hti : t^3 * (Q.filter fun q => ¬ q.isFinite).card ≤ t^2 * L.card := by
    rw [pow_succ, mul_assoc]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ (Nat.sub_le k 1)).trans hi)
  have hsplit := card_filter_add_card_filter_not Direction.isFinite (s := Q)
  rw [← hsplit, Nat.mul_add]
  omega

/-- Quadratically many secants support only linearly many directions of linear richness. -/
theorem rich_directions_linear (st : RichLineEstimate) (Q : Finset Direction) (L : Finset Secant)
    {α n : ℝ} (ha : 0 < α) (hn : 6 ≤ α*n) (hL : (L.card : ℝ) ≤ n^2)
    (hr : ∀ q ∈ Q, α*n ≤ ((L.filter (incident q)).card : ℝ)) :
    (Q.card : ℝ) ≤ (18440 * (1 + α^2) / α^3) * n := by
  have hnpos : 0 < n := by
    by_contra! h
    linarith only [hn, mul_nonpos_of_nonneg_of_nonpos ha.le h]
  have han : 0 ≤ α*n := by positivity
  let k := ⌊α*n⌋₊
  have hlo := Nat.lt_floor_add_one (α*n)
  have hhi := Nat.floor_le han
  change α*n < (k : ℝ) + 1 at hlo
  change (k : ℝ) ≤ α*n at hhi
  have hkR : (3 : ℝ) ≤ k := by linarith
  have hk : 3 ≤ k := by exact_mod_cast hkR
  have hrNat : ∀ q ∈ Q, k ≤ (L.filter (incident q)).card :=
    fun q hq => Nat.floor_le_of_le (hr q hq)
  have h0 := rich_directions st Q L hk hrNat
  let t := k-1
  have ht : (t : ℝ) = (k : ℝ)-1 := by
    change ((k-1 : ℕ) : ℝ) = (k : ℝ)-1
    rw [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
  have htlo : α*n/2 ≤ (t : ℝ) := by linarith
  have hthi : (t : ℝ) ≤ α*n := by linarith
  have hreal : (t : ℝ)^3 * (Q.card : ℝ) ≤
      2305 * ((L.card : ℝ)^2 + (t : ℝ)^2 * (L.card : ℝ)) := by exact_mod_cast h0
  have hright : 2305 * ((L.card : ℝ)^2 + (t : ℝ)^2 * (L.card : ℝ)) ≤
      2305 * (1 + α^2) * n^4 := calc
    _ ≤ 2305 * ((n^2)^2 + (α*n)^2 * n^2) := by
      gcongr
    _ = _ := by ring
  have hleft : (α*n/2)^3 * (Q.card : ℝ) ≤ (t : ℝ)^3 * (Q.card : ℝ) := by
    gcongr
  have hpre : (Q.card : ℝ) ≤ (2305 * (1 + α^2) * n^4) / (α*n/2)^3 := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact hleft.trans (hreal.trans hright)
  convert hpre using 1
  field_simp [ha.ne', hnpos.ne']
  ring


end OMA.Erdos101Rich

open OMA.Erdos101Rich
namespace OMA.Erdos101Gain
noncomputable section
abbrev Pt := EuclideanSpace ℝ (Fin 2)
abbrev HVec := ℝ × ℝ × ℝ
def hom (p : Pt) (a : ℝ) : HVec := (a,a*p 0,a*p 1)
noncomputable def direction (v : HVec) : Direction :=
  if v.1=0 then if v.2.1=0 then .infinite none else .infinite (some (v.2.2/v.2.1))
  else .finite (v.2.1/v.1) (v.2.2/v.1)
noncomputable def pivot (v : HVec) : ℝ :=
  if v.1=0 then if v.2.1=0 then v.2.2 else v.2.1 else v.1
def representative : Direction → HVec
  | .finite u v => (1,u,v)
  | .infinite (some t) => (0,1,t)
  | .infinite none => (0,0,1)

theorem reconstruct (u : HVec) : pivot u • representative (direction u) = u := by
  obtain ⟨a,b,c⟩ := u
  by_cases ha : a=0
  · subst a
    by_cases hb : b=0
    · subst b; simp [pivot,direction,representative,Prod.smul_mk]
    · simp [pivot,direction,representative,hb,Prod.smul_mk]
      exact mul_div_cancel₀ c hb
  · simp [pivot,direction,representative,ha,Prod.smul_mk]
    exact ⟨mul_div_cancel₀ b ha, mul_div_cancel₀ c ha⟩

theorem pivot_ne {u : HVec} (hu : u ≠ 0) : pivot u ≠ 0 := by
  intro he
  apply hu
  rw [← reconstruct u, he, zero_smul]

theorem proportional {u v : HVec} (hv : v ≠ 0) (he : direction u=direction v) :
    ∃ t : ℝ, u=t • v := by
  refine ⟨pivot u / pivot v,?_⟩
  calc u = pivot u • representative (direction u) := (reconstruct _).symm
       _ = pivot u • representative (direction v) := by rw [he]
       _ = (pivot u / pivot v * pivot v) • representative (direction v) := by
         rw [div_mul_cancel₀ _ (pivot_ne hv)]
       _ = (pivot u / pivot v) • v := by rw [←smul_smul, reconstruct]

theorem coords_eq {y z : Pt} (hx : y 0=z 0) (hy : y 1=z 1) : y=z := by
  ext i
  fin_cases i <;> assumption

theorem hom_injective {y z : Pt} {a b : ℝ} (ha : a≠0) (he : hom y a=hom z b) : y=z := by
  obtain hab : a=b := congrArg Prod.fst he
  subst b
  have hx : a*y 0=a*z 0 := congrArg (fun v : HVec => v.2.1) he
  have hy : a*y 1=a*z 1 := congrArg (fun v : HVec => v.2.2) he
  exact coords_eq (mul_left_cancel₀ ha hx) (mul_left_cancel₀ ha hy)

theorem hom_sub_ne {y z : Pt} {a b : ℝ} (hb : b ≠ 0) (hne : z≠y) :
    hom z b-hom y a ≠ 0 := fun eq => hne (hom_injective hb (sub_eq_zero.mp eq))

theorem edge_lift {x y z : Pt} {hx hz a b : ℝˣ}
    (hh : hx=hz*a) (hs : (a:ℝ)+(b:ℝ)=1)
    (hzv : z=(a:ℝ) • x+(b:ℝ) • y) :
    hom z hz - hom x hx = hom y (hz*b : ℝˣ) := by
  subst hx
  have hc (i : Fin 2) : z i = (a:ℝ)*x i+(b:ℝ)*y i := by
    simpa using congrArg (fun p : Pt => p i) hzv
  apply Prod.ext
  · change (hz:ℝ) - (↑(hz*a:ℝˣ):ℝ) = (↑(hz*b:ℝˣ):ℝ)
    push_cast
    linear_combination - (hz:ℝ)*hs
  · apply Prod.ext
    · change (hz:ℝ)*z 0 - (↑(hz*a:ℝˣ):ℝ)*x 0 = (↑(hz*b:ℝˣ):ℝ)*y 0
      push_cast
      rw [hc]
      ring
    · change (hz:ℝ)*z 1 - (↑(hz*a:ℝˣ):ℝ)*x 1 = (↑(hz*b:ℝˣ):ℝ)*y 1
      push_cast
      rw [hc]
      ring

theorem sub_edges {x z₁ z₂ u v : HVec} (ha : z₁-x=u) (hb : z₂-x=v) :
    z₂-z₁=v-u := by rw [←ha,←hb]; abel

theorem signature_cross {y z : Pt} (hne : y≠z) {a b c d : ℝ}
    (hd : d≠0)
    (he : direction (hom z b-hom y a)=direction (hom z d-hom y c)) :
    a*d=c*b := by
  obtain ⟨t,ht⟩ := proportional (hom_sub_ne hd hne.symm) he
  have hh : b-a=t*(d-c) := congrArg Prod.fst ht
  have hc (i : Fin 2) : b*z i-a*y i=t*(d*z i-c*y i) := by
    fin_cases i
    · exact congrArg (fun v : HVec => v.2.1) ht
    · exact congrArg (fun v : HVec => v.2.2) ht
  have hsep : ∃ i, y i≠z i := by
    by_contra! h
    exact hne (coords_eq (h 0) (h 1))
  obtain ⟨i,hi⟩ := hsep
  have hz : (a-t*c)*(z i-y i)=0 := by linear_combination hc i - z i*hh
  have ha := (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hi.symm)
  have ha' : a=t*c := sub_eq_zero.mp ha
  have hb' : b=t*d := by nlinarith
  rw [ha',hb']
  ring

theorem gains_cross {a b a' b' c d c' d' h k : ℝˣ}
    (ha : c=h*a) (hb : d=h*b) (ha' : c'=k*a') (hb' : d'=k*b')
    (he : (c:ℝ)*(d':ℝ)=(c':ℝ)*(d:ℝ)) : a*b'=a'*b := by
  subst c; subst d; subst c'; subst d'
  apply Units.ext
  push_cast at he ⊢
  have hcancel : (h:ℝ)*(k:ℝ)≠0 := mul_ne_zero h.ne_zero k.ne_zero
  apply mul_left_cancel₀ hcancel
  linear_combination he

end
end OMA.Erdos101Gain
namespace OMA.Erdos101Gain
noncomputable section
open OMA.Erdos101Rich

theorem incident_graph {v : HVec} (hv : v ≠ 0) {m b : ℝ}
    (h : v.2.2=m*v.2.1+b*v.1) : incident (direction v) (.graph m b) := by
  obtain ⟨a,x,y⟩ := v
  change y=m*x+b*a at h
  by_cases ha : a=0
  · subst a
    have hx : x≠0 := by
      rintro rfl
      simp at h
      subst y
      exact hv rfl
    simpa [direction,incident,hx,div_eq_iff hx] using h
  · simp only [direction,ha,if_false,incident]
    field_simp [ha]
    linarith

theorem incident_vertical {v : HVec} {b : ℝ}
    (h : v.2.1=b*v.1) : incident (direction v) (.vertical b) := by
  obtain ⟨a,x,y⟩ := v
  change x=b*a at h
  by_cases ha : a=0
  · subst a
    simp at h
    subst x
    simp [direction,incident]
  · simpa [direction,ha,incident,div_eq_iff ha] using h

theorem wedge_incident {y z : Pt} (hne : y≠z) {a b : ℝ} (hb : b≠0) :
    incident (direction (hom z b-hom y a)) (.fromPair y z) := by
  by_cases h : y 0=z 0
  · rw [Secant.fromPair,if_pos h]
    apply incident_vertical
    change b*z 0-a*y 0=y 0*(b-a)
    rw [h]; ring
  · rw [Secant.fromPair,if_neg h]
    apply incident_graph (hom_sub_ne hb hne.symm)
    let m := (z 1-y 1)/(z 0-y 0)
    change b*z 1-a*y 1=m*(b*z 0-a*y 0)+(y 1-m*y 0)*(b-a)
    have hd : z 0-y 0≠0 := sub_ne_zero.mpr (Ne.symm h)
    have hm : m*(z 0-y 0)=z 1-y 1 := div_mul_cancel₀ _ hd
    linear_combination - b*hm

theorem wedge_ne_left {y z : Pt} (hne : y≠z) {a b : ℝ} (hb : b≠0) :
    direction (hom z b-hom y a) ≠ .finite (y 0) (y 1) := by
  intro he
  let v := hom z b-hom y a
  let t := pivot v
  have hh : t • representative (.finite (y 0) (y 1))=v := by
    change pivot _ • representative _ = _
    rw [←he]
    exact reconstruct _
  have h0 : t*1=b-a := congrArg Prod.fst hh
  have h1 : t*y 0=b*z 0-a*y 0 := congrArg (fun r : HVec => r.2.1) hh
  have h2 : t*y 1=b*z 1-a*y 1 := congrArg (fun r : HVec => r.2.2) hh
  apply hne
  apply coords_eq
  · apply mul_left_cancel₀ hb
    linear_combination h1 - y 0*h0
  · apply mul_left_cancel₀ hb
    linear_combination h2 - y 1*h0

end
end OMA.Erdos101Gain

namespace OMA.Erdos101Gain
noncomputable section
theorem edge_coefficient {hx hz a b : ℝˣ} (ha : hx=hz*a) : hz*b=hx*(b/a) := by
  rw [ha]
  simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]

theorem gain_eq_of_direction {y z : Pt} (hne : y≠z)
    {h k a b a' b' c d c' d' : ℝˣ}
    (ha : c=h*a) (hb : d=h*b) (ha' : c'=k*a') (hb' : d'=k*b')
    (he : direction (hom z d-hom y c)=direction (hom z d'-hom y c')) :
    a*b'=a'*b := gains_cross ha hb ha' hb' (signature_cross hne d'.ne_zero he)
end
end OMA.Erdos101Gain

namespace OMA.Erdos101Gain
open OMA.Erdos101Rich

theorem wedge_chart {y z : Pt} (hne : y ≠ z)
    {x z₁ z₂ : HVec} {a b : ℝˣ}
    (h₁ : z₁ - x = hom y a) (h₂ : z₂ - x = hom z b) :
    incident (direction (z₂-z₁)) (.fromPair y z) ∧
    direction (z₂-z₁) ≠ .finite (y 0) (y 1) := by
  rw [sub_edges h₁ h₂]
  exact ⟨wedge_incident hne b.ne_zero, wedge_ne_left hne b.ne_zero⟩

theorem rectangle_of_edges {y z : Pt} (hne : y ≠ z)
    {x x' z₁ z₂ z₁' z₂' : HVec} {h k a b a' b' : ℝˣ}
    (h₁ : z₁-x = hom y (h*a : ℝˣ)) (h₂ : z₂-x = hom z (h*b : ℝˣ))
    (h₁' : z₁'-x' = hom y (k*a' : ℝˣ)) (h₂' : z₂'-x' = hom z (k*b' : ℝˣ))
    (he : direction (z₂-z₁)=direction (z₂'-z₁')) : a*b'=a'*b := by
  rw [sub_edges h₁ h₂, sub_edges h₁' h₂'] at he
  exact gain_eq_of_direction hne rfl rfl rfl rfl he

end OMA.Erdos101Gain

namespace OMA.Erdos101Gain
open SimpleGraph.TripartiteFromTriangles
noncomputable section

def matrixGain {S : Finset OMA.Erdos101Gain.Pt} (T : Finset (S×S×S)) (a b : (S×S×S)→ℝˣ)
    (x y : OMA.Erdos101Gain.Pt) : ℝˣ := by
  classical
  exact if h : ∃ e ∈ T, (e.1:OMA.Erdos101Gain.Pt)=x ∧ (e.2.1:OMA.Erdos101Gain.Pt)=y then b h.choose / a h.choose else 1

theorem matrixGain_on {S : Finset OMA.Erdos101Gain.Pt} (T : Finset (S×S×S)) (a b : (S×S×S)→ℝˣ)
    (hd : ExplicitDisjoint T) {e : S×S×S} (he : e∈T) :
    matrixGain T a b e.1 e.2.1=b e/a e := by
  classical
  have ex : ∃ f ∈ T, (f.1:OMA.Erdos101Gain.Pt)=(e.1:OMA.Erdos101Gain.Pt) ∧ (f.2.1:OMA.Erdos101Gain.Pt)=(e.2.1:OMA.Erdos101Gain.Pt) := ⟨e,he,rfl,rfl⟩
  rw [matrixGain,dif_pos ex]
  have fe := ex.choose_spec
  have fst : ex.choose.1=e.1 := Subtype.ext fe.2.1
  have snd : ex.choose.2.1=e.2.1 := Subtype.ext fe.2.2
  have hf : (e.1,e.2.1,ex.choose.2.2) ∈ T := by
    have hs : ex.choose=(e.1,e.2.1,ex.choose.2.2) := Prod.ext fst (Prod.ext snd rfl)
    exact (congrArg (fun t => t ∈ T) hs).mp fe.1
  have third : ex.choose.2.2=e.2.2 := hd.inj₂ hf he
  have hh : ex.choose=e := Prod.ext fst (Prod.ext snd third)
  rw [hh]

end
end OMA.Erdos101Gain

namespace OMA.Erdos101Gain
open SimpleGraph.TripartiteFromTriangles

theorem marked_edge_lift {S : Finset Pt} (T : Finset (S×S×S)) (a b : (S×S×S)→ℝˣ)
    (hd : ExplicitDisjoint T) (h : Pt → ℝˣ)
    {e : S×S×S} (he : e ∈ T)
    (hp : h e.1 = h e.2.2 * a e)
    (hs : (a e:ℝ)+(b e:ℝ)=1)
    (hz : (e.2.2:Pt)=(a e:ℝ) • (e.1:Pt)+(b e:ℝ) • (e.2.1:Pt)) :
    hom e.2.2 (h e.2.2) - hom e.1 (h e.1) =
      hom e.2.1 (h e.1 * matrixGain T a b e.1 e.2.1 : ℝˣ) := by
  rw [matrixGain_on T a b hd he, ←edge_coefficient hp]
  exact edge_lift hp hs hz

end OMA.Erdos101Gain

namespace OMA.Erdos101Marked

open Finset SimpleGraph.TripartiteFromTriangles

noncomputable section
variable {V : Type*} [DecidableEq V]

def graph (T : Finset (V × V × V)) : Finset (V × V) :=
  T.image fun e => (e.1,e.2.2)

theorem mem_graph {T : Finset (V × V × V)} {x z : V} :
    (x,z) ∈ graph T ↔ ∃ y, (x,y,z) ∈ T := by
  constructor
  · intro h
    obtain ⟨⟨x',y,z'⟩,he,hxz⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hxz
    exact ⟨y,he⟩
  · rintro ⟨y,hy⟩
    exact mem_image.mpr ⟨(x,y,z),hy,rfl⟩

theorem projection_injective (T : Finset (V × V × V)) (hd : ExplicitDisjoint T) :
    Set.InjOn (fun e : V × V × V => (e.1,e.2.2)) (T : Set _) := by
  rintro ⟨x,y,z⟩ he ⟨x',y',z'⟩ he' h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  have hy := hd.inj₁ he he'
  exact Prod.ext rfl (Prod.ext hy rfl)

theorem card_graph (T : Finset (V × V × V)) (hd : ExplicitDisjoint T) :
    (graph T).card = T.card :=
  card_image_of_injOn (projection_injective T hd)

variable [Inhabited V]

def middle (T : Finset (V × V × V)) (x z : V) : V := by
  classical
  exact if h : ∃ y, (x,y,z) ∈ T then h.choose else default

def triangle (T : Finset (V × V × V)) (p : V × V) : V × V × V :=
  (p.1,middle T p.1 p.2,p.2)

theorem middle_mem (T : Finset (V × V × V)) {x z : V} (h : (x,z) ∈ graph T) :
    (x,middle T x z,z) ∈ T := by
  have ex := mem_graph.mp h
  simpa only [middle,dif_pos ex] using ex.choose_spec

theorem triangle_mem (T : Finset (V × V × V)) {p : V × V} (h : p ∈ graph T) :
    triangle T p ∈ T := middle_mem T h

theorem middle_on (T : Finset (V × V × V)) (hd : ExplicitDisjoint T)
    {e : V × V × V} (he : e ∈ T) : middle T e.1 e.2.2 = e.2.1 := by
  exact hd.inj₁ (middle_mem T (mem_image_of_mem _ he)) he

theorem triangle_on (T : Finset (V × V × V)) (hd : ExplicitDisjoint T)
    {e : V × V × V} (he : e ∈ T) : triangle T (e.1,e.2.2) = e := by
  exact Prod.ext rfl (Prod.ext (middle_on T hd he) rfl)

theorem middle_row_injective (T : Finset (V × V × V)) (hd : ExplicitDisjoint T)
    (x z z' : V) (hz : (x,z) ∈ graph T) (hz' : (x,z') ∈ graph T)
    (h : middle T x z = middle T x z') : z = z' := by
  have e := middle_mem T hz
  have e' := middle_mem T hz'
  rw [←h] at e'
  exact hd.inj₂ e e'

theorem middle_column_injective (T : Finset (V × V × V)) (hd : ExplicitDisjoint T)
    (z x x' : V) (hx : (x,z) ∈ graph T) (hx' : (x',z) ∈ graph T)
    (h : middle T x z = middle T x' z) : x = x' := by
  have e := middle_mem T hx
  have e' := middle_mem T hx'
  rw [←h] at e'
  exact hd.inj₀ e e'

theorem triangle_injective (T : Finset (V × V × V)) : Function.Injective (triangle T) := by
  intro p q h
  exact Prod.ext (congrArg (fun e : V × V × V => e.1) h)
    (congrArg (fun e : V × V × V => e.2.2) h)

theorem triangle_image_card (T : Finset (V × V × V)) (A : Finset (V × V)) :
    (A.image (triangle T)).card = A.card :=
  card_image_of_injective A (triangle_injective T)

theorem triangle_image_subset (T : Finset (V × V × V)) {A : Finset (V × V)}
    (hA : A ⊆ graph T) : A.image (triangle T) ⊆ T := by
  intro e he
  obtain ⟨p,hp,rfl⟩ := mem_image.mp he
  exact triangle_mem T (hA hp)

end
end OMA.Erdos101Marked

open Finset
open scoped BigOperators

namespace OMA.Erdos101WedgeCounting

section Collisions

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

def collisions (W : Finset α) (f : α → β) : Finset (α × α) :=
  W.offDiag.filter fun p => f p.1 = f p.2

omit [DecidableEq α] in
theorem mem_collisions {W : Finset α} {f : α → β} {p : α × α} :
    p ∈ collisions W f ↔ p.1 ∈ W ∧ p.2 ∈ W ∧ p.1 ≠ p.2 ∧ f p.1 = f p.2 := by
  simp [collisions, and_assoc]

omit [DecidableEq α] in
theorem collision_square_le (W : Finset α) (f : α → β) :
    (W.card : ℝ)^2 ≤ ((W.image f).card : ℝ) *
      (((collisions W f).card : ℝ) + W.card) := by
  let I := W.image f
  let F (b : β) := W.filter fun w => f w = b
  have hW : W.card = ∑ b ∈ I, (F b).card :=
    card_eq_sum_card_fiberwise fun _ hw => mem_image_of_mem f hw
  have hC : (collisions W f).card = ∑ b ∈ I, (F b).offDiag.card := by
    have hmaps (p : α × α) (hp : p ∈ collisions W f) : f p.1 ∈ I :=
      mem_image_of_mem f (mem_collisions.mp hp).1
    rw [card_eq_sum_card_fiberwise hmaps]
    apply sum_congr rfl
    intro b hb
    congr 1
    ext p
    simp only [mem_filter, mem_collisions, mem_offDiag, F, and_assoc]
    constructor
    · rintro ⟨h₁,h₂,hne,he,hb⟩
      exact ⟨h₁,hb,h₂,he.symm.trans hb,hne⟩
    · rintro ⟨h₁,hb,h₂,hb',hne⟩
      exact ⟨h₁,h₂,hne,hb.trans hb'.symm,hb⟩
  have hsum : (∑ b ∈ I, (F b).card * (F b).card) =
      (collisions W f).card + W.card := by
    rw [hC, hW, ← sum_add_distrib]
    apply sum_congr rfl
    intro b hb
    rw [offDiag_card, Nat.sub_add_cancel (Nat.le_mul_self _)]
  have hW' : (W.card : ℝ) = ∑ b ∈ I, ((F b).card : ℝ) := by exact_mod_cast hW
  have hsum' : (∑ b ∈ I, ((F b).card : ℝ)^2) =
      ((collisions W f).card : ℝ) + W.card := by
    simp only [pow_two]
    exact_mod_cast hsum
  have h := sum_mul_sq_le_sq_mul_sq I (fun _ : β => (1 : ℝ))
    (fun b => ((F b).card : ℝ))
  simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, ← hW', hsum'] using h

end Collisions

section Wedges

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def commonRows (G : Finset (V × V)) (z₁ z₂ : V) : Finset V :=
  univ.filter fun x => (x,z₁) ∈ G ∧ (x,z₂) ∈ G

noncomputable def popularPairs (G : Finset (V × V)) (t : ℝ) : Finset (V × V) := by
  classical
  exact univ.filter fun p => p.1 ≠ p.2 ∧ t ≤ ((commonRows G p.1 p.2).card : ℝ)

noncomputable def allWedges (G : Finset (V × V)) : Finset (V × V × V) :=
  univ.filter fun w => (w.1,w.2.1) ∈ G ∧ (w.1,w.2.2) ∈ G ∧ w.2.1 ≠ w.2.2

noncomputable def wedges (G : Finset (V × V)) (t : ℝ) : Finset (V × V × V) :=
  (allWedges G).filter fun w => w.2 ∈ popularPairs G t

theorem mem_commonRows {G : Finset (V × V)} {x z₁ z₂ : V} :
    x ∈ commonRows G z₁ z₂ ↔ (x,z₁) ∈ G ∧ (x,z₂) ∈ G := by
  simp [commonRows]

theorem mem_popularPairs {G : Finset (V × V)} {t : ℝ} {p : V × V} :
    p ∈ popularPairs G t ↔ p.1 ≠ p.2 ∧ t ≤ ((commonRows G p.1 p.2).card : ℝ) := by
  classical
  simp [popularPairs]

theorem mem_allWedges {G : Finset (V × V)} {w : V × V × V} :
    w ∈ allWedges G ↔ (w.1,w.2.1) ∈ G ∧ (w.1,w.2.2) ∈ G ∧ w.2.1 ≠ w.2.2 := by
  simp [allWedges]

theorem mem_wedges {G : Finset (V × V)} {t : ℝ} {w : V × V × V} :
    w ∈ wedges G t ↔ (w.1,w.2.1) ∈ G ∧ (w.1,w.2.2) ∈ G ∧
      w.2 ∈ popularPairs G t := by
  simp only [wedges, mem_filter, mem_allWedges]
  constructor
  · rintro ⟨⟨h₁,h₂,_⟩,hp⟩
    exact ⟨h₁,h₂,hp⟩
  · rintro ⟨h₁,h₂,hp⟩
    exact ⟨⟨h₁,h₂,(mem_popularPairs.mp hp).1⟩,hp⟩

theorem all_wedges_square_le (G : Finset (V × V)) :
    (G.card : ℝ)^2 ≤ (Fintype.card V : ℝ) *
      (((allWedges G).card : ℝ) + G.card) := by
  have h := collision_square_le G Prod.fst
  have hi : (G.image Prod.fst).card ≤ Fintype.card V := card_le_univ _
  have hW : (collisions G Prod.fst).card ≤ (allWedges G).card := by
    apply card_le_card_of_injOn (fun p : (V × V) × (V × V) => (p.1.1,p.1.2,p.2.2))
    · intro p hp
      obtain ⟨hp₁,hp₂,hne,hx⟩ := mem_collisions.mp hp
      apply mem_allWedges.mpr
      refine ⟨hp₁, ?_, ?_⟩
      · simpa only [hx] using hp₂
      · intro he
        exact hne (Prod.ext hx he)
    · intro p hp q hq he
      obtain ⟨_,_,_,hx₁⟩ := mem_collisions.mp hp
      obtain ⟨_,_,_,hx₂⟩ := mem_collisions.mp hq
      change (p.1.1,p.1.2,p.2.2) = (q.1.1,q.1.2,q.2.2) at he
      have hx := congrArg (fun w : V × V × V => w.1) he
      exact Prod.ext (Prod.ext hx (congrArg (fun w : V × V × V => w.2.1) he))
        (Prod.ext (hx₁.symm.trans (hx.trans hx₂))
          (congrArg (fun w : V × V × V => w.2.2) he))
  exact h.trans (mul_le_mul (by exact_mod_cast hi) (by exact_mod_cast Nat.add_le_add_right hW G.card)
    (by positivity) (by positivity))

theorem discard_small (G : Finset (V × V)) {t : ℝ} (ht : 0 ≤ t) :
    ((allWedges G).card : ℝ) ≤ ((wedges G t).card : ℝ) + t * (Fintype.card V : ℝ)^2 := by
  classical
  let bad := (allWedges G).filter fun w => w.2 ∉ popularPairs G t
  have hpartition : (wedges G t).card + bad.card = (allWedges G).card :=
    card_filter_add_card_filter_not (s := allWedges G) (fun w : V × V × V => w.2 ∈ popularPairs G t)
  have hcount : bad.card = ∑ p ∈ (univ : Finset (V × V)),
      (bad.filter fun w => w.2 = p).card :=
    card_eq_sum_card_fiberwise fun _ _ => mem_univ _
  have hfiber (p : V × V) : ((bad.filter fun w => w.2 = p).card : ℝ) ≤ t := by
    let F := bad.filter fun w => w.2 = p
    rcases F.eq_empty_or_nonempty with hz | ⟨w,hw⟩
    · change (F.card : ℝ) ≤ t
      rw [hz, card_empty, Nat.cast_zero]
      exact ht
    · have hw' : w ∈ allWedges G ∧ w.2 ∉ popularPairs G t ∧ w.2 = p := by
        simpa only [F, bad, mem_filter, and_assoc] using hw
      have hpne : p.1 ≠ p.2 := hw'.2.2 ▸ (mem_allWedges.mp hw'.1).2.2
      have ht' : ((commonRows G p.1 p.2).card : ℝ) ≤ t := by
        apply le_of_lt
        apply lt_of_not_ge
        intro hge
        exact hw'.2.1 (hw'.2.2.symm ▸ mem_popularPairs.mpr ⟨hpne,hge⟩)
      have hbound : F.card ≤ (commonRows G p.1 p.2).card := by
        apply card_le_card_of_injOn Prod.fst
        · intro u hu
          change u ∈ F at hu
          have hu' : u ∈ allWedges G ∧ u.2 ∉ popularPairs G t ∧ u.2 = p := by
            simpa only [F, bad, mem_filter, and_assoc] using hu
          have hu'' := mem_allWedges.mp hu'.1
          apply mem_commonRows.mpr
          exact hu'.2.2 ▸ ⟨hu''.1,hu''.2.1⟩
        · intro u hu v hv eq
          exact Prod.ext eq ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
      exact (show (F.card : ℝ) ≤ ((commonRows G p.1 p.2).card : ℝ) by exact_mod_cast hbound).trans ht'
  have hb : (bad.card : ℝ) ≤ t * (Fintype.card V : ℝ)^2 := by
    have hcast : (bad.card : ℝ) = ∑ p ∈ (univ : Finset (V × V)),
        ((bad.filter fun w => w.2 = p).card : ℝ) := by exact_mod_cast hcount
    rw [hcast]
    calc
      _ ≤ ∑ _p ∈ (univ : Finset (V × V)), t := sum_le_sum fun p _ => hfiber p
      _ = _ := by simp [Fintype.card_prod, pow_two, mul_comm]
  have hpart : ((wedges G t).card : ℝ) + bad.card = (allWedges G).card := by exact_mod_cast hpartition
  linarith

theorem many_wedges (G : Finset (V × V)) {ρ : ℝ} (hρ : 0 < ρ)
    (hsize : 2 ≤ ρ^2 * (Fintype.card V : ℝ))
    (hG : ρ * (Fintype.card V : ℝ)^2 ≤ G.card) :
    ρ^2 / 4 * (Fintype.card V : ℝ)^3 ≤
      (wedges G (ρ^2 / 4 * (Fintype.card V : ℝ))).card := by
  let n : ℝ := Fintype.card V
  change 2 ≤ ρ^2 * n at hsize
  change ρ * n^2 ≤ G.card at hG
  change ρ^2 / 4 * n^3 ≤ (wedges G (ρ^2 / 4 * n)).card
  have hn0 : 0 ≤ n := by positivity
  have hn : 0 < n := by
    by_contra! nh
    have nz : n = 0 := le_antisymm nh hn0
    rw [nz, mul_zero] at hsize
    norm_num at hsize
  have h0 := all_wedges_square_le G
  change (G.card : ℝ)^2 ≤ n * (((allWedges G).card : ℝ) + G.card) at h0
  have h1 : ρ^2 * n^3 ≤ ((allWedges G).card : ℝ) + G.card := by
    apply le_of_mul_le_mul_left _ hn
    calc
      n * (ρ^2*n^3) = (ρ*n^2)^2 := by ring
      _ ≤ (G.card : ℝ)^2 := pow_le_pow_left₀ (by positivity) hG _
      _ ≤ _ := h0
  have h2 : (G.card : ℝ) ≤ n^2 := by
    change (G.card : ℝ) ≤ (Fintype.card V : ℝ)^2
    exact_mod_cast (show G.card ≤ Fintype.card V ^ 2 by
      simpa [Fintype.card_prod, pow_two] using card_le_univ G)
  have h3 := discard_small G (t := ρ^2/4*n) (by positivity)
  change ((allWedges G).card : ℝ) ≤ ((wedges G (ρ^2/4*n)).card : ℝ) +
    (ρ^2/4*n)*n^2 at h3
  have h4 := mul_le_mul_of_nonneg_right hsize (sq_nonneg n)
  nlinarith only [h1,h2,h3,h4]

theorem wedge_card_le (G : Finset (V × V)) (t : ℝ) :
    (wedges G t).card ≤ Fintype.card V ^ 3 := by
  simpa [Fintype.card_prod, pow_succ, mul_assoc] using card_le_univ (wedges G t)

end Wedges


section Signatures

variable {V Q : Type*} [Fintype V] [DecidableEq V] [DecidableEq Q]

noncomputable def popularDirections (G : Finset (V × V)) (t : ℝ) (dir : V → V → Q) : Finset Q :=
  (popularPairs G t).image fun p => dir p.1 p.2

def signature (column : V → V → V) (dir : V → V → Q) (w : V × V × V) : Q × V × V :=
  (dir w.2.1 w.2.2, column w.1 w.2.1, column w.1 w.2.2)

def lastColumns (W : Finset (V × V × V)) (column : V → V → V)
    (dir : V → V → Q) (q : Q) (y : V) : Finset V :=
  (((W.image (signature column dir)).filter fun s => (s.1,s.2.1) = (q,y)).image
    fun s => s.2.2)

omit [Fintype V] in
theorem mem_lastColumns {W : Finset (V × V × V)} {column : V → V → V}
    {dir : V → V → Q} {q : Q} {y₁ y₂ : V} :
    y₂ ∈ lastColumns W column dir q y₁ ↔
      ∃ w ∈ W, dir w.2.1 w.2.2 = q ∧ column w.1 w.2.1 = y₁ ∧ column w.1 w.2.2 = y₂ := by
  unfold lastColumns
  constructor
  · intro h
    obtain ⟨s,hs,he⟩ := mem_image.mp h
    obtain ⟨hmem,hqy⟩ := mem_filter.mp hs
    obtain ⟨w,hw,hws⟩ := mem_image.mp hmem
    rw [← hws] at hqy he
    exact ⟨w,hw,congrArg Prod.fst hqy,congrArg Prod.snd hqy,he⟩
  · rintro ⟨w,hw,hq,hy₁,hy₂⟩
    exact mem_image.mpr ⟨signature column dir w,mem_filter.mpr
      ⟨mem_image_of_mem _ hw,Prod.ext hq hy₁⟩,hy₂⟩

theorem signature_card_le (G : Finset (V × V)) (t : ℝ) (column : V → V → V)
    (dir : V → V → Q) (cap : ℕ)
    (hcap : ∀ q ∈ popularDirections G t dir, ∀ y : V,
      (lastColumns (wedges G t) column dir q y).card ≤ cap) :
    ((wedges G t).image (signature column dir)).card ≤
      cap * (popularDirections G t dir).card * Fintype.card V := by
  let W := wedges G t
  let I := W.image (signature column dir)
  let J := (popularDirections G t dir) ×ˢ (univ : Finset V)
  let key (s : Q × V × V) := (s.1,s.2.1)
  have hmaps (s : Q × V × V) (hs : s ∈ I) : key s ∈ J := by
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hs
    exact mem_product.mpr ⟨mem_image_of_mem _ (mem_wedges.mp hw).2.2,mem_univ _⟩
  have hfiber (k : Q × V) (hk : k ∈ J) : (I.filter fun s => key s = k).card ≤ cap := by
    let F := I.filter fun s => key s = k
    have he : F.card = (lastColumns W column dir k.1 k.2).card := by
      symm
      apply card_image_of_injOn
      intro s hs s' hs' he
      have h : (s.1,s.2.1) = (s'.1,s'.2.1) :=
        (mem_filter.mp hs).2.trans (mem_filter.mp hs').2.symm
      exact Prod.ext (congrArg (fun u : Q × V => u.1) h)
        (Prod.ext (congrArg (fun u : Q × V => u.2) h) he)
    exact he.le.trans (hcap k.1 (mem_product.mp hk).1 k.2)
  calc
    I.card ≤ cap * J.card := card_le_mul_card_image_of_maps_to hmaps cap hfiber
    _ = _ := by simp [J, mul_assoc]

theorem many_collisions (G : Finset (V × V)) {t τ D : ℝ}
    (column : V → V → V) (dir : V → V → Q)
    (hτ : 0 < τ) (hD : 0 < D)
    (hsize : 2 * D ≤ τ^2 * (Fintype.card V : ℝ))
    (hW : τ * (Fintype.card V : ℝ)^3 ≤ (wedges G t).card)
    (hI : (((wedges G t).image (signature column dir)).card : ℝ) ≤ D * (Fintype.card V : ℝ)^2) :
    τ^2 / (2 * D) * (Fintype.card V : ℝ)^4 ≤
      (collisions (wedges G t) (signature column dir)).card := by
  let n : ℝ := Fintype.card V
  let W := wedges G t
  let C := collisions W (signature column dir)
  change 2 * D ≤ τ^2 * n at hsize
  change τ * n^3 ≤ (W.card : ℝ) at hW
  change (((W.image (signature column dir)).card : ℕ) : ℝ) ≤ D*n^2 at hI
  change τ^2 / (2 * D) * n^4 ≤ (C.card : ℝ)
  have hn0 : 0 ≤ n := by positivity
  have hn : 0 < n := by
    by_contra! nh
    have nz : n = 0 := le_antisymm nh hn0
    rw [nz,mul_zero] at hsize
    linarith
  have hC := collision_square_le W (signature column dir)
  have hW' : (W.card : ℝ) ≤ n^3 := by
    change ((wedges G t).card : ℝ) ≤ (Fintype.card V : ℝ)^3
    exact_mod_cast wedge_card_le G t
  have hmain : τ^2 / D * n^4 ≤ (C.card : ℝ) + W.card := by
    apply le_of_mul_le_mul_left _ (show 0 < D*n^2 by positivity)
    calc
      D*n^2 * (τ^2 / D * n^4) = (τ*n^3)^2 := by field_simp [hD.ne']
      _ ≤ (W.card : ℝ)^2 := pow_le_pow_left₀ (by positivity) hW _
      _ ≤ ((W.image (signature column dir)).card : ℝ) * ((C.card : ℝ) + W.card) := hC
      _ ≤ _ := mul_le_mul_of_nonneg_right hI (by positivity)
  have hsmall : n^3 ≤ τ^2 / (2 * D) * n^4 := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*D by positivity)
    calc
      (2*D)*n^3 ≤ (τ^2*n)*n^3 := mul_le_mul_of_nonneg_right hsize (by positivity)
      _ = _ := by field_simp [hD.ne']
  have he : τ^2 / D * n^4 = 2 * (τ^2 / (2 * D) * n^4) := by field_simp [hD.ne']
  linarith only [hmain,hsmall,he,hW']

end Signatures

section Pivots

variable {V Q : Type*} [Fintype V] [DecidableEq V] [DecidableEq Q]

def firstEdge (w : V × V × V) : V × V := (w.1,w.2.1)
def lastEdge (w : V × V × V) : V × V := (w.1,w.2.2)

def atPivot (W : Finset (V × V × V)) (f : V × V × V → Q)
    (p : V × V) : Finset ((V × V × V) × (V × V × V)) :=
  (collisions W f).filter fun c => firstEdge c.1 = p

theorem dense_pivot (G : Finset (V × V)) (t : ℝ)
    (f : V × V × V → Q) {η : ℝ} (hη : 0 < η) (hn : 0 < Fintype.card V)
    (hC : η * (Fintype.card V : ℝ)^4 ≤ (collisions (wedges G t) f).card) :
    ∃ p ∈ G, η * (Fintype.card V : ℝ)^2 ≤ (atPivot (wedges G t) f p).card := by
  let n : ℝ := Fintype.card V
  let W := wedges G t
  let C := collisions W f
  have hn' : 0 < n := Nat.cast_pos.mpr hn
  change η * n^4 ≤ (C.card : ℝ) at hC
  have hmaps (c : (V × V × V) × (V × V × V)) (hc : c ∈ C) : firstEdge c.1 ∈ G :=
    (mem_wedges.mp (mem_collisions.mp hc).1).1
  have hC' : C.card = ∑ p ∈ G, (atPivot W f p).card := card_eq_sum_card_fiberwise hmaps
  have hsum : (C.card : ℝ) = ∑ p ∈ G, ((atPivot W f p).card : ℝ) := by exact_mod_cast hC'
  have hG : (G.card : ℝ) ≤ n^2 := by
    change (G.card : ℝ) ≤ (Fintype.card V : ℝ)^2
    exact_mod_cast (show G.card ≤ Fintype.card V ^ 2 by
      simpa [Fintype.card_prod, pow_two] using card_le_univ G)
  have hG' : G.Nonempty := by
    have hcpos : 0 < C.card := by
      exact_mod_cast (lt_of_lt_of_le (show 0 < η*n^4 by positivity) hC)
    obtain ⟨c,hc⟩ := card_pos.mp hcpos
    exact ⟨_,hmaps c hc⟩
  have hb : (∑ _p ∈ G, η*n^2) ≤ ∑ p ∈ G, ((atPivot W f p).card : ℝ) := by
    rw [← hsum, sum_const, nsmul_eq_mul]
    calc
      _ ≤ n^2 * (η*n^2) := mul_le_mul_of_nonneg_right hG (by positivity)
      _ = η*n^4 := by ring
      _ ≤ _ := hC
  exact exists_le_of_sum_le hG' hb

theorem collision_distinct_rows (G : Finset (V × V)) (t : ℝ)
    (column : V → V → V) (dir : V → V → Q)
    (hcolumn : ∀ x z z' : V, (x,z) ∈ G → (x,z') ∈ G → column x z = column x z' → z = z')
    {c : (V × V × V) × (V × V × V)}
    (hc : c ∈ collisions (wedges G t) (signature column dir)) : c.1.1 ≠ c.2.1 := by
  obtain ⟨h₁,h₂,hne,hkey⟩ := mem_collisions.mp hc
  obtain ⟨ha,hb,_⟩ := mem_wedges.mp h₁
  obtain ⟨ha',hb',_⟩ := mem_wedges.mp h₂
  intro hx
  apply hne
  have hleft := congrArg (fun s : Q × V × V => s.2.1) hkey
  have hright := congrArg (fun s : Q × V × V => s.2.2) hkey
  change column c.1.1 c.1.2.1 = column c.2.1 c.2.2.1 at hleft
  change column c.1.1 c.1.2.2 = column c.2.1 c.2.2.2 at hright
  refine Prod.ext hx (Prod.ext ?_ ?_)
  · exact hcolumn _ _ _ ha (hx.symm ▸ ha') (hx.symm ▸ hleft)
  · exact hcolumn _ _ _ hb (hx.symm ▸ hb') (hx.symm ▸ hright)

theorem pivot_opposite_injective (G : Finset (V × V)) (t : ℝ)
    (column : V → V → V) (dir : V → V → Q)
    (hcolumn : ∀ x z z' : V, (x,z) ∈ G → (x,z') ∈ G → column x z = column x z' → z = z')
    (p : V × V) :
    Set.InjOn (fun c : (V × V × V) × (V × V × V) => lastEdge c.2)
      (atPivot (wedges G t) (signature column dir) p : Set _) := by
  intro c hc d hd hlast
  obtain ⟨hc,hcp⟩ := mem_filter.mp (show c ∈ atPivot _ _ _ from hc)
  obtain ⟨hd,hdp⟩ := mem_filter.mp (show d ∈ atPivot _ _ _ from hd)
  obtain ⟨hc₁,hc₂,_,hck⟩ := mem_collisions.mp hc
  obtain ⟨hd₁,hd₂,_,hdk⟩ := mem_collisions.mp hd
  have hfirst : (c.1.1,c.1.2.1) = (d.1.1,d.1.2.1) := hcp.trans hdp.symm
  change (c.2.1,c.2.2.2) = (d.2.1,d.2.2.2) at hlast
  simp only [Prod.mk.injEq] at hfirst hlast
  obtain ⟨hleft,hleftz⟩ := hfirst
  obtain ⟨hright,hrightz⟩ := hlast
  have hcy₁ := congrArg (fun s : Q × V × V => s.2.1) hck
  have hcy₂ := congrArg (fun s : Q × V × V => s.2.2) hck
  have hdy₁ := congrArg (fun s : Q × V × V => s.2.1) hdk
  have hdy₂ := congrArg (fun s : Q × V × V => s.2.2) hdk
  simp only [signature] at hcy₁ hcy₂ hdy₁ hdy₂
  have hleftz₂ : c.1.2.2 = d.1.2.2 := by
    apply hcolumn c.1.1 _ _ (mem_wedges.mp hc₁).2.1 (hleft.symm ▸ (mem_wedges.mp hd₁).2.1)
    have h := hcy₂.trans ((congrArg₂ column hright hrightz).trans hdy₂.symm)
    exact hleft.symm ▸ h
  have hrightz₁ : c.2.2.1 = d.2.2.1 := by
    apply hcolumn c.2.1 _ _ (mem_wedges.mp hc₂).1 (hright.symm ▸ (mem_wedges.mp hd₂).1)
    have h := hcy₁.symm.trans ((congrArg₂ column hleft hleftz).trans hdy₁)
    exact hright.symm ▸ h
  exact Prod.ext (Prod.ext hleft (Prod.ext hleftz hleftz₂))
    (Prod.ext hright (Prod.ext hrightz₁ hrightz))

end Pivots

end OMA.Erdos101WedgeCounting

namespace OMA.Erdos101WedgeCounting

open Finset

noncomputable section

variable {V Q : Type*} [Fintype V] [DecidableEq V] [DecidableEq Q]

-- Construct the product equality instance once, in the generic context.
abbrev signatureSet (G : Finset (V × V)) (t : ℝ) (column : V → V → V)
    (dir : V → V → Q) : Finset (Q × V × V) :=
  (wedges G t).image (signature column dir)

abbrev signatureCollisions (G : Finset (V × V)) (t : ℝ) (column : V → V → V)
    (dir : V → V → Q) : Finset ((V × V × V) × (V × V × V)) :=
  collisions (wedges G t) (signature column dir)

abbrev signatureAtPivot (G : Finset (V × V)) (t : ℝ) (column : V → V → V)
    (dir : V → V → Q) (p : V × V) : Finset ((V × V × V) × (V × V × V)) :=
  atPivot (wedges G t) (signature column dir) p

theorem mem_signatureCollisions {G : Finset (V × V)} {t : ℝ} {column : V → V → V}
    {dir : V → V → Q} {c : (V × V × V) × (V × V × V)} :
    c ∈ signatureCollisions G t column dir ↔ c.1 ∈ wedges G t ∧ c.2 ∈ wedges G t ∧
      c.1 ≠ c.2 ∧ signature column dir c.1 = signature column dir c.2 :=
  mem_collisions

theorem mem_signatureAtPivot {G : Finset (V × V)} {t : ℝ} {column : V → V → V}
    {dir : V → V → Q} {p : V × V} {c : (V × V × V) × (V × V × V)} :
    c ∈ signatureAtPivot G t column dir p ↔
      c ∈ signatureCollisions G t column dir ∧ firstEdge c.1 = p :=
  mem_filter

theorem dense_signature_pivot (G : Finset (V × V)) (t : ℝ) (column : V → V → V)
    (dir : V → V → Q) {η : ℝ} (hη : 0 < η) (hn : 0 < Fintype.card V)
    (hC : η * (Fintype.card V : ℝ)^4 ≤ (signatureCollisions G t column dir).card) :
    ∃ p ∈ G, η * (Fintype.card V : ℝ)^2 ≤ (signatureAtPivot G t column dir p).card :=
  dense_pivot G t (signature column dir) hη hn hC

end

end OMA.Erdos101WedgeCounting

namespace OMA.Erdos101GeometryCounting
open Finset OMA.Erdos101Rich OMA.Erdos101WedgeCounting
open scoped Classical BigOperators
noncomputable section

def pairSecants (S : Finset OMA.Erdos101Gain.Pt) : Finset Secant :=
  (univ : Finset (S×S)).image fun p => Secant.fromPair p.1 p.2

theorem card_pairSecants (S : Finset OMA.Erdos101Gain.Pt) : (pairSecants S).card ≤ S.card^2 := by
  unfold pairSecants
  exact card_image_le.trans_eq (by simp [Fintype.card_prod,pow_two])

def Chart {S : Finset OMA.Erdos101Gain.Pt} (G : Finset (S×S)) (t : ℝ) (column : S→S→S)
    (dir : S→S→Direction) : Prop :=
  ∀ w ∈ wedges G t,
    incident (dir w.2.1 w.2.2)
      (Secant.fromPair (column w.1 w.2.1) (column w.1 w.2.2)) ∧
    dir w.2.1 w.2.2 ≠ .finite ((column w.1 w.2.1 : OMA.Erdos101Gain.Pt) 0) ((column w.1 w.2.1 : OMA.Erdos101Gain.Pt) 1)

theorem popular_rich (S : Finset OMA.Erdos101Gain.Pt) (hS : EuclideanGeometry.NonCollinearFor 5 (S : Set OMA.Erdos101Gain.Pt))
    (G : Finset (S×S)) (t : ℝ) (column : S→S→S) (dir : S→S→Direction)
    (hcol : ∀ z x x' : S, (x,z)∈G → (x',z)∈G → column x z=column x' z → x=x')
    (hchart : Chart G t column dir) (q : Direction) (hq : q ∈ popularDirections G t dir) :
    t/4 ≤ (((pairSecants S).filter (incident q)).card : ℝ) := by
  obtain ⟨zs,hpair,eq⟩ := mem_image.mp hq
  change dir zs.1 zs.2=q at eq
  subst q
  let C := commonRows G zs.1 zs.2
  let f (x : S) := Secant.fromPair (column x zs.1) (column x zs.2)
  let L := (pairSecants S).filter (incident (dir zs.1 zs.2))
  have maps {x : S} (hx : x∈C) : f x ∈ L := by
    obtain ⟨h₁,h₂⟩ := mem_commonRows.mp hx
    refine mem_filter.mpr ⟨?_,?_⟩
    · exact mem_image.mpr ⟨(column x zs.1,column x zs.2),mem_univ _,rfl⟩
    · exact (hchart (x,zs.1,zs.2) (mem_wedges.mpr ⟨h₁,h₂,hpair⟩)).1
  have cap (l : Secant) : (C.filter fun x => f x=l).card ≤ 4 := by
    apply le_trans _ (secant_cap S hS l)
    apply card_le_card_of_injOn (fun x : S => (column x zs.1 : OMA.Erdos101Gain.Pt))
    · intro x hx
      obtain ⟨_,hl⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨(column x zs.1).property,?_⟩
      rw [←hl]
      exact fromPair_left _ _
    · intro x hx x' hx' he
      exact hcol zs.1 x x' (mem_commonRows.mp (mem_filter.mp hx).1).1
        (mem_commonRows.mp (mem_filter.mp hx').1).1 (Subtype.ext he)
  have bound : C.card ≤ L.card*4 := by
    calc C.card = ∑ l ∈ L, (C.filter fun x => f x=l).card :=
              card_eq_sum_card_fiberwise (fun _ hx => maps hx)
         _ ≤ ∑ _l ∈ L, 4 := sum_le_sum (fun l _ => cap l)
         _ = _ := by simp
  have hcast : (C.card:ℝ) ≤ (L.card:ℝ)*4 := by exact_mod_cast bound
  have hthreshold : t ≤ (C.card:ℝ) := (mem_popularPairs.mp hpair).2
  change t/4 ≤ (L.card:ℝ)
  linarith

theorem lastColumns_cap (S : Finset OMA.Erdos101Gain.Pt) (hS : EuclideanGeometry.NonCollinearFor 5 (S : Set OMA.Erdos101Gain.Pt))
    (G : Finset (S×S)) (t : ℝ) (column : S→S→S) (dir : S→S→Direction)
    (hchart : Chart G t column dir) (q : Direction) (y : S) :
    (lastColumns (wedges G t) column dir q y).card ≤ 4 := by
  let B := lastColumns (wedges G t) column dir q y
  have located {b : S} (hb : b∈B) :
      incident q (Secant.fromPair y b) ∧ q ≠ .finite ((y:OMA.Erdos101Gain.Pt) 0) ((y:OMA.Erdos101Gain.Pt) 1) := by
    obtain ⟨w,hw,hq,hy,hb'⟩ := mem_lastColumns.mp hb
    simpa only [hq,hy,hb'] using hchart w hw
  rcases B.eq_empty_or_nonempty with hempty | ⟨b,hb⟩
  · change B.card ≤ 4
    simp [hempty]
  · apply le_trans _ (secant_cap S hS (Secant.fromPair y b))
    apply card_le_card_of_injOn (fun v : S => (v:OMA.Erdos101Gain.Pt))
    · intro v hv
      have hu := located hv
      have hl := secant_unique hu.2 hu.1 (fromPair_left y v) (located hb).1 (fromPair_left y b)
      exact mem_filter.mpr ⟨v.property,hl ▸ fromPair_right y v⟩
    · exact Subtype.val_injective.injOn

end
end OMA.Erdos101GeometryCounting

namespace OMA.Erdos101Assembly

open Finset
open SimpleGraph.TripartiteFromTriangles (ExplicitDisjoint)
open OMA.Erdos101Rich OMA.Erdos101Gain OMA.Erdos101WedgeCounting
open OMA.Erdos101Marked OMA.Erdos101GeometryCounting
open scoped Classical

noncomputable section
variable {S : Finset Pt} [Inhabited S]

def pairDirection (h : Pt → ℝˣ) (z₁ z₂ : S) : Direction :=
  direction (hom z₂ (h z₂) - hom z₁ (h z₁))

theorem graph_edge_lift (T : Finset (S×S×S)) (a b : (S×S×S) → ℝˣ)
    (hd : ExplicitDisjoint T) (h : Pt → ℝˣ)
    (hp : ∀ e∈T, h e.1 = h e.2.2 * a e)
    (hs : ∀ e∈T, (a e:ℝ)+(b e:ℝ)=1 ∧
      (e.2.2:Pt)=(a e:ℝ) • (e.1:Pt)+(b e:ℝ) • (e.2.1:Pt))
    {x z : S} (hxz : (x,z) ∈ graph T) :
    hom z (h z) - hom x (h x) =
      hom (middle (V := S) T x z) (h x * matrixGain T a b x (middle (V := S) T x z) : ℝˣ) := by
  have he := triangle_mem T hxz
  exact marked_edge_lift T a b hd h he (hp _ he) (hs _ he).1 (hs _ he).2

theorem graph_chart (T : Finset (S×S×S)) (a b : (S×S×S) → ℝˣ)
    (hd : ExplicitDisjoint T) (h : Pt → ℝˣ)
    (hp : ∀ e∈T, h e.1 = h e.2.2 * a e)
    (hs : ∀ e∈T, (a e:ℝ)+(b e:ℝ)=1 ∧
      (e.2.2:Pt)=(a e:ℝ) • (e.1:Pt)+(b e:ℝ) • (e.2.1:Pt))
    (t : ℝ) : Chart (graph T) t (middle (V := S) T) (pairDirection h) := by
  intro w hw
  obtain ⟨h₁,h₂,hp'⟩ := mem_wedges.mp hw
  have hn := (mem_popularPairs.mp hp').1
  have hy : (middle (V := S) T w.1 w.2.1 : Pt) ≠ (middle (V := S) T w.1 w.2.2 : Pt) := by
    intro he
    exact hn (middle_row_injective T hd _ _ _ h₁ h₂ (Subtype.ext he))
  exact wedge_chart hy (graph_edge_lift T a b hd h hp hs h₁)
    (graph_edge_lift T a b hd h hp hs h₂)

theorem balanced_collision (T : Finset (S×S×S)) (a b : (S×S×S) → ℝˣ)
    (hd : ExplicitDisjoint T) (h : Pt → ℝˣ)
    (hp : ∀ e∈T, h e.1 = h e.2.2 * a e)
    (hs : ∀ e∈T, (a e:ℝ)+(b e:ℝ)=1 ∧
      (e.2.2:Pt)=(a e:ℝ) • (e.1:Pt)+(b e:ℝ) • (e.2.1:Pt))
    (t : ℝ) {c : (S×S×S) × (S×S×S)}
    (hc : c ∈ signatureCollisions (graph T) t (middle (V := S) T) (pairDirection h)) :
    let g := matrixGain T a b
    g c.2.1 (middle (V := S) T c.2.1 c.2.2.2) * g c.1.1 (middle (V := S) T c.1.1 c.1.2.1) =
      g c.2.1 (middle (V := S) T c.1.1 c.1.2.1) * g c.1.1 (middle (V := S) T c.2.1 c.2.2.2) := by
  obtain ⟨hw,hw',_,hk⟩ := mem_signatureCollisions.mp hc
  obtain ⟨h₁,h₂,hp'⟩ := mem_wedges.mp hw
  obtain ⟨h₁',h₂',_⟩ := mem_wedges.mp hw'
  have hy₁ := congrArg (fun s : Direction × S × S => s.2.1) hk
  have hy₂ := congrArg (fun s : Direction × S × S => s.2.2) hk
  have hdir := congrArg (fun s : Direction × S × S => s.1) hk
  simp only [signature] at hy₁ hy₂ hdir
  have hn := (mem_popularPairs.mp hp').1
  have hy : (middle (V := S) T c.1.1 c.1.2.1 : Pt) ≠ (middle (V := S) T c.1.1 c.1.2.2 : Pt) := by
    intro he
    exact hn (middle_row_injective T hd _ _ _ h₁ h₂ (Subtype.ext he))
  have e₁ := graph_edge_lift T a b hd h hp hs h₁
  have e₂ := graph_edge_lift T a b hd h hp hs h₂
  have e₁' := graph_edge_lift T a b hd h hp hs h₁'
  have e₂' := graph_edge_lift T a b hd h hp hs h₂'
  rw [←hy₁] at e₁'
  rw [←hy₂] at e₂'
  have rect := rectangle_of_edges hy e₁ e₂ e₁' e₂' hdir
  dsimp
  rw [←hy₂, mul_comm (matrixGain T a b c.2.1 (middle (V := S) T c.1.1 c.1.2.2))]
  exact rect

theorem family_of_pivot (T : Finset (S×S×S)) (a b : (S×S×S) → ℝˣ)
    (hd : ExplicitDisjoint T) (h : Pt → ℝˣ)
    (hp : ∀ e∈T, h e.1 = h e.2.2 * a e)
    (hs : ∀ e∈T, (a e:ℝ)+(b e:ℝ)=1 ∧
      (e.2.2:Pt)=(a e:ℝ) • (e.1:Pt)+(b e:ℝ) • (e.2.1:Pt))
    (t : ℝ) (p : S×S) {δ : ℝ}
    (size : δ ≤ ((signatureAtPivot (graph T) t
      (middle (V := S) T) (pairDirection h) p).card : ℝ)) :
    ∃ U⊆T, δ≤(U.card:ℝ) ∧ ∃ F G : S → ℝˣ,
      ∀ e∈U, b e / a e = F e.1 * G e.2.1 := by
  let C := signatureAtPivot (graph T) t (middle (V := S) T) (pairDirection h) p
  let A := C.image fun c => lastEdge c.2
  let U := A.image (triangle T)
  have hA : A ⊆ graph T := by
    intro v hv
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hv
    have hcw := (mem_signatureCollisions.mp (mem_signatureAtPivot.mp hc).1).2.1
    exact (mem_wedges.mp hcw).2.1
  have hAC : A.card = C.card := by
    apply card_image_of_injOn
    intro c hc d hd' e
    apply pivot_opposite_injective (graph T) t (middle (V := S) T) (pairDirection h)
      (middle_row_injective T hd) p _ _ e
    · simpa only [mem_coe, C, signatureAtPivot, atPivot, mem_filter, mem_collisions, mem_wedges,
        mem_popularPairs] using hc
    · simpa only [mem_coe, C, signatureAtPivot, atPivot, mem_filter, mem_collisions, mem_wedges,
        mem_popularPairs] using hd'
  have hUA : U.card = A.card := by
    apply card_image_of_injective
    exact triangle_injective T
  have hsize : δ ≤ (U.card : ℝ) := by rw [hUA,hAC]; exact size
  have sub : U ⊆ T := by
    intro e he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp he
    exact triangle_mem T (hA hv)
  let m := matrixGain T a b
  let u : Pt := p.1
  let v : Pt := middle (V := S) T p.1 p.2
  have anchor : ∀ e∈U, m e.1 e.2.1 * m u v = m e.1 v * m u e.2.1 := by
    intro e he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp he
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hv
    have hcp := (mem_signatureAtPivot.mp hc).2
    have hx : c.1.1 = p.1 := congrArg (fun v : S×S => v.1) hcp
    have hz : c.1.2.1 = p.2 := congrArg (fun v : S×S => v.2) hcp
    have rect := balanced_collision T a b hd h hp hs t (mem_signatureAtPivot.mp hc).1
    dsimp only [triangle,lastEdge]
    dsimp only at rect
    simpa only [hx,hz] using rect
  refine ⟨U, sub, hsize, fun x => m x v / m u v, fun y => m u y, ?_⟩
  intro e he
  calc
    b e / a e = m e.1 e.2.1 := (matrixGain_on T a b hd (sub he)).symm
    _ = (m e.1 e.2.1 * m u v) / m u v := by simp
    _ = (m e.1 v / m u v) * m u e.2.1 := by
      rw [anchor e he]
      simp only [div_eq_mul_inv]
      ac_rfl

end
end OMA.Erdos101Assembly

namespace OMA.Erdos101Assembly

open Finset EuclideanGeometry
open OMA.Erdos101Rich OMA.Erdos101Gain OMA.Erdos101WedgeCounting
open OMA.Erdos101Marked OMA.Erdos101GeometryCounting
open scoped Classical

open SimpleGraph.TripartiteFromTriangles

theorem density_separation (st : RichLineEstimate) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ S : Finset Pt,
    N ≤ S.card → NonCollinearFor 5 (S : Set Pt) →
    ∀ (T : Finset (S × S × S)) (a b : (S × S × S) → ℝˣ) (h : Pt → ℝˣ),
    ExplicitDisjoint T →
    (∀ e∈T, h e.1 = h e.2.2 * a e) →
    (∀ e∈T, (a e : ℝ)+(b e : ℝ)=1 ∧
      (e.2.2 : Pt)=(a e : ℝ) • (e.1 : Pt)+(b e : ℝ) • (e.2.1 : Pt)) →
    ρ * (S.card : ℝ)^2 ≤ T.card →
    ∃ U⊆T, η * (S.card : ℝ)^2 ≤ U.card ∧ ∃ F G : S → ℝˣ,
      ∀ e∈U, b e / a e = F e.1 * G e.2.1 := by
  let τ : ℝ := ρ^2/4
  let α : ℝ := τ/4
  let K : ℝ := 18440*(1+α^2)/α^3
  let D : ℝ := 4*K
  let η : ℝ := τ^2/(2*D)
  have hρsq : 0 < ρ^2 := sq_pos_of_pos hρ
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hα : 0 < α := by dsimp [α]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  have hA : 0 ≤ 2/ρ^2 := by positivity
  have hB : 0 ≤ 6/α := by positivity
  have hC : 0 ≤ 2*D/τ^2 := by positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (2/ρ^2+6/α+2*D/τ^2+1)
  refine ⟨η,hη,N,?_⟩
  intro S hNS hS T a b h hd hp hs hT
  let n : ℝ := S.card
  have hNn : (N:ℝ) ≤ n := by
    dsimp only [n]
    exact_mod_cast hNS
  have hn : 0 < n := by linarith only [hN,hNn,hA,hB,hC]
  have htwo : 2 ≤ ρ^2*n := by
    have h : 2/ρ^2 ≤ n := by linarith only [hN,hNn,hB,hC]
    simpa only [mul_comm] using (div_le_iff₀ hρsq).mp h
  have hsix : 6 ≤ α*n := by
    have h : 6/α ≤ n := by linarith only [hN,hNn,hA,hC]
    simpa only [mul_comm] using (div_le_iff₀ hα).mp h
  have hlarge : 2*D ≤ τ^2*n := by
    have h : 2*D/τ^2 ≤ n := by linarith only [hN,hNn,hA,hB]
    simpa only [mul_comm] using (div_le_iff₀ (sq_pos_of_pos hτ)).mp h
  have hSpos : 0 < S.card :=
    Nat.cast_pos.mp (show (0:ℝ) < (S.card:ℝ) from hn)
  obtain ⟨x₀,hx₀⟩ := card_pos.mp hSpos
  letI : Inhabited S := ⟨⟨x₀,hx₀⟩⟩
  let G := OMA.Erdos101Marked.graph T
  let column := middle T
  let dir := pairDirection (S:=S) h
  let t := τ*n
  let Q := popularDirections G t dir
  have hchart : Chart G t column dir := graph_chart T a b hd h hp hs t
  have hG : ρ*(Fintype.card S:ℝ)^2 ≤ (G.card:ℝ) := by
    simpa only [G,card_graph T hd,Fintype.card_coe] using hT
  have hW : τ*n^3 ≤ (wedges G t).card := by
    have h := many_wedges G hρ (by simpa only [Fintype.card_coe] using htwo) hG
    simpa only [τ,t,n,Fintype.card_coe] using h
  have hQ : (Q.card:ℝ) ≤ K*n := by
    apply rich_directions_linear st Q (pairSecants S) hα hsix
    · dsimp only [n]
      exact_mod_cast card_pairSecants S
    · intro q hq
      have hr := popular_rich S hS G t column dir
        (middle_column_injective T hd) hchart q hq
      simpa only [t,α,div_mul_eq_mul_div] using hr
  have hI : ((signatureSet G t column dir).card:ℝ) ≤ D*n^2 := by
    have hc := signature_card_le G t column dir 4
      (fun q _ y => lastColumns_cap S hS G t column dir hchart q y)
    have hc' : ((signatureSet G t column dir).card:ℝ) ≤
        4*(Q.card:ℝ)*n := by
      dsimp only [n]
      rw [Fintype.card_coe] at hc
      exact_mod_cast hc
    calc
      _ ≤ 4*(Q.card:ℝ)*n := hc'
      _ ≤ 4*(K*n)*n := by gcongr
      _ = D*n^2 := by dsimp [D]; ring
  have hcoll : η*(Fintype.card S:ℝ)^4 ≤
      (signatureCollisions G t column dir).card := by
    apply many_collisions G (t := t) (τ := τ) (D := D) column dir hτ hD
    · simpa only [Fintype.card_coe] using hlarge
    · simpa only [Fintype.card_coe] using hW
    · simpa only [Fintype.card_coe] using hI
  obtain ⟨p,_,hpivot⟩ := dense_signature_pivot G t column dir hη
    (by simpa only [Fintype.card_coe] using hSpos) hcoll
  apply family_of_pivot T a b hd h hp hs t p
  simpa only [Fintype.card_coe] using hpivot

end OMA.Erdos101Assembly

namespace E101Paired

open Finset EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3_H3_R1
open scoped Classical

private theorem reverse_coefficients {x y z : ℝ²} {t : ℝ} (g h : ℝˣ)
    (aff : z = (1-t) • x + t • y)
    (hg : t * (g:ℝ) = 1-t) (hh : (h:ℝ) = 1-t) :
    ((-g : ℝˣ):ℝ) + ((g/h : ℝˣ):ℝ) = 1 ∧
      y = ((-g : ℝˣ):ℝ) • x + ((g/h : ℝˣ):ℝ) • z := by
  have ba : (g:ℝ)/(h:ℝ)*(1-t) = (g:ℝ) := by
    rw [←hh]
    exact div_mul_cancel₀ _ h.ne_zero
  have bt : (g:ℝ)/(h:ℝ)*t = 1 := by
    calc
      _ = (t*(g:ℝ))/(h:ℝ) := by ring
      _ = 1 := by rw [hg, ←hh, div_self h.ne_zero]
  simp only [Units.val_neg, Units.val_div_eq_div_val]
  constructor
  · have expand : (g:ℝ)/(h:ℝ) = (g:ℝ)/(h:ℝ)*(1-t) + (g:ℝ)/(h:ℝ)*t := by ring
    linarith only [ba,bt,expand]
  · rw [aff, smul_add, smul_smul, smul_smul, ba, bt, one_smul]
    simp [←add_assoc]

private theorem reciprocal_factors (g h A B : ℝˣ) (e : g / h / (-g) = A*B) :
    h = (-A⁻¹) * B⁻¹ := by
  have ee := congrArg (fun w : ℝˣ => (w:ℝ)) e
  simp only [Units.val_mul, Units.val_div_eq_div_val, Units.val_neg] at ee
  have rr : -((h:ℝ)⁻¹) = (A:ℝ) * (B:ℝ) := by
    calc
      _ = (g:ℝ)/(h:ℝ)/(-(g:ℝ)) := by field_simp
      _ = _ := ee
  apply Units.ext
  simp only [Units.val_mul, Units.val_neg, Units.val_inv_eq_inv_val]
  field_simp [h.ne_zero, A.ne_zero, B.ne_zero] at rr ⊢
  linarith only [rr]

theorem gain_transfer (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ (S : Finset ℝ²),
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ (T : Finset (S × S × S)) (t : (S × S × S) → ℝ)
      (g h : S → S → ℝˣ) (A B : S → ℝˣ),
    ExplicitDisjoint T →
    (∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2) →
    (∀ e ∈ T, (e.2.2 : ℝ²) = (1 - t e) • (e.1 : ℝ²) + t e • (e.2.1 : ℝ²)) →
    (∀ e ∈ T, t e * (g e.1 e.2.1 : ℝ) = 1 - t e ∧ (h e.1 e.2.2 : ℝ) = 1 - t e) →
    (∀ e ∈ T, g e.1 e.2.1 = A e.1 * B e.2.1) →
    ρ * (S.card : ℝ)^2 ≤ T.card →
    ∃ U ⊆ T, η * (S.card : ℝ)^2 ≤ U.card ∧ ∃ C D : S → ℝˣ,
      ∀ e ∈ U, h e.1 e.2.2 = C e.1 * D e.2.2 := by
  classical
  obtain ⟨η,hη,N,step⟩ := OMA.Erdos101Assembly.density_separation OMA.ST105.rich
    (ρ/27) (div_pos hρ (by norm_num))
  refine ⟨η,hη,N,?_⟩
  intro S hN hS T t g h A B hd different affine gains factored dense
  obtain ⟨color,T',sub,large,roles⟩ := GeomLinear.role_thinning T different
  let swap : S × S × S → S × S × S := fun e => (e.1,e.2.2,e.2.1)
  have invol : Function.Involutive swap := fun ⟨_,_,_⟩ => rfl
  let V := T'.image swap
  have memV (e : S × S × S) : e∈V ↔ swap e∈T' := by
    constructor
    · intro he
      obtain ⟨f,hf,rfl⟩ := mem_image.mp he
      simpa only [invol f] using hf
    · intro he
      exact mem_image.mpr ⟨swap e,he,invol e⟩
  have disj' := GeomMark.subfamily hd sub
  have disjV : ExplicitDisjoint V := by
    refine ⟨?_,?_,?_⟩
    · intro x y z w h₁ h₂
      exact disj'.inj₀ ((memV _).mp h₁) ((memV _).mp h₂)
    · intro x y z w h₁ h₂
      exact disj'.inj₂ ((memV _).mp h₁) ((memV _).mp h₂)
    · intro x y z w h₁ h₂
      exact disj'.inj₁ ((memV _).mp h₁) ((memV _).mp h₂)
  let a : S × S × S → ℝˣ := fun e => -g e.1 e.2.2
  let b : S × S × S → ℝˣ := fun e => g e.1 e.2.2 / h e.1 e.2.1
  let H : ℝ² → ℝˣ := fun p => if hp : p∈S then
    let x : S := ⟨p,hp⟩
    if color x=0 then -A x else (B x)⁻¹
    else 1
  have hfirst (e : S × S × S) (he : e∈V) : H e.1 = H e.2.2 * a e := by
    have f := (memV e).mp he
    obtain ⟨cx,cy,_⟩ := roles (swap e) f
    change color e.1 = 0 at cx
    change color e.2.2 = 1 at cy
    have cy0 : color e.2.2 ≠ 0 := by rw [cy]; decide
    have eq := factored (swap e) (sub f)
    change g e.1 e.2.2 = A e.1 * B e.2.2 at eq
    simp [H,a,e.1.property,e.2.2.property,cx,cy0,eq,mul_comm,mul_left_comm,mul_assoc]
  have haff (e : S × S × S) (he : e∈V) :
      (a e : ℝ)+(b e : ℝ)=1 ∧
      (e.2.2 : ℝ²)=(a e : ℝ) • (e.1 : ℝ²)+(b e : ℝ) • (e.2.1 : ℝ²) := by
    have f := sub ((memV e).mp he)
    exact reverse_coefficients (g e.1 e.2.2) (h e.1 e.2.1) (affine (swap e) f)
      (gains (swap e) f).1 (gains (swap e) f).2
  have sizeV : V.card=T'.card := Finset.card_image_of_injective _ invol.injective
  have denseV : ρ/27*(S.card : ℝ)^2 ≤ V.card := by
    rw [sizeV]
    have hl : (T.card : ℝ) ≤ 27*(T'.card:ℝ) := by exact_mod_cast large
    linarith only [hl,dense]
  obtain ⟨K,hKV,hK,F,G,hFG⟩ := step S hN hS V a b H disjV hfirst haff denseV
  let U := K.image swap
  have hUT : U⊆T := by
    intro e he
    obtain ⟨f,hf,rfl⟩ := mem_image.mp he
    exact sub ((memV f).mp (hKV hf))
  have sizeU : U.card=K.card := Finset.card_image_of_injective _ invol.injective
  refine ⟨U,hUT,?_,fun x => -(F x)⁻¹,fun y => (G y)⁻¹,?_⟩
  · rwa [sizeU]
  · intro e he
    obtain ⟨f,hf,rfl⟩ := mem_image.mp he
    exact reciprocal_factors (g f.1 f.2.2) (h f.1 f.2.1) (F f.1) (G f.2.1) (hFG f hf)

end E101Paired

namespace E101Paired

open Finset
open scoped BigOperators Classical
open OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3_H3_R1

noncomputable def balancedCorners {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) (u : V → V → ℝˣ) (p : V × V) : Finset (V × V) :=
  E.filter fun q =>
    (p.1,q.2)∈E ∧ (q.1,p.2)∈E ∧ q.1≠p.1 ∧ q.2≠p.2 ∧
      u p.1 p.2*u q.1 q.2=u p.1 q.2*u q.1 p.2

/-- An averaged balanced rectangle supplies a rank-one gain on a dense subfamily. -/
theorem factorized_first {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (T : Finset (V × V × V)) (g : V → V → ℝˣ) (μ : ℝ)
    (mass : μ*(Fintype.card V : ℝ)^4 ≤ ∑ e∈T,
      ((balancedCorners (T.image (fun e => (e.1,e.2.1))) g (e.1,e.2.1)).card : ℝ)) :
    ∃ U⊆T, μ*(Fintype.card V : ℝ)^2 ≤ (U.card : ℝ) ∧
      ∃ A B : V → ℝˣ, ∀ e∈U, g e.1 e.2.1=A e.1*B e.2.1 := by
  classical
  let P (e : V × V × V) :=
    balancedCorners (T.image (fun e => (e.1,e.2.1))) g (e.1,e.2.1)
  have mass6 : μ*(Fintype.card V : ℝ)^6 ≤
      ∑ e∈T, ((P e).card : ℝ)*(univ : Finset (V × V)).card := by
    have scaled := mul_le_mul_of_nonneg_right mass (sq_nonneg (Fintype.card V : ℝ))
    calc
      μ*(Fintype.card V : ℝ)^6 =
          μ*(Fintype.card V : ℝ)^4*(Fintype.card V : ℝ)^2 := by ring
      _ ≤ (∑ e∈T, ((P e).card : ℝ))*(Fintype.card V : ℝ)^2 := scaled
      _ = ∑ e∈T, ((P e).card : ℝ)*(univ : Finset (V × V)).card := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro e he
        simp only [Finset.card_univ, Fintype.card_prod, Nat.cast_mul, pow_two]
  obtain ⟨a,b,dense⟩ := GeomAverage.common_roots T P (fun _ => univ) μ mass6
  let U := T.filter (fun e => a∈P e ∧ b∈(univ : Finset (V × V)))
  have denseU : μ*(Fintype.card V : ℝ)^2 ≤ (U.card : ℝ) := by
    convert dense using 1 <;> congr 2 <;> ext e <;> simp only [U, mem_filter]
  refine ⟨U, filter_subset .., denseU, (fun x => g x a.2/g a.1 a.2),
    (fun y => g a.1 y), ?_⟩
  intro e he
  have corner := (mem_filter.mp he).2.1
  dsimp only [P, balancedCorners] at corner
  have eqn := (mem_filter.mp corner).2.2.2.2.2
  change g e.1 e.2.1*g a.1 a.2=g e.1 a.2*g a.1 e.2.1 at eqn
  calc
    g e.1 e.2.1 = (g e.1 e.2.1*g a.1 a.2)/g a.1 a.2 := by simp
    _ = (g e.1 a.2*g a.1 e.2.1)/g a.1 a.2 := congrArg (fun z => z/g a.1 a.2) eqn
    _ = (g e.1 a.2/g a.1 a.2)*g a.1 e.2.1 := by
      simp only [div_eq_mul_inv]
      ac_rfl

/-- A globally factorized gain balances every rectangle. -/
theorem balancedCorners_factorized {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) (A B : V → ℝˣ) (p : V × V) :
    balancedCorners E (fun x y => A x*B y) p =
      E.filter (fun q => (p.1,q.2)∈E ∧ (q.1,p.2)∈E ∧ q.1≠p.1 ∧ q.2≠p.2) := by
  classical
  ext q
  have eqn : (A p.1*B p.2)*(A q.1*B q.2)=(A p.1*B q.2)*(A q.1*B p.2) := by
    ac_rfl
  simp only [balancedCorners, mem_filter, eqn, and_true]

/-- Simultaneous gain factorization converts the inherited rectangle count directly. -/
theorem factorized_pair_count {V : Type*} [Fintype V] [DecidableEq V]
    (T : Finset (V × V × V))
    (hf : Set.InjOn (fun e : V × V × V => (e.1,e.2.1)) (T : Set (V × V × V)))
    (hg : Set.InjOn (fun e : V × V × V => (e.1,e.2.2)) (T : Set (V × V × V)))
    (A B C D : V → ℝˣ) {ρ : ℝ} (hρ : 0<ρ)
    (dense : ρ*(Fintype.card V : ℝ)^2 ≤ T.card)
    (large : 4 ≤ (ρ/4)^3*(Fintype.card V : ℝ)) :
    (ρ/2)*((ρ/4)^3/2)^2*(Fintype.card V : ℝ)^6 ≤ ∑ e∈T,
      ((balancedCorners (T.image (fun e => (e.1,e.2.1)))
        (fun x y => A x*B y) (e.1,e.2.1)).card : ℝ)*
      (balancedCorners (T.image (fun e => (e.1,e.2.2)))
        (fun x z => C x*D z) (e.1,e.2.2)).card := by
  simpa only [balancedCorners_factorized] using
    GeomCore.paired_rectangles_lower T (fun e => (e.1,e.2.1))
      (fun e => (e.1,e.2.2)) hf hg hρ dense large

end E101Paired

open Finset EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical BigOperators
open OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3_H3_R1

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3_H3_R1.H2 := by
  intro C μ hμ
  obtain ⟨η,hη,N₁,transfer⟩ := E101Paired.gain_transfer μ hμ
  obtain ⟨N₂,threshold⟩ := GeomCore.rectangle_threshold hη
  refine ⟨(η/2)*((η/4)^3/2)^2, by positivity, max 1 (max N₁ N₂), ?_⟩
  intro W B A hN no5 _sub _small _anchors
  dsimp only
  intro T₀ t₀ g₀ h₀ mark₀ firstMass
  obtain ⟨disj,carrierInj,marked⟩ := mark₀
  have npos : 0<W.card := by omega
  let _ : Nonempty W := (Finset.card_pos.mp npos).to_subtype
  obtain ⟨T₁,sub₁,dense₁,row₁,col₁,factor₁⟩ :=
    E101Paired.factorized_first T₀ g₀ μ (by
      simpa only [Fintype.card_coe, E101Paired.balancedCorners] using firstMass)
  have marked₁ e (he : e∈T₁) := marked e (sub₁ he)
  obtain ⟨U,subU,denseU,row₂,col₂,factor₂⟩ :=
    transfer W (by omega) no5 T₁ t₀ g₀ h₀ row₁ col₁
      (GeomMark.subfamily disj sub₁)
      (fun e he => ⟨(marked₁ e he).1,(marked₁ e he).2.1,(marked₁ e he).2.2.1⟩)
      (fun e he => (marked₁ e he).2.2.2.2.1)
      (fun e he => (marked₁ e he).2.2.2.2.2) factor₁
      (by simpa only [Fintype.card_coe] using dense₁)
  have sub₀ : U⊆T₀ := subU.trans sub₁
  have disjU := GeomMark.subfamily disj sub₀
  refine ⟨U,t₀,(fun x y => row₁ x*col₁ y),(fun x z => row₂ x*col₂ z),
    ⟨disjU,carrierInj.mono sub₀,?_⟩,Finset.image_subset_image sub₀,?_⟩
  · intro e he
    obtain ⟨xy,xz,yz,carrier,affine,gain,coGain⟩ := marked e (sub₀ he)
    refine ⟨xy,xz,yz,carrier,affine,?_,?_⟩
    · change t₀ e*((row₁ e.1*col₁ e.2.1 : ℝˣ) : ℝ)=1-t₀ e
      rw [←factor₁ e (subU he)]
      exact gain
    · change ((row₂ e.1*col₂ e.2.2 : ℝˣ) : ℝ)=1-t₀ e
      rw [←factor₂ e he]
      exact coGain
  · have count := E101Paired.factorized_pair_count U (GeomMark.proj_xy disjU)
      (GeomMark.proj_xz disjU) row₁ col₁ row₂ col₂ hη
      (by simpa only [Fintype.card_coe] using denseU)
      (by simpa only [Fintype.card_coe] using threshold W.card (by omega))
    simpa only [Fintype.card_coe, E101Paired.balancedCorners] using count
