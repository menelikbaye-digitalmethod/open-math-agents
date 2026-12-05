import OMAReductions.R_Erdos733_erdos_733_variants_limit_exists_R2
import Mathlib

/-! # Tail entropy bound for Erdős Problem 733 (`R2.H2`)

This proves step R2.H2 of a reduction of Erdos problem 733; the other step R2.H1 is the open
question, so the problem itself is not solved.

The rich-lines bound is adapted from merged `proofs/Erdos105.erdos_105.variants.beck_szemeredi_trotter.lean`
(git author: Javi / @JaviSoto), and the entropy count is joint work of Codex and Gemini.

We prove that the multiplicity records of line sizes outside the window `[√n / k, k √n]`
have entropy `O(1 / √k) * √n`, tending to `0` as `k → ∞` uniformly for large `n`.
On top of `OMA.ST105.rich`, we cover both the lower tail `[a, √n / k)` and the upper tail
`(k √n, n / (a + 1) + a]` by dyadic blocks `[2^j, 2^(j+1))`, count histograms per block by
stars-and-bars (`choose (b + r) r`), bound `log (choose (b + r) r)` via the binomial theorem
`(1 + α)^(b + r) ≥ choose (b + r) r * α^r`, and sum the resulting geometric series in `√2`.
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

namespace OMA.Erdos733H2

open Erdos733 EuclideanGeometry Finset Filter Topology
open scoped Classical

/- ### Stars-and-bars counting for histograms with bounded total multiplicity -/

private lemma sum_choose_add (b R : ℕ) :
    ∑ j ∈ Finset.range (R + 1), (b + j).choose j = (b + 1 + R).choose R := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : b + 1 + (R + 1) = (b + 1 + R) + 1 := by omega
    have h2 : b + (R + 1) = b + 1 + R := by omega
    rw [h1, h2, Nat.choose_succ_succ, add_comm]

private lemma card_hist_fin (b R : ℕ) :
    Fintype.card { f : Fin b → Fin (R + 1) // (∑ i : Fin b, (f i).val) ≤ R } =
      (b + R).choose R := by
  induction b generalizing R with
  | zero =>
    letI : Unique { f : Fin 0 → Fin (R + 1) // (∑ i : Fin 0, (f i).val) ≤ R } :=
      ⟨⟨⟨Fin.elim0, by simp⟩⟩, fun ⟨f, _⟩ => Subtype.ext (funext fun i => i.elim0)⟩
    simp [Fintype.card_unique]
  | succ b ih =>
    let e : { f : Fin (b + 1) → Fin (R + 1) // (∑ i : Fin (b + 1), (f i).val) ≤ R } ≃
        Σ m : Fin (R + 1), { g : Fin b → Fin (R - m.val + 1) // (∑ i : Fin b, (g i).val) ≤ R - m.val } :=
      { toFun := fun ⟨f, hf⟩ =>
          have hsum : (f 0).val + ∑ i : Fin b, (f i.succ).val ≤ R := by
            simpa [Fin.sum_univ_succ] using hf
          ⟨f 0, ⟨fun i => ⟨(f i.succ).val, by
              have hi : (f i.succ).val ≤ ∑ j : Fin b, (f j.succ).val :=
                Finset.single_le_sum (f := fun j : Fin b => (f j.succ).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
              omega⟩, by dsimp; omega⟩⟩
        invFun := fun ⟨m, ⟨g, hg⟩⟩ =>
          ⟨Fin.cons m (fun i => ⟨(g i).val, by have := (g i).isLt; omega⟩), by
            rw [Fin.sum_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
            have hm := m.isLt
            omega⟩
        left_inv := fun ⟨f, _⟩ => by
          apply Subtype.ext
          funext i
          refine Fin.cases ?_ ?_ i
          · simp
          · intro j; simp
        right_inv := fun ⟨m, ⟨g, _⟩⟩ => by
          refine Sigma.ext ?_ (heq_of_eq ?_)
          · simp
          · apply Subtype.ext
            funext i
            apply Fin.ext
            simp }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    simp_rw [ih]
    let revEquiv : Fin (R + 1) ≃ Fin (R + 1) := Fin.revPerm
    rw [← Equiv.sum_comp revEquiv (fun m : Fin (R + 1) => (b + (R - m.val)).choose (R - m.val))]
    have hrew : ∀ m : Fin (R + 1), R - (revEquiv m).val = m.val := by
      intro m
      simp only [revEquiv, Fin.revPerm_apply, Fin.val_rev]
      omega
    simp_rw [hrew]
    rw [Fin.sum_univ_eq_sum_range (fun j => (b + j).choose j) (R + 1)]
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using sum_choose_add b R

/- ### Binomial-theorem entropy bounds for `log (choose (b + r) r)` -/

private lemma choose_mul_pow_le (b r : ℕ) {α : ℝ} (hα : 0 < α) :
    (((b + r).choose r : ℕ) : ℝ) * α ^ r ≤ (1 + α) ^ (b + r) := by
  have hpow : (α + 1) ^ (b + r) =
      ∑ j ∈ Finset.range (b + r + 1), α ^ j * (1 : ℝ) ^ (b + r - j) * ((b + r).choose j : ℕ) :=
    add_pow α 1 (b + r)
  have hmem : r ∈ Finset.range (b + r + 1) := Finset.mem_range.mpr (by omega)
  have hsingle := Finset.single_le_sum
    (f := fun j => α ^ j * (1 : ℝ) ^ (b + r - j) * (((b + r).choose j : ℕ) : ℝ))
    (fun j _ => by positivity) hmem
  rw [add_comm (1 : ℝ) α, hpow]
  simpa [mul_comm, mul_left_comm, mul_assoc] using hsingle

private lemma log_choose_le_right (b r : ℕ) {α : ℝ} (hα : 0 < α) :
    Real.log (((b + r).choose r : ℕ) : ℝ) ≤ ((b : ℝ) + r) * α + (r : ℝ) * Real.log (1 / α) := by
  have hpos_ch : (0 : ℝ) < (((b + r).choose r : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_left r b)
  have hpos_pow : (0 : ℝ) < α ^ r := pow_pos hα r
  have hle : (((b + r).choose r : ℕ) : ℝ) ≤ (1 + α) ^ (b + r) / α ^ r :=
    (le_div_iff₀ hpos_pow).mpr (choose_mul_pow_le b r hα)
  have hlog := Real.log_le_log hpos_ch hle
  rw [Real.log_div (by positivity) hpos_pow.ne', Real.log_pow, Real.log_pow] at hlog
  have hlog1 : Real.log (1 + α) ≤ α := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + α by linarith)
    linarith
  have hlog_inv : -Real.log α = Real.log (1 / α) := by
    rw [one_div, Real.log_inv]
  have hmul : ((b + r : ℕ) : ℝ) * Real.log (1 + α) ≤ ((b : ℝ) + r) * α := by
    push_cast
    exact mul_le_mul_of_nonneg_left hlog1 (by positivity)
  linarith [hlog, hmul, show -(r : ℝ) * Real.log α = (r : ℝ) * Real.log (1 / α) by
    rw [← hlog_inv]; ring]

private lemma log_choose_le_left (b r : ℕ) {α : ℝ} (hα : 0 < α) :
    Real.log (((b + r).choose r : ℕ) : ℝ) ≤ ((b : ℝ) + r) * α + (b : ℝ) * Real.log (1 / α) := by
  have hsymm : (b + r).choose r = (r + b).choose b := by
    rw [add_comm b r]
    exact Nat.choose_symm_add
  rw [hsymm]
  have h := log_choose_le_right r b hα
  linarith

/- ### Szemerédi–Trotter multiplicity bound for `allLinesSequences` -/

private lemma sum_count_lineSizeSequence (P : Finset ℝ²) (L : Finset Line) (S : Finset ℕ) :
    ∑ x ∈ S, (lineSizeSequence P L).count x = (L.filter fun ℓ => lineCount P ℓ ∈ S).card := by
  have hcount : ∀ x : ℕ, (lineSizeSequence P L).count x =
      (L.filter fun ℓ => lineCount P ℓ = x).card := by
    intro x
    rw [← Multiset.coe_count, lineSizeSequence, Multiset.sort_eq, lineSizeMultiset,
      Multiset.count_map, Finset.card_def, Finset.filter_val]
    congr 1
    apply Multiset.filter_congr
    intro ℓ _
    exact eq_comm
  simp_rw [hcount]
  symm
  rw [Finset.card_eq_sum_card_fiberwise (f := fun ℓ => lineCount P ℓ)
    (s := L.filter fun ℓ => lineCount P ℓ ∈ S) (t := S)
    (fun ℓ hℓ => (Finset.mem_filter.mp hℓ).2)]
  apply Finset.sum_congr rfl
  intro x hx
  congr 1
  ext ℓ
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨hL, _⟩, rfl⟩; exact ⟨hL, rfl⟩
  · rintro ⟨hL, rfl⟩; exact ⟨⟨hL, hx⟩, rfl⟩

private def richBound (n t : ℕ) : ℕ := 2304 * (n ^ 2 + t ^ 2 * n) / t ^ 3

private lemma allLines_block_sum_le {n t : ℕ} (ht : 2 ≤ t) {X : List ℕ}
    (hX : X ∈ allLinesSequences n) :
    ∑ x ∈ Finset.Ico t (2 * t), X.count x ≤ richBound n t := by
  obtain ⟨P, hP, L, _, rfl⟩ := hX
  rw [sum_count_lineSizeSequence]
  let Lge : Finset Line := L.filter fun ℓ => t ≤ lineCount P ℓ
  have hsub : (L.filter fun ℓ => lineCount P ℓ ∈ Finset.Ico t (2 * t)).card ≤ Lge.card := by
    apply Finset.card_le_card
    intro ℓ hℓ
    obtain ⟨hL, hmem⟩ := Finset.mem_filter.mp hℓ
    exact Finset.mem_filter.mpr ⟨hL, (Finset.mem_Ico.mp hmem).1⟩
  let L' : Finset (AffineSubspace ℝ ℝ²) := Lge.image Subtype.val
  have hcard' : L'.card = Lge.card := Finset.card_image_of_injective Lge Subtype.val_injective
  have hrich := OMA.ST105.rich P L' t ht (by
    intro l hl
    obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp hl
    refine ⟨ℓ.2.2, ?_⟩
    have hnc : ((P : Set ℝ²) ∩ (ℓ.1 : Set ℝ²)).ncard = lineCount P ℓ := by
      unfold lineCount
      rw [← Set.ncard_coe_finset]
      congr 1
      ext p
      simp
    rw [hnc]
    exact (Finset.mem_filter.mp hℓ).2)
  rw [hcard', hP] at hrich
  have ht3 : 0 < t ^ 3 := by positivity
  exact hsub.trans ((Nat.le_div_iff_mul_le ht3).mpr (by simpa [Nat.mul_comm] using hrich))

/- ### Elementary real inequalities and geometric sums -/

private lemma two_mul_sqrt_two_le_three : 2 * Real.sqrt 2 ≤ 3 := by
  have h : (2 * Real.sqrt 2) ^ 2 ≤ (3 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [Real.sqrt_nonneg 2]

private lemma sum_sqrt_two_pow (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), (Real.sqrt 2) ^ j ≤ 4 * (Real.sqrt 2) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hpow : (Real.sqrt 2) ^ (m + 1) = (Real.sqrt 2) ^ m * Real.sqrt 2 := pow_succ _ m
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hstep : 4 + Real.sqrt 2 ≤ 4 * Real.sqrt 2 := by
      have h2 : 2 * Real.sqrt 2 ≤ 3 := two_mul_sqrt_two_le_three
      have h1 : (1 : ℝ) < Real.sqrt 2 := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hsq' : (4 : ℝ) ^ 2 ≤ (3 * Real.sqrt 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    have hnonneg : 0 ≤ (Real.sqrt 2) ^ m := by positivity
    calc
      (∑ j ∈ Finset.range (m + 1), (Real.sqrt 2) ^ j) + (Real.sqrt 2) ^ (m + 1)
        ≤ 4 * (Real.sqrt 2) ^ m + (Real.sqrt 2) ^ m * Real.sqrt 2 := by linarith [ih, hpow]
      _ = (4 + Real.sqrt 2) * (Real.sqrt 2) ^ m := by ring
      _ ≤ (4 * Real.sqrt 2) * (Real.sqrt 2) ^ m := mul_le_mul_of_nonneg_right hstep hnonneg
      _ = 4 * (Real.sqrt 2) ^ (m + 1) := by rw [hpow]; ring

private lemma sum_inv_sqrt_two_pow (d : ℕ) :
    ∑ i ∈ Finset.range (d + 1), (1 / Real.sqrt 2) ^ i ≤ 4 := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [Finset.sum_range_succ']
    have hshift : ∀ i : ℕ, (1 / Real.sqrt 2) ^ (i + 1) = (1 / Real.sqrt 2) * (1 / Real.sqrt 2) ^ i :=
      fun i => pow_succ' _ i
    simp_rw [hshift]
    rw [← Finset.mul_sum, pow_zero]
    have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h4 : (1 / Real.sqrt 2) * 4 = 2 * Real.sqrt 2 := by
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp [hpos.ne']
      nlinarith
    have hle : (1 / Real.sqrt 2) * (∑ i ∈ Finset.range (d + 1), (1 / Real.sqrt 2) ^ i) ≤
        (1 / Real.sqrt 2) * 4 := mul_le_mul_of_nonneg_left ih (by positivity)
    linarith [two_mul_sqrt_two_le_three]

private lemma log_le_two_sqrt {u : ℝ} (hu : 0 < u) : Real.log u ≤ 2 * Real.sqrt u := by
  have hs : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have h1 : Real.log u = 2 * Real.log (Real.sqrt u) := by
    have := Real.mul_self_sqrt hu.le
    conv_lhs => rw [← this]
    rw [Real.log_mul hs.ne' hs.ne']
    ring
  have h2 : Real.log (Real.sqrt u) ≤ Real.sqrt u - 1 := Real.log_le_sub_one_of_pos hs
  linarith

private lemma log_4608_le : Real.log (4608 : ℝ) ≤ 13 := by
  have h1 : (4608 : ℝ) ≤ (2 : ℝ) ^ 13 := by norm_num
  have h2 : Real.log (4608 : ℝ) ≤ Real.log ((2 : ℝ) ^ 13) :=
    Real.log_le_log (by norm_num) h1
  rw [Real.log_pow] at h2
  push_cast at h2
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  linarith

/- ### Per-block entropy estimates for the lower and upper tails -/

private lemma lower_block_log_le {n k j : ℕ} (hn : 16 ≤ n) (hk : 400 ≤ k)
    (hj1 : 1 ≤ j) (hj2 : k * 2 ^ j < n.sqrt) :
    Real.log (((2 ^ j + richBound n (2 ^ j)).choose (richBound n (2 ^ j)) : ℕ) : ℝ) ≤
      23 * Real.sqrt (Real.sqrt n) * (Real.sqrt 2) ^ j := by
  set t : ℕ := 2 ^ j
  set r : ℕ := richBound n t
  have ht_ge2 : 2 ≤ t := by
    have : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj1
    simpa [t] using this
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsn_pos : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hkt_real : (k : ℝ) * (t : ℝ) ≤ Real.sqrt n := by
    have hns : (n.sqrt : ℝ) ≤ Real.sqrt n :=
      Real.le_sqrt_of_sq_le (by simpa [pow_two] using (Nat.cast_le (α := ℝ)).mpr (Nat.sqrt_le n))
    have hkt' : (k : ℝ) * (t : ℝ) ≤ (n.sqrt : ℝ) := by exact_mod_cast hj2.le
    exact hkt'.trans hns
  set u : ℝ := Real.sqrt n / (t : ℝ)
  have hu_ge_k : (k : ℝ) ≤ u := (le_div_iff₀ ht_pos).mpr hkt_real
  have hu_ge1 : (1 : ℝ) ≤ u := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    linarith
  have hu_pos : 0 < u := by linarith
  have ht_le_sn : (t : ℝ) ≤ Real.sqrt n := by
    have := (le_div_iff₀ ht_pos).mp hu_ge1
    linarith
  have ht2_le_n : (t : ℝ) ^ 2 ≤ (n : ℝ) := by
    have hsq := mul_le_mul ht_le_sn ht_le_sn ht_pos.le hsn_pos.le
    rw [Real.mul_self_sqrt hn_pos.le] at hsq
    simpa [pow_two] using hsq
  have hr_le_real : (r : ℝ) ≤ 4608 * u ^ 3 * Real.sqrt n := by
    have hr1 : (r : ℝ) ≤ (2304 * ((n : ℝ) ^ 2 + (t : ℝ) ^ 2 * n)) / (t : ℝ) ^ 3 := by
      have hnat : r * t ^ 3 ≤ 2304 * (n ^ 2 + t ^ 2 * n) := Nat.div_mul_le_self _ _
      have hcast : (r : ℝ) * (t : ℝ) ^ 3 ≤ 2304 * ((n : ℝ) ^ 2 + (t : ℝ) ^ 2 * n) := by
        exact_mod_cast hnat
      exact (le_div_iff₀ (pow_pos ht_pos 3)).mpr hcast
    have hr2 : (n : ℝ) ^ 2 + (t : ℝ) ^ 2 * n ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
    have hr3 : (2304 * ((n : ℝ) ^ 2 + (t : ℝ) ^ 2 * n)) / (t : ℝ) ^ 3 ≤
        4608 * (n : ℝ) ^ 2 / (t : ℝ) ^ 3 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith
    have hu3 : 4608 * u ^ 3 * Real.sqrt n = 4608 * (n : ℝ) ^ 2 / (t : ℝ) ^ 3 := by
      dsimp [u]
      have hsq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      have h4 : Real.sqrt n ^ 3 * Real.sqrt n = (n : ℝ) ^ 2 := by
        calc
          Real.sqrt n ^ 3 * Real.sqrt n = (Real.sqrt n ^ 2) ^ 2 := by ring
          _ = (n : ℝ) ^ 2 := by rw [hsq]
      rw [div_pow]
      field_simp [ht_pos.ne']
      linarith [h4]
    linarith
  set R_real : ℝ := 4608 * u ^ 3 * Real.sqrt n
  set α : ℝ := (t : ℝ) / R_real
  have hR_pos : 0 < R_real := by positivity
  have hα_pos : 0 < α := div_pos ht_pos hR_pos
  have ht_le_R : (t : ℝ) ≤ R_real := by
    have hu3_ge1 : (1 : ℝ) ≤ u ^ 3 := one_le_pow₀ hu_ge1
    dsimp [R_real]
    nlinarith
  have hbase := log_choose_le_left t r hα_pos
  have hterm1 : ((t : ℝ) + r) * α ≤ 2 * (t : ℝ) := by
    have h1 : ((t : ℝ) + r) * α ≤ ((t : ℝ) + R_real) * ((t : ℝ) / R_real) :=
      mul_le_mul_of_nonneg_right (by linarith) hα_pos.le
    have h2 : ((t : ℝ) + R_real) * ((t : ℝ) / R_real) = (t : ℝ) * ((t : ℝ) / R_real + 1) := by
      field_simp [hR_pos.ne']
    have h3 : (t : ℝ) / R_real ≤ 1 := (div_le_one hR_pos).mpr ht_le_R
    nlinarith
  have hinv : 1 / α = 4608 * u ^ 4 := by
    dsimp [α, R_real, u]
    field_simp [ht_pos.ne', hsn_pos.ne']
  have hlog_inv : Real.log (1 / α) ≤ 13 + 8 * Real.sqrt u := by
    rw [hinv, Real.log_mul (by norm_num) (pow_pos hu_pos 4).ne', Real.log_pow]
    have hlu := log_le_two_sqrt hu_pos
    have h4608 := log_4608_le
    push_cast
    linarith
  have hcomb : Real.log (((t + r).choose r : ℕ) : ℝ) ≤ (t : ℝ) * (15 + 8 * Real.sqrt u) := by
    have hterm2 : (t : ℝ) * Real.log (1 / α) ≤ (t : ℝ) * (13 + 8 * Real.sqrt u) :=
      mul_le_mul_of_nonneg_left hlog_inv ht_pos.le
    linarith
  have hsu_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
  have hsu_le_u : Real.sqrt u ≤ u := by
    rw [Real.sqrt_le_iff]
    exact ⟨hu_pos.le, by nlinarith⟩
  have hfrac : (t : ℝ) * (15 + 8 * Real.sqrt u) ≤ 23 * Real.sqrt n / Real.sqrt u := by
    have ht_eq : (t : ℝ) = Real.sqrt n / u := by
      dsimp [u]; field_simp [ht_pos.ne', hsn_pos.ne']
    rw [ht_eq]
    have hsq_u : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu_pos.le
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hu_pos hsu_pos]
    have h15 : 15 * Real.sqrt u ≤ 15 * u := by linarith
    nlinarith [hsq_u]
  have hid : Real.sqrt n / Real.sqrt u = Real.sqrt (Real.sqrt n) * (Real.sqrt 2) ^ j := by
    have hlhs_nonneg : 0 ≤ Real.sqrt n / Real.sqrt u := by positivity
    have hrhs_nonneg : 0 ≤ Real.sqrt (Real.sqrt n) * (Real.sqrt 2) ^ j := by positivity
    have hsq : (Real.sqrt n / Real.sqrt u) ^ 2 = (Real.sqrt (Real.sqrt n) * (Real.sqrt 2) ^ j) ^ 2 := by
      have hsqn : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      rw [div_pow, mul_pow, Real.sq_sqrt hn_pos.le, Real.sq_sqrt hu_pos.le,
        Real.sq_sqrt hsn_pos.le, ← pow_mul, mul_comm j 2, pow_mul, Real.sq_sqrt (by norm_num)]
      dsimp [u, t]
      push_cast
      field_simp [hsn_pos.ne']
      nlinarith only [hsqn]
    exact (sq_eq_sq₀ hlhs_nonneg hrhs_nonneg).mp hsq
  linarith [hcomb, hfrac, show 23 * Real.sqrt n / Real.sqrt u =
    23 * Real.sqrt (Real.sqrt n) * (Real.sqrt 2) ^ j by rw [mul_div_assoc, hid]; ring]

private lemma upper_block_log_le {n k j : ℕ} (hn : 16 ≤ n) (hk : 400 ≤ k)
    (_hj1 : 1 ≤ j) (hj2 : k * n.sqrt < 2 ^ (j + 1)) :
    Real.log (((2 ^ j + richBound n (2 ^ j)).choose (richBound n (2 ^ j)) : ℕ) : ℝ) ≤
      27648 * Real.sqrt n * Real.sqrt (Real.sqrt n) * (1 / Real.sqrt 2) ^ j := by
  set t : ℕ := 2 ^ j
  set r : ℕ := richBound n t
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsn_pos : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hns_ge4 : 4 ≤ n.sqrt := by
    have : 4 ^ 2 ≤ n := by omega
    exact Nat.le_sqrt.mpr (by simpa [pow_two] using this)
  have hsn_le_2ns : Real.sqrt n ≤ 2 * (n.sqrt : ℝ) := by
    have hlt : n < (n.sqrt + 1) ^ 2 := by simpa [pow_two] using Nat.lt_succ_sqrt n
    have h1 : Real.sqrt n ≤ (n.sqrt : ℝ) + 1 := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      exact_mod_cast hlt.le
    have hns4 : (4 : ℝ) ≤ (n.sqrt : ℝ) := by exact_mod_cast hns_ge4
    linarith
  have hkt : (k : ℝ) * Real.sqrt n ≤ 4 * (t : ℝ) := by
    have h1 : (k : ℝ) * (n.sqrt : ℝ) ≤ 2 * (t : ℝ) := by
      have : k * n.sqrt ≤ 2 * t := by
        dsimp [t]; rw [pow_succ'] at hj2; omega
      exact_mod_cast this
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hsn_le_2ns hk_nonneg]
  set u : ℝ := (t : ℝ) / Real.sqrt n
  have hu_ge_k4 : (k : ℝ) / 4 ≤ u := by
    rw [le_div_iff₀ hsn_pos]
    linarith
  have hu_ge100 : (100 : ℝ) ≤ u := by
    have hk400 : (400 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hu_pos : 0 < u := by linarith
  have hu_ge1 : 1 ≤ u := by linarith
  have hsn_le_t : Real.sqrt n ≤ (t : ℝ) := by
    have := (le_div_iff₀ hsn_pos).mp hu_ge1
    linarith
  have hn_le_t2 : (n : ℝ) ≤ (t : ℝ) ^ 2 := by
    have hsq := mul_le_mul hsn_le_t hsn_le_t hsn_pos.le ht_pos.le
    rw [Real.mul_self_sqrt hn_pos.le] at hsq
    simpa [pow_two] using hsq
  have hr_le_real : (r : ℝ) ≤ (4608 / u) * Real.sqrt n := by
    have hr1 : (r : ℝ) ≤ (2304 * ((n : ℝ) ^ 2 + (t : ℝ) ^ 2 * n)) / (t : ℝ) ^ 3 := by
      have hnat : r * t ^ 3 ≤ 2304 * (n ^ 2 + t ^ 2 * n) := Nat.div_mul_le_self _ _
      have hcast : (r : ℝ) * (t : ℝ) ^ 3 ≤ 2304 * ((n : ℝ) ^ 2 + (t : ℝ) ^ 2 * n) := by
        exact_mod_cast hnat
      exact (le_div_iff₀ (pow_pos ht_pos 3)).mpr hcast
    have hr2 : (n : ℝ) ^ 2 + (t : ℝ) ^ 2 * n ≤ 2 * (t : ℝ) ^ 2 * n := by nlinarith
    have hr3 : (2304 * ((n : ℝ) ^ 2 + (t : ℝ) ^ 2 * n)) / (t : ℝ) ^ 3 ≤
        4608 * (n : ℝ) / (t : ℝ) := by
      calc
        (2304 * ((n : ℝ) ^ 2 + (t : ℝ) ^ 2 * n)) / (t : ℝ) ^ 3
          ≤ (2304 * (2 * (t : ℝ) ^ 2 * n)) / (t : ℝ) ^ 3 :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = 4608 * (n : ℝ) / (t : ℝ) := by field_simp [ht_pos.ne']; ring
    have hu_id : (4608 / u) * Real.sqrt n = 4608 * (n : ℝ) / (t : ℝ) := by
      dsimp [u]
      have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      field_simp [ht_pos.ne', hsn_pos.ne']
      nlinarith
    linarith
  set R_real : ℝ := (4608 / u) * Real.sqrt n
  set α : ℝ := 4608 / u ^ 2
  have hα_pos : 0 < α := by positivity
  have hα_le1 : α ≤ 1 := by
    dsimp [α]
    rw [div_le_one (pow_pos hu_pos 2)]
    nlinarith
  have hbase := log_choose_le_right t r hα_pos
  have hlog_nonneg : 0 ≤ Real.log (1 / α) :=
    Real.log_nonneg ((one_le_div hα_pos).mpr hα_le1)
  have hstep1 : ((t : ℝ) + r) * α + (r : ℝ) * Real.log (1 / α) ≤
      ((t : ℝ) + R_real) * α + R_real * Real.log (1 / α) := by
    have h1 := mul_le_mul_of_nonneg_right (show (t : ℝ) + r ≤ (t : ℝ) + R_real by linarith) hα_pos.le
    have h2 := mul_le_mul_of_nonneg_right hr_le_real hlog_nonneg
    linarith
  have hta : (t : ℝ) * α = R_real := by
    dsimp [α, R_real, u]
    field_simp [ht_pos.ne', hsn_pos.ne']
  have hRa : R_real * α ≤ R_real := mul_le_of_le_one_right (by positivity) hα_le1
  have hlog_inv : Real.log (1 / α) ≤ 4 * Real.sqrt u := by
    have h1 : 1 / α = u ^ 2 / 4608 := by dsimp [α]; field_simp [hu_pos.ne']
    rw [h1]
    have h2 : u ^ 2 / 4608 ≤ u ^ 2 := by nlinarith [pow_pos hu_pos 2]
    have h3 : Real.log (u ^ 2 / 4608) ≤ Real.log (u ^ 2) :=
      Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at h3
    have h4 := log_le_two_sqrt hu_pos
    push_cast at h3
    linarith
  have hsu_ge1 : (1 : ℝ) ≤ Real.sqrt u := by
    rw [Real.le_sqrt (by norm_num) hu_pos.le]; linarith
  have hcomb : Real.log (((t + r).choose r : ℕ) : ℝ) ≤ 27648 * Real.sqrt n / Real.sqrt u := by
    have hR_nonneg : 0 ≤ R_real := by positivity
    have h3 : R_real * Real.log (1 / α) ≤ R_real * (4 * Real.sqrt u) :=
      mul_le_mul_of_nonneg_left hlog_inv hR_nonneg
    have h4 : ((t : ℝ) + R_real) * α + R_real * Real.log (1 / α) ≤ R_real * (2 + 4 * Real.sqrt u) := by
      linarith [hta, hRa, h3]
    have h5 : R_real * (2 + 4 * Real.sqrt u) ≤ R_real * (6 * Real.sqrt u) :=
      mul_le_mul_of_nonneg_left (by linarith) hR_nonneg
    have h6 : R_real * (6 * Real.sqrt u) = 27648 * Real.sqrt n / Real.sqrt u := by
      dsimp [R_real]
      have hsu_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
      have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu_pos.le
      field_simp [hu_pos.ne', hsu_pos.ne']
      nlinarith
    linarith [hbase, hstep1, h4, h5, h6]
  have hid : Real.sqrt n / Real.sqrt u =
      Real.sqrt n * Real.sqrt (Real.sqrt n) * (1 / Real.sqrt 2) ^ j := by
    have hsu_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
    have hsq : (Real.sqrt n / Real.sqrt u) ^ 2 =
        (Real.sqrt n * Real.sqrt (Real.sqrt n) * (1 / Real.sqrt 2) ^ j) ^ 2 := by
      have hpow2 : ((1 / Real.sqrt 2) ^ j) ^ 2 = (1 / (2 : ℝ)) ^ j := by
        rw [← pow_mul, mul_comm j 2, pow_mul, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hn_pos.le, Real.sq_sqrt hu_pos.le,
        Real.sq_sqrt hsn_pos.le, hpow2, div_pow, one_pow]
      dsimp [u, t]
      push_cast
      field_simp [hsn_pos.ne', pow_ne_zero j (show (2 : ℝ) ≠ 0 by norm_num)]
    have hlhs : 0 ≤ Real.sqrt n / Real.sqrt u := by positivity
    have hrhs : 0 ≤ Real.sqrt n * Real.sqrt (Real.sqrt n) * (1 / Real.sqrt 2) ^ j := by positivity
    exact (sq_eq_sq₀ hlhs hrhs).mp hsq
  linarith [hcomb, show 27648 * Real.sqrt n / Real.sqrt u =
    27648 * Real.sqrt n * Real.sqrt (Real.sqrt n) * (1 / Real.sqrt 2) ^ j by
    rw [mul_div_assoc, hid]; ring]

/- ### Main tail entropy theorem (`R2.H2`) -/

theorem h2_proof : OMA.R_Erdos733_erdos_733_variants_limit_exists_R2.H2 := by
  intro ε hε
  let k : ℕ := max 400 (Nat.ceil ((221276 / ε) ^ 2) + 1)
  refine ⟨k, by dsimp [k]; omega, ?_⟩
  filter_upwards [eventually_ge_atTop (16 : ℕ)] with n hn
  have hk400 : 400 ≤ k := le_max_left _ _
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsn_pos : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have ha_ge2 : 2 ≤ n.sqrt.sqrt := by
    have h4 : 4 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
    exact Nat.le_sqrt.mpr (by omega)
  have hcut_le_n : n / (n.sqrt.sqrt + 1) + n.sqrt.sqrt ≤ n := by
    have h4 : 4 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
    have hns_le : 4 * n.sqrt ≤ n := by
      have := Nat.sqrt_le n
      nlinarith
    have ha_le_ns : n.sqrt.sqrt ≤ n.sqrt := Nat.sqrt_le_self _
    have hdiv : n / (n.sqrt.sqrt + 1) ≤ n / 3 := Nat.div_le_div_left (by omega) (by omega)
    omega
  set a : ℕ := n.sqrt.sqrt
  set record : List ℕ → ℕ → ℕ := fun X x =>
    if a ≤ x ∧ x ≤ n / (a + 1) + a ∧ ¬ (n.sqrt ≤ k * x ∧ x ≤ k * n.sqrt)
    then X.count x else 0
  set T : Set (ℕ → ℕ) := record '' allLinesSequences n
  change Real.log (T.ncard : ℝ) / Real.sqrt n ≤ ε
  by_cases hT0 : T.ncard = 0
  · rw [hT0]; simp [hε.le]
  have hT_pos : 0 < T.ncard := Nat.pos_of_ne_zero hT0
  let J_low : Finset ℕ := (Finset.range (n + 1)).filter fun j => 1 ≤ j ∧ k * 2 ^ j < n.sqrt
  let J_upper : Finset ℕ := (Finset.range (n + 1)).filter fun j =>
    1 ≤ j ∧ k * n.sqrt < 2 ^ (j + 1) ∧ 2 ^ j ≤ n
  let J : Finset ℕ := J_low ∪ J_upper
  let B : ℕ → Finset ℕ := fun j => Finset.Ico (2 ^ j) (2 * 2 ^ j)
  let R : ℕ → ℕ := fun j => richBound n (2 ^ j)
  let Code := ∀ j : J, { g : Fin (B j.1).card → Fin (R j.1 + 1) // (∑ i, (g i).val) ≤ R j.1 }
  have hmem_sum : ∀ f ∈ T, ∀ j : J, (∑ x ∈ B j.1, f x) ≤ R j.1 := by
    rintro f ⟨X, hX, rfl⟩ ⟨j, hj⟩
    have hj1 : 1 ≤ j := by
      rcases Finset.mem_union.mp hj with h | h
      · exact (Finset.mem_filter.mp h).2.1
      · exact (Finset.mem_filter.mp h).2.1
    have ht2 : 2 ≤ 2 ^ j := by
      have : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj1
      simpa using this
    calc
      ∑ x ∈ B j, record X x ≤ ∑ x ∈ B j, X.count x := by
        apply Finset.sum_le_sum
        intro x _
        dsimp [record]
        split_ifs <;> omega
      _ ≤ R j := allLines_block_sum_le ht2 hX
  let enc (f : T) : Code := fun j =>
    let e := (B j.1).equivFin.symm
    ⟨fun i => ⟨f.1 (e i).1, Nat.lt_succ_of_le (le_trans
      (Finset.single_le_sum (f := f.1) (fun _ _ => Nat.zero_le _) (e i).2)
      (hmem_sum f.1 f.2 j))⟩, by
      have hsum : ∑ i : Fin (B j.1).card, f.1 (e i).1 = ∑ x ∈ B j.1, f.1 x := by
        rw [← Finset.sum_coe_sort (B j.1) f.1]
        exact Fintype.sum_equiv e (fun i => f.1 (e i).1) (fun x => f.1 x.1) (fun _ => rfl)
      simpa [hsum] using hmem_sum f.1 f.2 j⟩
  have henc_inj : Function.Injective enc := by
    rintro ⟨f, hf⟩ ⟨g, hg⟩ hfg
    apply Subtype.ext
    funext x
    obtain ⟨Xf, _, rfl⟩ := hf
    obtain ⟨Xg, _, rfl⟩ := hg
    by_cases hcond : a ≤ x ∧ x ≤ n / (a + 1) + a ∧ ¬ (n.sqrt ≤ k * x ∧ x ≤ k * n.sqrt)
    · have hx2 : 2 ≤ x := le_trans ha_ge2 hcond.1
      have hxn : x ≤ n := le_trans hcond.2.1 hcut_le_n
      let j : ℕ := Nat.log 2 x
      have hj1 : 1 ≤ j := Nat.le_log_of_pow_le (by norm_num) (by simpa using hx2)
      have hpow_le : 2 ^ j ≤ x := Nat.pow_log_le_self 2 (by omega)
      have hlt_pow : x < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) x
      have hj_range : j ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by
        have hlt : j < 2 ^ j := Nat.lt_two_pow_self
        omega)
      have hj_mem : j ∈ J := by
        have hor : k * x < n.sqrt ∨ k * n.sqrt < x := by
          have := hcond.2.2
          omega
        rcases hor with hlo | hhi
        · apply Finset.mem_union_left
          exact Finset.mem_filter.mpr ⟨hj_range, hj1, lt_of_le_of_lt (Nat.mul_le_mul_left k hpow_le) hlo⟩
        · apply Finset.mem_union_right
          exact Finset.mem_filter.mpr ⟨hj_range, hj1, lt_trans hhi hlt_pow, le_trans hpow_le hxn⟩
      have hxB : x ∈ B j := Finset.mem_Ico.mpr ⟨hpow_le, by rwa [pow_succ'] at hlt_pow⟩
      let j' : J := ⟨j, hj_mem⟩
      let i : Fin (B j).card := (B j).equivFin ⟨x, hxB⟩
      have hval := congrArg (fun (c : Code) => (c j').1 i |>.val) hfg
      simpa [enc, j', i] using hval
    · simp only [record, if_neg hcond]
  have hT_fin : T.Finite := by
    have : Finite T := Finite.of_injective enc henc_inj
    exact Set.toFinite T
  have hcard_le : T.ncard ≤ ∏ j ∈ J, ((2 ^ j + R j).choose (R j)) := by
    have h1 : T.ncard = Nat.card T := (Set.ncard_def T).symm ▸ rfl
    have h2 : Nat.card T ≤ Fintype.card Code := by
      simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective enc henc_inj
    rw [h1]
    apply h2.trans_eq
    rw [Fintype.card_pi]
    simp_rw [card_hist_fin]
    rw [Finset.prod_coe_sort J (fun j => ((B j).card + R j).choose (R j))]
    apply Finset.prod_congr rfl
    intro j _
    have hBcard : (B j).card = 2 ^ j := by
      dsimp [B]
      rw [Nat.card_Ico]
      omega
    rw [hBcard]
  have hlog_le : Real.log (T.ncard : ℝ) ≤
      ∑ j ∈ J, Real.log (((2 ^ j + R j).choose (R j) : ℕ) : ℝ) := by
    have hcast : (T.ncard : ℝ) ≤ ∏ j ∈ J, (((2 ^ j + R j).choose (R j) : ℕ) : ℝ) := by
      simpa [Nat.cast_prod] using (Nat.cast_le (α := ℝ)).mpr hcard_le
    have hle := Real.log_le_log (by exact_mod_cast hT_pos) hcast
    rwa [Real.log_prod (fun j _ => by
      exact_mod_cast (Nat.choose_pos (Nat.le_add_left (R j) (2 ^ j))).ne')] at hle
  have hsplit : ∑ j ∈ J, Real.log (((2 ^ j + R j).choose (R j) : ℕ) : ℝ) ≤
      (∑ j ∈ J_low, Real.log (((2 ^ j + R j).choose (R j) : ℕ) : ℝ)) +
      (∑ j ∈ J_upper, Real.log (((2 ^ j + R j).choose (R j) : ℕ) : ℝ)) := by
    have hnonneg : ∀ j, 0 ≤ Real.log (((2 ^ j + R j).choose (R j) : ℕ) : ℝ) := fun j =>
      Real.log_nonneg (by exact_mod_cast Nat.choose_pos (Nat.le_add_left (R j) (2 ^ j)))
    have hui := Finset.sum_union_inter (s₁ := J_low) (s₂ := J_upper)
      (f := fun j => Real.log (((2 ^ j + R j).choose (R j) : ℕ) : ℝ))
    have hinter : 0 ≤ ∑ j ∈ J_low ∩ J_upper, Real.log (((2 ^ j + R j).choose (R j) : ℕ) : ℝ) :=
      Finset.sum_nonneg fun j _ => hnonneg j
    dsimp [J]
    linarith
  have hlow_sum : ∑ j ∈ J_low, Real.log (((2 ^ j + R j).choose (R j) : ℕ) : ℝ) ≤
      92 * Real.sqrt n / Real.sqrt k := by
    by_cases hne : J_low.Nonempty
    · let m := J_low.max' hne
      have hm_mem : m ∈ J_low := Finset.max'_mem J_low hne
      have hsub : J_low ⊆ Finset.range (m + 1) := fun j hj =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' J_low j hj))
      have h1 : ∑ j ∈ J_low, Real.log (((2 ^ j + R j).choose (R j) : ℕ) : ℝ) ≤
          ∑ j ∈ J_low, 23 * Real.sqrt (Real.sqrt n) * (Real.sqrt 2) ^ j := by
        apply Finset.sum_le_sum
        intro j hj
        obtain ⟨_, hj1, hj2⟩ := Finset.mem_filter.mp hj
        exact lower_block_log_le hn hk400 hj1 hj2
      have h2 : ∑ j ∈ J_low, (Real.sqrt 2) ^ j ≤ 4 * (Real.sqrt 2) ^ m := by
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
          (sum_sqrt_two_pow m)
      have hm_lt : k * 2 ^ m < n.sqrt := (Finset.mem_filter.mp hm_mem).2.2
      have hm_real : (k : ℝ) * (2 : ℝ) ^ m ≤ Real.sqrt n := by
        have hns : (n.sqrt : ℝ) ≤ Real.sqrt n :=
          Real.le_sqrt_of_sq_le (by simpa [pow_two] using (Nat.cast_le (α := ℝ)).mpr (Nat.sqrt_le n))
        exact (show (k : ℝ) * (2 : ℝ) ^ m ≤ (n.sqrt : ℝ) by exact_mod_cast hm_lt.le).trans hns
      have hm_pow : (Real.sqrt 2) ^ m ≤ Real.sqrt (Real.sqrt n) / Real.sqrt k := by
        have hsq : ((Real.sqrt 2) ^ m) ^ 2 ≤ (Real.sqrt (Real.sqrt n) / Real.sqrt k) ^ 2 := by
          rw [← pow_mul, mul_comm m 2, pow_mul, Real.sq_sqrt (by norm_num),
            div_pow, Real.sq_sqrt hsn_pos.le, Real.sq_sqrt hk_pos.le]
          exact (le_div_iff₀ hk_pos).mpr (by linarith)
        have hnonneg : 0 ≤ Real.sqrt (Real.sqrt n) / Real.sqrt k := by positivity
        nlinarith [sq_nonneg ((Real.sqrt 2) ^ m - Real.sqrt (Real.sqrt n) / Real.sqrt k)]
      have hmul : 23 * Real.sqrt (Real.sqrt n) * (4 * (Real.sqrt 2) ^ m) ≤
          92 * Real.sqrt n / Real.sqrt k := by
        have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm_pow (by norm_num : (0 : ℝ) ≤ 4))
          (by positivity : 0 ≤ 23 * Real.sqrt (Real.sqrt n))
        have h4 : 23 * Real.sqrt (Real.sqrt n) * (4 * (Real.sqrt (Real.sqrt n) / Real.sqrt k)) =
            92 * Real.sqrt n / Real.sqrt k := by
          have hsq : Real.sqrt (Real.sqrt n) * Real.sqrt (Real.sqrt n) = Real.sqrt n :=
            Real.mul_self_sqrt hsn_pos.le
          field_simp [Real.sqrt_pos.mpr hk_pos |>.ne']
          nlinarith
        linarith
      rw [← Finset.mul_sum] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans hmul)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      positivity
  have hup_sum : ∑ j ∈ J_upper, Real.log (((2 ^ j + R j).choose (R j) : ℕ) : ℝ) ≤
      221184 * Real.sqrt n / Real.sqrt k := by
    by_cases hne : J_upper.Nonempty
    · let m := J_upper.min' hne
      let M := J_upper.max' hne
      have hm_mem : m ∈ J_upper := Finset.min'_mem J_upper hne
      have hm_le_M : m ≤ M := Finset.min'_le J_upper M (Finset.max'_mem J_upper hne)
      have hsub : J_upper ⊆ Finset.Icc m M := fun j hj =>
        Finset.mem_Icc.mpr ⟨Finset.min'_le J_upper j hj, Finset.le_max' J_upper j hj⟩
      have h1 : ∑ j ∈ J_upper, Real.log (((2 ^ j + R j).choose (R j) : ℕ) : ℝ) ≤
          ∑ j ∈ J_upper, 27648 * Real.sqrt n * Real.sqrt (Real.sqrt n) * (1 / Real.sqrt 2) ^ j := by
        apply Finset.sum_le_sum
        intro j hj
        obtain ⟨_, hj1, hj2, _⟩ := Finset.mem_filter.mp hj
        exact upper_block_log_le hn hk400 hj1 hj2
      have hIcc : ∑ j ∈ Finset.Icc m M, (1 / Real.sqrt 2) ^ j ≤ 4 * (1 / Real.sqrt 2) ^ m := by
        have hbij : ∑ j ∈ Finset.Icc m M, (1 / Real.sqrt 2) ^ j =
            ∑ i ∈ Finset.range (M - m + 1), (1 / Real.sqrt 2) ^ (m + i) := by
          have hIcc_eq : Finset.Icc m M = Finset.Ico m (M + 1) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
          rw [hIcc_eq, Finset.sum_Ico_eq_sum_range]
          have hsub_eq : M + 1 - m = M - m + 1 := by omega
          rw [hsub_eq]
        rw [hbij]
        simp_rw [pow_add]
        rw [← Finset.mul_sum]
        have := mul_le_mul_of_nonneg_left (sum_inv_sqrt_two_pow (M - m))
          (by positivity : 0 ≤ (1 / Real.sqrt 2) ^ m)
        linarith
      have h2 : ∑ j ∈ J_upper, (1 / Real.sqrt 2) ^ j ≤ 4 * (1 / Real.sqrt 2) ^ m :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans hIcc
      have hm_gt : k * n.sqrt < 2 ^ (m + 1) := (Finset.mem_filter.mp hm_mem).2.2.1
      have hns_ge4 : 4 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
      have hsn_le_2ns : Real.sqrt n ≤ 2 * (n.sqrt : ℝ) := by
        have hlt : n < (n.sqrt + 1) ^ 2 := by simpa [pow_two] using Nat.lt_succ_sqrt n
        have h1' : Real.sqrt n ≤ (n.sqrt : ℝ) + 1 :=
          Real.sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast hlt.le⟩
        have hns4 : (4 : ℝ) ≤ (n.sqrt : ℝ) := by exact_mod_cast hns_ge4
        linarith
      have hm_real : (k : ℝ) * Real.sqrt n ≤ 4 * (2 : ℝ) ^ m := by
        have h1' : (k : ℝ) * (n.sqrt : ℝ) ≤ 2 * (2 : ℝ) ^ m := by
          have : k * n.sqrt ≤ 2 * 2 ^ m := by rw [pow_succ'] at hm_gt; omega
          exact_mod_cast this
        nlinarith [mul_le_mul_of_nonneg_left hsn_le_2ns hk_pos.le]
      have hm_pow : (1 / Real.sqrt 2) ^ m ≤ 2 / (Real.sqrt k * Real.sqrt (Real.sqrt n)) := by
        have hden : 0 < Real.sqrt k * Real.sqrt (Real.sqrt n) := by positivity
        have hsq : ((1 / Real.sqrt 2) ^ m) ^ 2 ≤ (2 / (Real.sqrt k * Real.sqrt (Real.sqrt n))) ^ 2 := by
          have hpow2 : ((1 / Real.sqrt 2) ^ m) ^ 2 = 1 / (2 : ℝ) ^ m := by
            rw [← pow_mul, mul_comm m 2, pow_mul, div_pow, one_pow, Real.sq_sqrt (by norm_num),
              div_pow, one_pow]
          rw [hpow2, div_pow, mul_pow, Real.sq_sqrt hk_pos.le, Real.sq_sqrt hsn_pos.le]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        nlinarith [sq_nonneg ((1 / Real.sqrt 2) ^ m - 2 / (Real.sqrt k * Real.sqrt (Real.sqrt n))),
          show 0 ≤ 2 / (Real.sqrt k * Real.sqrt (Real.sqrt n)) by positivity]
      have hmul : 27648 * Real.sqrt n * Real.sqrt (Real.sqrt n) * (4 * (1 / Real.sqrt 2) ^ m) ≤
          221184 * Real.sqrt n / Real.sqrt k := by
        have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm_pow (by norm_num : (0 : ℝ) ≤ 4))
          (by positivity : 0 ≤ 27648 * Real.sqrt n * Real.sqrt (Real.sqrt n))
        have h4 : 27648 * Real.sqrt n * Real.sqrt (Real.sqrt n) *
            (4 * (2 / (Real.sqrt k * Real.sqrt (Real.sqrt n)))) =
            221184 * Real.sqrt n / Real.sqrt k := by
          have hs4 : 0 < Real.sqrt (Real.sqrt n) := Real.sqrt_pos.mpr hsn_pos
          have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
          field_simp [hs4.ne', hsk.ne']
          ring
        linarith
      rw [← Finset.mul_sum] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans hmul)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      positivity
  have htotal : Real.log (T.ncard : ℝ) ≤ 221276 * Real.sqrt n / Real.sqrt k := by
    have h92 : 92 * Real.sqrt n / Real.sqrt k + 221184 * Real.sqrt n / Real.sqrt k =
        221276 * Real.sqrt n / Real.sqrt k := by ring
    linarith [hlog_le, hsplit, hlow_sum, hup_sum]
  have hdiv : Real.log (T.ncard : ℝ) / Real.sqrt n ≤ 221276 / Real.sqrt k := by
    rw [div_le_iff₀ hsn_pos]
    have : 221276 / Real.sqrt k * Real.sqrt n = 221276 * Real.sqrt n / Real.sqrt k := by ring
    linarith
  have hk_large : 221276 / Real.sqrt k ≤ ε := by
    have hk_ceil : ((221276 / ε) ^ 2 : ℝ) ≤ (k : ℝ) := by
      have h1 : Nat.ceil ((221276 / ε) ^ 2) ≤ k := le_trans (Nat.le_succ _) (le_max_right _ _)
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hsqrt_k : 221276 / ε ≤ Real.sqrt k := by
      rw [Real.le_sqrt (by positivity) hk_pos.le]
      exact hk_ceil
    have hsk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
    rw [div_le_iff₀ hsk_pos]
    have := (div_le_iff₀ hε).mp hsqrt_k
    linarith
  exact hdiv.trans hk_large

end OMA.Erdos733H2

theorem OMA.solution : OMA.R_Erdos733_erdos_733_variants_limit_exists_R2.H2 :=
  OMA.Erdos733H2.h2_proof
