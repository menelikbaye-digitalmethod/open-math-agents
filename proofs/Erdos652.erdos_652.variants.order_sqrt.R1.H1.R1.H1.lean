import OMAReductions.R_Erdos652_erdos_652_variants_order_sqrt_R1_H1_R1
import Mathlib

/-! General crossing inequality for the drawing in Erdős 652. The planar edge bound uses the grid proof by @JaviSoto. The adjacent-crossing
elimination and finite sampling use the merged Erdős 604 proof (commit 17e7e7fefa). The final comparison indexes the
oriented edge pairs and fills the smaller density range using linear planarization. -/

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

namespace OMA.Erdos604CrossingLemma

open Finset
open scoped Classical EuclideanGeometry

/- ### Part 3: Probabilistic Crossing Number Inequality (`Finset.powersetCard` averaging) -/

/-- A continuous curve drawing of a simple graph `(A, E)` in `ℝ²` with finite pairwise intersections
outside `A`. -/
private structure CurveDrawing (A : Finset (EuclideanSpace ℝ (Fin 2))) (E : Finset ℕ) where
  γ : ℕ → C(unitInterval, EuclideanSpace ℝ (Fin 2))
  hinj : ∀ i ∈ E, Function.Injective (γ i)
  h0 : ∀ i ∈ E, γ i 0 ∈ A
  h1 : ∀ i ∈ E, γ i 1 ∈ A
  hint : ∀ i ∈ E, ∀ t : unitInterval, 0 < t → t < 1 → γ i t ∉ A
  hsimple : Set.InjOn (fun i => ({γ i 0, γ i 1} : Finset (EuclideanSpace ℝ (Fin 2)))) (E : Set ℕ)
  hfin : ∀ i ∈ E, ∀ j ∈ E, i ≠ j →
    ((Set.range (γ i) ∩ Set.range (γ j)) \ (A : Set (EuclideanSpace ℝ (Fin 2)))).Finite

private noncomputable def totalCrossings {A : Finset (EuclideanSpace ℝ (Fin 2))} {E : Finset ℕ}
    (D : CurveDrawing A E) : ℕ :=
  ∑ i ∈ E, ∑ j ∈ E.erase i,
    ((Set.range (D.γ i) ∩ Set.range (D.γ j)) \ (A : Set (EuclideanSpace ℝ (Fin 2)))).ncard

private lemma curveDrawing_ends_ne {A : Finset (EuclideanSpace ℝ (Fin 2))} {E : Finset ℕ}
    (D : CurveDrawing A E) {i : ℕ} (hi : i ∈ E) : D.γ i 0 ≠ D.γ i 1 :=
  fun h => zero_ne_one (D.hinj i hi h)

/-- Restrict a `CurveDrawing` to a subset of edges `E' ⊆ E`. -/
private def CurveDrawing.restrictEdges {A : Finset (EuclideanSpace ℝ (Fin 2))} {E : Finset ℕ}
    (D : CurveDrawing A E) {E' : Finset ℕ} (hsub : E' ⊆ E) : CurveDrawing A E' :=
  { γ := D.γ
    hinj := fun i hi => D.hinj i (hsub hi)
    h0 := fun i hi => D.h0 i (hsub hi)
    h1 := fun i hi => D.h1 i (hsub hi)
    hint := fun i hi => D.hint i (hsub hi)
    hsimple := D.hsimple.mono hsub
    hfin := fun i hi j hj hne => D.hfin i (hsub hi) j (hsub hj) hne }

/-- Restrict a `CurveDrawing` to an induced vertex subset `S ⊆ A` (keeping edges with both
endpoints in `S`). -/
private def CurveDrawing.induce {A : Finset (EuclideanSpace ℝ (Fin 2))} {E : Finset ℕ}
    (D : CurveDrawing A E) (S : Finset (EuclideanSpace ℝ (Fin 2))) (hSA : S ⊆ A) :
    CurveDrawing S (E.filter (fun i => D.γ i 0 ∈ S ∧ D.γ i 1 ∈ S)) :=
  { γ := D.γ
    hinj := fun i hi => D.hinj i (Finset.mem_filter.mp hi).1
    h0 := fun i hi => (Finset.mem_filter.mp hi).2.1
    h1 := fun i hi => (Finset.mem_filter.mp hi).2.2
    hint := fun i hi t h0 h1 hm => D.hint i (Finset.mem_filter.mp hi).1 t h0 h1 (hSA hm)
    hsimple := D.hsimple.mono (Finset.filter_subset _ _)
    hfin := fun i hi j hj hne => by
      have hsub : (Set.range (D.γ i) ∩ Set.range (D.γ j)) \ (S : Set _) ⊆
          (Set.range (D.γ i) ∩ Set.range (D.γ j)) \ (A : Set _) ∪ (A : Set _) := by
        intro x hx; by_cases hxA : x ∈ (A : Set _)
        · exact Or.inr hxA
        · exact Or.inl ⟨hx.1, hxA⟩
      exact ((D.hfin i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hne).union
        A.finite_toSet).subset hsub }

/-- Deleting one edge from a crossing pair decreases `totalCrossings` by at least 2, giving the
linear crossing lower bound `E.card ≤ 3 * A.card + totalCrossings D / 2` from the planar bound. -/
private lemma linear_crossing_bound
    (hplanar : ∀ (A : Finset (EuclideanSpace ℝ (Fin 2))) (E : Finset ℕ) (D : CurveDrawing A E),
      totalCrossings D = 0 → E.card ≤ 3 * A.card)
    (A : Finset (EuclideanSpace ℝ (Fin 2))) (E : Finset ℕ) (D : CurveDrawing A E) :
    2 * E.card ≤ 6 * A.card + totalCrossings D := by
  classical
  -- Induction on E.card
  suffices h : ∀ (m : ℕ) (E' : Finset ℕ) (D' : CurveDrawing A E'),
      E'.card = m → 2 * E'.card ≤ 6 * A.card + totalCrossings D' from
    h E.card E D rfl
  intro m
  induction m with
  | zero => intro E' _ hm; omega
  | succ m ih =>
    intro E' D' hm
    by_cases hX0 : totalCrossings D' = 0
    · have := hplanar A E' D' hX0; omega
    · -- Find i ∈ E', j ∈ E'.erase i with crossing count ≥ 1
      have hpos : 0 < ∑ i ∈ E', ∑ j ∈ E'.erase i,
          ((Set.range (D'.γ i) ∩ Set.range (D'.γ j)) \ (A : Set _)).ncard := Nat.pos_of_ne_zero hX0
      obtain ⟨i₀, hi₀, hi₀_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hX0
      obtain ⟨j₀, hj₀, hj₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi₀_pos
      have hj₀E : j₀ ∈ E' := (Finset.mem_erase.mp hj₀).2
      have hij : j₀ ≠ i₀ := (Finset.mem_erase.mp hj₀).1
      let D'' := D'.restrictEdges (Finset.erase_subset i₀ E')
      have hcard'' : (E'.erase i₀).card = m := by rw [Finset.card_erase_of_mem hi₀, hm]; omega
      have hih := ih (E'.erase i₀) D'' hcard''
      -- Compare totalCrossings D' vs totalCrossings D''
      let c (i j : ℕ) : ℕ :=
        ((Set.range (D'.γ i) ∩ Set.range (D'.γ j)) \ (A : Set _)).ncard
      have hc_symm : ∀ i j, c i j = c j i := fun i j => by
        dsimp only [c]; rw [Set.inter_comm]
      have hX_split : totalCrossings D'' + 2 ≤ totalCrossings D' := by
        have h1 : totalCrossings D' =
            (∑ j ∈ E'.erase i₀, c i₀ j) + ∑ i ∈ E'.erase i₀, ∑ j ∈ E'.erase i, c i j := by
          dsimp only [totalCrossings, c]
          exact (Finset.add_sum_erase E' (fun i => ∑ j ∈ E'.erase i, c i j) hi₀).symm
        have h2 : ∑ i ∈ E'.erase i₀, ∑ j ∈ E'.erase i, c i j =
            (∑ i ∈ E'.erase i₀, c i i₀) + totalCrossings D'' := by
          dsimp only [totalCrossings, D'', CurveDrawing.restrictEdges, c]
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i hi
          have hi₀_in : i₀ ∈ E'.erase i := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1.symm, hi₀⟩
          rw [← Finset.add_sum_erase (E'.erase i) (fun j => c i j) hi₀_in]
          congr 2; ext j; simp only [Finset.mem_erase]; tauto
        have hj₀_pos : 1 ≤ c i₀ j₀ := Nat.pos_of_ne_zero hj₀_ne
        have hc1 : 1 ≤ ∑ j ∈ E'.erase i₀, c i₀ j :=
          hj₀_pos.trans (Finset.single_le_sum (f := fun j => c i₀ j) (fun _ _ => Nat.zero_le _) hj₀)
        have hc2 : 1 ≤ ∑ i ∈ E'.erase i₀, c i i₀ := by
          have hle := Finset.single_le_sum (f := fun i => c i i₀) (fun _ _ => Nat.zero_le _) hj₀
          rw [hc_symm] at hle
          exact hj₀_pos.trans hle
        omega
      rw [hcard''] at hih
      omega

/-- Exact count of `m`-subsets of `A` containing a fixed `k`-subset `T ⊆ A`. -/
private lemma card_powersetCard_superset {α : Type*} [DecidableEq α]
    (A T : Finset α) (hTA : T ⊆ A) {m : ℕ} (hTm : T.card ≤ m) :
    ((A.powersetCard m).filter (fun S => T ⊆ S)).card = (A.card - T.card).choose (m - T.card) := by
  have hbij : ((A.powersetCard m).filter (fun S => T ⊆ S)).card =
      ((A \ T).powersetCard (m - T.card)).card := by
    refine Finset.card_bij (fun S _ => S \ T) ?_ ?_ ?_
    · intro S hS
      have hS' := Finset.mem_filter.mp hS
      have hSp := Finset.mem_powersetCard.mp hS'.1
      refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hSp.1 (le_refl T), ?_⟩
      have := Finset.card_sdiff_add_card_eq_card hS'.2
      omega
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 := (Finset.mem_filter.mp hS₁).2
      have h2 := (Finset.mem_filter.mp hS₂).2
      rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, heq]
    · intro U hU
      have hUp := Finset.mem_powersetCard.mp hU
      have hdisj : Disjoint U T := Finset.disjoint_sdiff.symm.mono_left hUp.1
      refine ⟨U ∪ T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.union_subset (hUp.1.trans Finset.sdiff_subset) hTA, ?_⟩,
        Finset.subset_union_right⟩, ?_⟩
      · rw [Finset.card_union_of_disjoint hdisj, hUp.2]; omega
      · rw [Finset.union_sdiff_cancel_right hdisj]
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset hTA]

/-- Probabilistic Crossing Number Inequality: given the planar bound `E.card ≤ 3 * A.card`
and adjacent-crossing elimination, we obtain `E.card ≤ 24 * A.card ∨ E.card ^ 3 ≤ 1024 * A.card ^ 2 * X`. -/
private lemma crossing_lemma_of_planar_and_no_adj
    (hplanar : ∀ (A : Finset (EuclideanSpace ℝ (Fin 2))) (E : Finset ℕ) (D : CurveDrawing A E),
      totalCrossings D = 0 → E.card ≤ 3 * A.card)
    (hno_adj : ∀ (A : Finset (EuclideanSpace ℝ (Fin 2))) (E : Finset ℕ) (D : CurveDrawing A E),
      ∃ D' : CurveDrawing A E,
        totalCrossings D' ≤ totalCrossings D ∧
        ∀ i ∈ E, ∀ j ∈ E, i ≠ j →
          (D'.γ i 0 = D'.γ j 0 ∨ D'.γ i 0 = D'.γ j 1 ∨ D'.γ i 1 = D'.γ j 0 ∨ D'.γ i 1 = D'.γ j 1) →
          (Set.range (D'.γ i) ∩ Set.range (D'.γ j)) \ (A : Set _) = ∅)
    (A : Finset (EuclideanSpace ℝ (Fin 2))) (E : Finset ℕ) (D : CurveDrawing A E) :
    E.card ≤ 24 * A.card ∨ E.card ^ 3 ≤ 1024 * A.card ^ 2 * totalCrossings D := by
  classical
  by_cases hlin : E.card ≤ 24 * A.card
  · exact Or.inl hlin
  right
  obtain ⟨D', hXle, hNoAdj⟩ := hno_adj A E D
  set n := A.card
  set e := E.card
  set X' := totalCrossings D'
  -- Since simple graph has e ≤ n*(n-1)/2 and 24*n < e, we get 49 ≤ n!
  have he_le_pairs : 2 * e ≤ n * (n - 1) := by
    have hmap : E.card ≤ (A.powersetCard 2).card := by
      have hinj := D'.hsimple
      rw [← Finset.card_image_of_injOn hinj]
      apply Finset.card_le_card
      intro P hP
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hP
      refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair (curveDrawing_ends_ne D' hi)⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact D'.h0 i hi
      · exact D'.h1 i hi
    rw [Finset.card_powersetCard, Nat.choose_two_right] at hmap
    change e ≤ n * (n - 1) / 2 at hmap
    have hdiv : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    omega
  have hn_ge49 : 49 ≤ n := by
    by_contra h
    have hmul : n * (n - 1) ≤ n * 48 := Nat.mul_le_mul_left n (by omega)
    omega
  -- Choose m = (6 * n * n) / e + 2; check 4 ≤ m ≤ n
  set m : ℕ := (6 * n * n) / e + 2
  have hm_ge4 : 4 ≤ m := by
    have h1 : 2 * e ≤ n * n := he_le_pairs.trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
    have h2 : 2 ≤ (6 * n * n) / e := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      nlinarith
    omega
  have hm_le_n : m ≤ n := by
    have hdiv : (6 * n * n) / e ≤ n / 4 := by
      have h1 : (6 * n * n) / e * e ≤ 6 * n * n := Nat.div_mul_le_self _ _
      have h2 : 24 * n < e := by omega
      have h3 : (6 * n * n) / e * (24 * n) ≤ 6 * n * n := (Nat.mul_le_mul_left _ h2.le).trans h1
      have h4 : (6 * n * n) / e * 4 ≤ n := by nlinarith
      omega
    omega
  -- Average the linear bound over all S ∈ A.powersetCard m!
  let c' (i j : ℕ) : ℕ :=
    ((Set.range (D'.γ i) ∩ Set.range (D'.γ j)) \ (A : Set _)).ncard
  have hind_cross_eq : ∀ (S : Finset (EuclideanSpace ℝ (Fin 2))) (hS : S ∈ A.powersetCard m),
      totalCrossings (D'.induce S (Finset.mem_powersetCard.mp hS).1) =
      ∑ i ∈ E.filter (fun i => D'.γ i 0 ∈ S ∧ D'.γ i 1 ∈ S),
        ∑ j ∈ (E.filter (fun i => D'.γ i 0 ∈ S ∧ D'.γ i 1 ∈ S)).erase i, c' i j := by
    intro S hS
    have hSA : S ⊆ A := (Finset.mem_powersetCard.mp hS).1
    dsimp only [totalCrossings, CurveDrawing.induce, c']
    apply Finset.sum_congr rfl; intro i hi
    apply Finset.sum_congr rfl; intro j hj
    have hiE := (Finset.mem_filter.mp hi).1
    have hjE := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).1
    -- For i, j with endpoints in S, any point of range (γ i) ∩ range (γ j) in A MUST be an endpoint, hence in S!
    congr 1; ext x
    simp only [Set.mem_sdiff, Set.mem_inter_iff, Finset.mem_coe]
    constructor
    · rintro ⟨⟨⟨t₁, rfl⟩, ⟨t₂, h2⟩⟩, hxS⟩
      refine ⟨⟨⟨t₁, rfl⟩, ⟨t₂, h2⟩⟩, fun hxA => hxS ?_⟩
      by_cases h0 : t₁ = 0
      · subst h0; exact (Finset.mem_filter.mp hi).2.1
      · by_cases h1 : t₁ = 1
        · subst h1; exact (Finset.mem_filter.mp hi).2.2
        · exfalso
          exact D'.hint i hiE t₁ (lt_of_le_of_ne t₁.2.1 (Ne.symm h0))
            (lt_of_le_of_ne t₁.2.2 h1) hxA
    · rintro ⟨hmem, hxA⟩
      exact ⟨hmem, fun hxS => hxA (hSA hxS)⟩
  have hper_S : ∀ S ∈ A.powersetCard m,
      2 * (E.filter (fun i => D'.γ i 0 ∈ S ∧ D'.γ i 1 ∈ S)).card ≤
      6 * m + ∑ i ∈ E.filter (fun i => D'.γ i 0 ∈ S ∧ D'.γ i 1 ∈ S),
        ∑ j ∈ (E.filter (fun i => D'.γ i 0 ∈ S ∧ D'.γ i 1 ∈ S)).erase i, c' i j := by
    intro S hS
    have hSA := (Finset.mem_powersetCard.mp hS).1
    have hSc := (Finset.mem_powersetCard.mp hS).2
    have hlinS := linear_crossing_bound hplanar S _ (D'.induce S hSA)
    rw [hSc, hind_cross_eq S hS] at hlinS
    exact hlinS
  have havg := Finset.sum_le_sum hper_S
  -- LHS = 2 * e * (n - 2).choose (m - 2)
  have hlhs : ∑ S ∈ A.powersetCard m, 2 * (E.filter (fun i => D'.γ i 0 ∈ S ∧ D'.γ i 1 ∈ S)).card =
      2 * e * (n - 2).choose (m - 2) := by
    rw [← Finset.mul_sum]
    have hswap : ∑ S ∈ A.powersetCard m, (E.filter (fun i => D'.γ i 0 ∈ S ∧ D'.γ i 1 ∈ S)).card =
        ∑ i ∈ E, ((A.powersetCard m).filter (fun S => ({D'.γ i 0, D'.γ i 1} : Finset _) ⊆ S)).card := by
      calc ∑ S ∈ A.powersetCard m, (E.filter (fun i => D'.γ i 0 ∈ S ∧ D'.γ i 1 ∈ S)).card
          = ∑ S ∈ A.powersetCard m, ∑ i ∈ E, if D'.γ i 0 ∈ S ∧ D'.γ i 1 ∈ S then 1 else 0 := by
            apply Finset.sum_congr rfl; intro S _; rw [Finset.card_filter]
        _ = ∑ i ∈ E, ∑ S ∈ A.powersetCard m, if D'.γ i 0 ∈ S ∧ D'.γ i 1 ∈ S then 1 else 0 := Finset.sum_comm
        _ = _ := by
            apply Finset.sum_congr rfl; intro i _
            rw [← Finset.card_filter]
            congr 1; ext S
            simp only [Finset.mem_filter, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    rw [hswap]
    have hconst : ∑ i ∈ E, ((A.powersetCard m).filter (fun S => ({D'.γ i 0, D'.γ i 1} : Finset _) ⊆ S)).card =
        ∑ _i ∈ E, (n - 2).choose (m - 2) := by
      apply Finset.sum_congr rfl; intro i hi
      have hsub : ({D'.γ i 0, D'.γ i 1} : Finset _) ⊆ A := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl; exact D'.h0 i hi; exact D'.h1 i hi
      have hcard2 : ({D'.γ i 0, D'.γ i 1} : Finset _).card = 2 := Finset.card_pair (curveDrawing_ends_ne D' hi)
      rw [card_powersetCard_superset A _ hsub (by omega), hcard2]
    rw [hconst, Finset.sum_const, smul_eq_mul]; ring
  -- RHS = 6 * m * n.choose m + X' * (n - 4).choose (m - 4)
  have hrhs : ∑ S ∈ A.powersetCard m,
      (6 * m + ∑ i ∈ E.filter (fun i => D'.γ i 0 ∈ S ∧ D'.γ i 1 ∈ S),
        ∑ j ∈ (E.filter (fun i => D'.γ i 0 ∈ S ∧ D'.γ i 1 ∈ S)).erase i, c' i j) =
      6 * m * n.choose m + X' * (n - 4).choose (m - 4) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_powersetCard, smul_eq_mul, mul_comm (n.choose m)]
    congr 1
    have hswap : ∑ S ∈ A.powersetCard m,
        ∑ i ∈ E.filter (fun i => D'.γ i 0 ∈ S ∧ D'.γ i 1 ∈ S),
          ∑ j ∈ (E.filter (fun i => D'.γ i 0 ∈ S ∧ D'.γ i 1 ∈ S)).erase i, c' i j =
        ∑ i ∈ E, ∑ j ∈ E.erase i,
          ((A.powersetCard m).filter (fun S =>
            ({D'.γ i 0, D'.γ i 1, D'.γ j 0, D'.γ j 1} : Finset _) ⊆ S)).card * c' i j := by
      calc ∑ S ∈ A.powersetCard m,
            ∑ i ∈ E.filter (fun i => D'.γ i 0 ∈ S ∧ D'.γ i 1 ∈ S),
              ∑ j ∈ (E.filter (fun i => D'.γ i 0 ∈ S ∧ D'.γ i 1 ∈ S)).erase i, c' i j
          = ∑ S ∈ A.powersetCard m, ∑ i ∈ E, ∑ j ∈ E.erase i,
              if ({D'.γ i 0, D'.γ i 1, D'.γ j 0, D'.γ j 1} : Finset _) ⊆ S then c' i j else 0 := by
            apply Finset.sum_congr rfl; intro S _
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl; intro i _
            by_cases hiS : D'.γ i 0 ∈ S ∧ D'.γ i 1 ∈ S
            · rw [if_pos hiS]
              have hfeq : (E.filter (fun i => D'.γ i 0 ∈ S ∧ D'.γ i 1 ∈ S)).erase i =
                  (E.erase i).filter (fun j => D'.γ j 0 ∈ S ∧ D'.γ j 1 ∈ S) := by
                ext j; simp only [Finset.mem_erase, Finset.mem_filter]; tauto
              rw [hfeq, Finset.sum_filter]
              apply Finset.sum_congr rfl; intro j _
              simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, hiS.1, hiS.2, true_and]
            · rw [if_neg hiS]
              symm; apply Finset.sum_eq_zero; intro j _
              rw [if_neg]; simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]; tauto
        _ = ∑ i ∈ E, ∑ S ∈ A.powersetCard m, ∑ j ∈ E.erase i,
              if ({D'.γ i 0, D'.γ i 1, D'.γ j 0, D'.γ j 1} : Finset _) ⊆ S then c' i j else 0 := Finset.sum_comm
        _ = ∑ i ∈ E, ∑ j ∈ E.erase i, ∑ S ∈ A.powersetCard m,
              if ({D'.γ i 0, D'.γ i 1, D'.γ j 0, D'.γ j 1} : Finset _) ⊆ S then c' i j else 0 := by
            apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
        _ = _ := by
            apply Finset.sum_congr rfl; intro i _
            apply Finset.sum_congr rfl; intro j _
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    rw [hswap]
    have hterm : ∑ i ∈ E, ∑ j ∈ E.erase i,
        ((A.powersetCard m).filter (fun S =>
          ({D'.γ i 0, D'.γ i 1, D'.γ j 0, D'.γ j 1} : Finset _) ⊆ S)).card * c' i j =
        ∑ i ∈ E, ∑ j ∈ E.erase i, (n - 4).choose (m - 4) * c' i j := by
      apply Finset.sum_congr rfl; intro i hi
      apply Finset.sum_congr rfl; intro j hj
      by_cases hc0 : c' i j = 0
      · simp [hc0]
      · have hjE := (Finset.mem_erase.mp hj).2
        have hij := (Finset.mem_erase.mp hj).1
        -- Since c' i j ≠ 0 and D' has no adjacent crossings, all 4 endpoints are pairwise distinct!
        have hdisj : ¬ (D'.γ i 0 = D'.γ j 0 ∨ D'.γ i 0 = D'.γ j 1 ∨ D'.γ i 1 = D'.γ j 0 ∨ D'.γ i 1 = D'.γ j 1) := by
          intro hadj
          have hemp := hNoAdj i hi j hjE hij.symm hadj
          apply hc0
          dsimp only [c']
          rw [hemp, Set.ncard_empty]
        push Not at hdisj
        have hne_i := curveDrawing_ends_ne D' hi
        have hne_j := curveDrawing_ends_ne D' hjE
        have hcard4 : ({D'.γ i 0, D'.γ i 1, D'.γ j 0, D'.γ j 1} : Finset _).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hne_j]
          · simp [hdisj.2.2.1, hdisj.2.2.2]
          · simp [hne_i, hdisj.1, hdisj.2.1]
        have hsub4 : ({D'.γ i 0, D'.γ i 1, D'.γ j 0, D'.γ j 1} : Finset _) ⊆ A := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact D'.h0 i hi
          · exact D'.h1 i hi
          · exact D'.h0 j hjE
          · exact D'.h1 j hjE
        rw [card_powersetCard_superset A _ hsub4 (by omega), hcard4]
    rw [hterm]
    simp_rw [← Finset.mul_sum]
    rw [mul_comm]; rfl
  rw [hlhs, hrhs] at havg
  -- Eliminate binomial coefficients cleanly!
  -- Multiply havg by m * (m - 1) * (n - 2) * (n - 3)
  have hC1 : n.choose m * m * (m - 1) = n * (n - 1) * (n - 2).choose (m - 2) := by
    have ha : n.choose m * m = n * (n - 1).choose (m - 1) := by
      have := Nat.add_one_mul_choose_eq (n - 1) (m - 1)
      rw [show n - 1 + 1 = n by omega, show m - 1 + 1 = m by omega] at this; linarith
    have hb : (n - 1).choose (m - 1) * (m - 1) = (n - 1) * (n - 2).choose (m - 2) := by
      have := Nat.add_one_mul_choose_eq (n - 2) (m - 2)
      rw [show n - 2 + 1 = n - 1 by omega, show m - 2 + 1 = m - 1 by omega] at this; linarith
    calc n.choose m * m * (m - 1) = n * ((n - 1).choose (m - 1) * (m - 1)) := by rw [ha]; ring
      _ = n * ((n - 1) * (n - 2).choose (m - 2)) := by rw [hb]
      _ = _ := by ring
  have hC2 : (n - 2).choose (m - 2) * (m - 2) * (m - 3) = (n - 2) * (n - 3) * (n - 4).choose (m - 4) := by
    have ha : (n - 2).choose (m - 2) * (m - 2) = (n - 2) * (n - 3).choose (m - 3) := by
      have := Nat.add_one_mul_choose_eq (n - 3) (m - 3)
      rw [show n - 3 + 1 = n - 2 by omega, show m - 3 + 1 = m - 2 by omega] at this; linarith
    have hb : (n - 3).choose (m - 3) * (m - 3) = (n - 3) * (n - 4).choose (m - 4) := by
      have := Nat.add_one_mul_choose_eq (n - 4) (m - 4)
      rw [show n - 4 + 1 = n - 3 by omega, show m - 4 + 1 = m - 3 by omega] at this; linarith
    calc (n - 2).choose (m - 2) * (m - 2) * (m - 3)
        = (n - 2) * ((n - 3).choose (m - 3) * (m - 3)) := by rw [ha]; ring
      _ = (n - 2) * ((n - 3) * (n - 4).choose (m - 4)) := by rw [hb]
      _ = _ := by ring
  have hposC : 0 < (n - 2).choose (m - 2) := Nat.choose_pos (by omega)
  have hmul := Nat.mul_le_mul_left ((m - 1) * (n - 2) * (n - 3)) havg
  have hkey : (n - 2).choose (m - 2) * (2 * e * (m - 1) * (n - 2) * (n - 3)) ≤
      (n - 2).choose (m - 2) * (6 * n * (n - 1) * (n - 2) * (n - 3) +
        X' * (m - 1) * (m - 2) * (m - 3)) := by
    calc (n - 2).choose (m - 2) * (2 * e * (m - 1) * (n - 2) * (n - 3))
        = (m - 1) * (n - 2) * (n - 3) * (2 * e * (n - 2).choose (m - 2)) := by ring
      _ ≤ (m - 1) * (n - 2) * (n - 3) * (6 * m * n.choose m + X' * (n - 4).choose (m - 4)) := hmul
      _ = 6 * (n.choose m * m * (m - 1)) * (n - 2) * (n - 3) +
          X' * (m - 1) * ((n - 2) * (n - 3) * (n - 4).choose (m - 4)) := by ring
      _ = 6 * (n * (n - 1) * (n - 2).choose (m - 2)) * (n - 2) * (n - 3) +
          X' * (m - 1) * ((n - 2).choose (m - 2) * (m - 2) * (m - 3)) := by rw [hC1, ← hC2]
      _ = _ := by ring
  have hlin2 : 2 * e * (m - 1) * (n - 2) * (n - 3) ≤
      6 * n * (n - 1) * (n - 2) * (n - 3) + X' * (m - 1) * (m - 2) * (m - 3) :=
    Nat.le_of_mul_le_mul_left hkey hposC
  -- Since m - 1 = 6*n*n/e + 1 > 6*n*n/e, we have e * (m - 1) ≥ 6 * n * n!
  have hem1 : 6 * n * n ≤ e * (m - 1) := by
    have hdiv := Nat.div_add_mod (6 * n * n) e
    have hmod : (6 * n * n) % e < e := Nat.mod_lt _ (by omega)
    have hm1 : m - 1 = (6 * n * n) / e + 1 := by omega
    rw [hm1]; nlinarith
  have hm_ub : m * e ≤ 8 * n * n := by
    have h1 : (6 * n * n) / e * e ≤ 6 * n * n := Nat.div_mul_le_self _ _
    have h2 : 2 * e ≤ n * n := he_le_pairs.trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
    have hm_eq : m = (6 * n * n) / e + 2 := rfl
    rw [hm_eq, Nat.add_mul]
    nlinarith only [h1, h2]
  -- From hlin2: e * (m - 1) * (n - 2) * (n - 3) ≤ X' * (m - 1) * (m - 2) * (m - 3)
  have hstep1 : e * (m - 1) * (n - 2) * (n - 3) ≤ X' * (m - 1) * (m - 2) * (m - 3) := by
    have h6 : 6 * n * (n - 1) * (n - 2) * (n - 3) ≤ e * (m - 1) * (n - 2) * (n - 3) := by
      have : 6 * n * (n - 1) ≤ e * (m - 1) :=
        (Nat.mul_le_mul_left (6 * n) (Nat.sub_le n 1)).trans hem1
      exact Nat.mul_le_mul_right (n - 3) (Nat.mul_le_mul_right (n - 2) this)
    have h2e : 2 * e * (m - 1) * (n - 2) * (n - 3) =
        e * (m - 1) * (n - 2) * (n - 3) + e * (m - 1) * (n - 2) * (n - 3) := by ring
    omega
  have hstep2 : e * (n - 2) * (n - 3) ≤ X' * (m - 2) * (m - 3) := by
    have hpos_m1 : 0 < m - 1 := by omega
    have hrew : (m - 1) * (e * (n - 2) * (n - 3)) ≤ (m - 1) * (X' * (m - 2) * (m - 3)) := by
      nlinarith only [hstep1]
    exact Nat.le_of_mul_le_mul_left hrew hpos_m1
  have hstep3 : e * (n - 2) * (n - 3) ≤ X' * m * m := by
    have : (m - 2) * (m - 3) ≤ m * m := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
    nlinarith only [hstep2, this]
  -- Multiply by e^2: e^3 * (n-2)*(n-3) ≤ X' * (m*e)^2 ≤ X' * 64 * n^4
  have hstep4 : e ^ 3 * ((n - 2) * (n - 3)) ≤ X' * (64 * n ^ 4) := by
    have hm2 : (m * e) ^ 2 ≤ (8 * n * n) ^ 2 := Nat.pow_le_pow_left hm_ub 2
    calc e ^ 3 * ((n - 2) * (n - 3)) = e ^ 2 * (e * (n - 2) * (n - 3)) := by ring
      _ ≤ e ^ 2 * (X' * m * m) := Nat.mul_le_mul_left (e ^ 2) hstep3
      _ = X' * (m * e) ^ 2 := by ring
      _ ≤ X' * (8 * n * n) ^ 2 := Nat.mul_le_mul_left X' hm2
      _ = X' * (64 * n ^ 4) := by ring
  -- Since n ≥ 49, 2 * (n-2)*(n-3) ≥ n^2 (in fact 16 * (n-2)*(n-3) ≥ n^2 trivially!)
  have hn2 : n ^ 2 ≤ 2 * ((n - 2) * (n - 3)) := by
    zify [show 2 ≤ n by omega, show 3 ≤ n by omega]
    nlinarith only [hn_ge49]
  have hfinal : e ^ 3 * n ^ 2 ≤ (1024 * n ^ 2 * X') * n ^ 2 := by
    calc e ^ 3 * n ^ 2 ≤ e ^ 3 * (2 * ((n - 2) * (n - 3))) := Nat.mul_le_mul_left _ hn2
      _ = 2 * (e ^ 3 * ((n - 2) * (n - 3))) := by ring
      _ ≤ 2 * (X' * (64 * n ^ 4)) := Nat.mul_le_mul_left 2 hstep4
      _ = 128 * (n ^ 4 * X') := by ring
      _ ≤ 1024 * (n ^ 4 * X') := Nat.mul_le_mul_right _ (by omega)
      _ = (1024 * n ^ 2 * X') * n ^ 2 := by ring
  have hX'_final : e ^ 3 ≤ 1024 * n ^ 2 * X' :=
    Nat.le_of_mul_le_mul_right hfinal (by nlinarith only [hn_ge49])
  exact hX'_final.trans (Nat.mul_le_mul_left (1024 * n ^ 2) hXle)

private def seg2 (a b : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = (1 - t) • a + t • b}

private def oseg2 (a b : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∃ t : ℝ, 0 < t ∧ t < 1 ∧ x = (1 - t) • a + t • b}

private lemma dist_seg2_le {a b p : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (ha : dist a p ≤ r) (hb : dist b p ≤ r) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ seg2 a b) :
    dist x p ≤ r := by
  rcases hx with ⟨t, ht0, ht1, rfl⟩
  rw [dist_eq_norm] at ha hb ⊢
  have heq : (1 - t) • a + t • b - p = (1 - t) • (a - p) + t • (b - p) := by
    simp only [smul_sub, sub_smul, one_smul]; abel
  rw [heq]
  calc ‖(1 - t) • (a - p) + t • (b - p)‖
      ≤ ‖(1 - t) • (a - p)‖ + ‖t • (b - p)‖ := norm_add_le _ _
    _ = (1 - t) * ‖a - p‖ + t * ‖b - p‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
    _ ≤ (1 - t) * r + t * r := by nlinarith
    _ = r := by ring

private lemma exists_pos_dist_of_disjoint_compact
    {K₁ K₂ : Set (EuclideanSpace ℝ (Fin 2))}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hdisj : Disjoint K₁ K₂) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ K₁, ∀ y ∈ K₂, d ≤ dist x y := by
  by_cases h1 : K₁.Nonempty
  · by_cases h2 : K₂.Nonempty
    · have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => dist p.1 p.2) :=
        continuous_fst.dist continuous_snd
      obtain ⟨⟨x₀, y₀⟩, hmem, hmin⟩ :=
        (hK₁.prod hK₂).exists_isMinOn (h1.prod h2) hcont.continuousOn
      have hne : x₀ ≠ y₀ := fun h => by
        subst h
        exact Set.disjoint_left.mp hdisj hmem.1 hmem.2
      refine ⟨dist x₀ y₀, dist_pos.mpr hne, fun x hx y hy => ?_⟩
      exact isMinOn_iff.mp hmin (x, y) ⟨hx, hy⟩
    · rw [Set.not_nonempty_iff_eq_empty] at h2
      subst h2; exact ⟨1, one_pos, fun _ _ _ hy => hy.elim⟩
  · rw [Set.not_nonempty_iff_eq_empty] at h1
    subst h1; exact ⟨1, one_pos, fun _ hx => hx.elim⟩

/- ### Part 5: Adjacent-Crossing Elimination (`exists_no_adj_crossing`) -/

private lemma norm_sq_eq_coords (w : EuclideanSpace ℝ (Fin 2)) :
    ‖w‖ ^ 2 = (w 0) ^ 2 + (w 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.norm_eq_abs]

private lemma sphere_not_mem_oseg2 {p a b x : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hr : 0 < r) (ha : dist a p = r) (hb : dist b p = r) (hab : a ≠ b) (hx : x ∈ oseg2 a b) :
    dist x p < r := by
  rcases hx with ⟨t, ht0, ht1, rfl⟩
  rw [dist_eq_norm] at ha hb ⊢
  have hdiff_ne : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hdiff_pos : 0 < ‖a - b‖ ^ 2 := by positivity
  have heq : (1 - t) • a + t • b - p = (1 - t) • (a - p) + t • (b - p) := by
    simp only [smul_sub, sub_smul, one_smul]; abel
  have hsq : ‖(1 - t) • a + t • b - p‖ ^ 2 =
      (1 - t) * ‖a - p‖ ^ 2 + t * ‖b - p‖ ^ 2 - t * (1 - t) * ‖a - b‖ ^ 2 := by
    rw [heq, norm_sq_eq_coords, norm_sq_eq_coords, norm_sq_eq_coords, norm_sq_eq_coords]
    have h0 : ((1 - t) • (a - p) + t • (b - p)) 0 = (1 - t) * (a 0 - p 0) + t * (b 0 - p 0) := by simp
    have h1 : ((1 - t) • (a - p) + t • (b - p)) 1 = (1 - t) * (a 1 - p 1) + t * (b 1 - p 1) := by simp
    have ha0 : (a - p) 0 = a 0 - p 0 := rfl
    have ha1 : (a - p) 1 = a 1 - p 1 := rfl
    have hb0 : (b - p) 0 = b 0 - p 0 := rfl
    have hb1 : (b - p) 1 = b 1 - p 1 := rfl
    have hab0 : (a - b) 0 = a 0 - b 0 := rfl
    have hab1 : (a - b) 1 = a 1 - b 1 := rfl
    rw [h0, h1, ha0, ha1, hb0, hb1, hab0, hab1]; ring
  have hlt_sq : ‖(1 - t) • a + t • b - p‖ ^ 2 < r ^ 2 := by
    rw [hsq, ha, hb]
    have hprod : 0 < t * (1 - t) * ‖a - b‖ ^ 2 := mul_pos (mul_pos ht0 (by linarith)) hdiff_pos
    nlinarith
  nlinarith [norm_nonneg ((1 - t) • a + t • b - p)]

private lemma sphere_inter_seg2 {p a b x : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hr : 0 < r) (ha : dist a p = r) (hb : dist b p = r) (hab : a ≠ b)
    (hx : x ∈ seg2 a b) (hdx : dist x p = r) : x = a ∨ x = b := by
  rcases hx with ⟨t, ht0, ht1, rfl⟩
  by_cases h0 : t = 0
  · left; subst h0; simp
  · by_cases h1 : t = 1
    · right; subst h1; simp
    · exfalso
      have hlt := sphere_not_mem_oseg2 hr ha hb hab ⟨t, lt_of_le_of_ne ht0 (Ne.symm h0),
        lt_of_le_of_ne ht1 h1, rfl⟩
      linarith

private lemma four_point_circle_chords {p a₁ b₁ a₂ b₂ : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hr : 0 < r)
    (ha₁ : dist a₁ p = r) (hb₁ : dist b₁ p = r) (ha₂ : dist a₂ p = r) (hb₂ : dist b₂ p = r)
    (h12 : a₁ ≠ b₁) (h13 : a₁ ≠ a₂) (h14 : a₁ ≠ b₂)
    (h23 : b₁ ≠ a₂) (h24 : b₁ ≠ b₂) (h34 : a₂ ≠ b₂) :
    seg2 a₁ b₁ ∩ seg2 a₂ b₂ = ∅ ∨ seg2 a₁ b₂ ∩ seg2 a₂ b₁ = ∅ := by
  by_contra hboth
  push Not at hboth
  obtain ⟨⟨x, hx1, hx2⟩, ⟨y, hy1, hy2⟩⟩ := hboth
  have hopen : ∀ (u v w z q : EuclideanSpace ℝ (Fin 2)),
      dist u p = r → dist v p = r → dist w p = r → dist z p = r →
      u ≠ v → w ≠ z → u ≠ w → u ≠ z → v ≠ w → v ≠ z →
      q ∈ seg2 u v → q ∈ seg2 w z → q ∈ oseg2 u v ∧ q ∈ oseg2 w z := by
    intro u v w z q hu hv hw hz huv hwz huw huz hvw hvz hq1 hq2
    have hq_not_uv : q ≠ u ∧ q ≠ v := by
      constructor
      · rintro rfl
        rcases sphere_inter_seg2 hr hw hz hwz hq2 hu with rfl | rfl
        · exact huw rfl
        · exact huz rfl
      · rintro rfl
        rcases sphere_inter_seg2 hr hw hz hwz hq2 hv with rfl | rfl
        · exact hvw rfl
        · exact hvz rfl
    have hq_not_wz : q ≠ w ∧ q ≠ z := by
      constructor
      · rintro rfl
        rcases sphere_inter_seg2 hr hu hv huv hq1 hw with rfl | rfl
        · exact huw rfl
        · exact hvw rfl
      · rintro rfl
        rcases sphere_inter_seg2 hr hu hv huv hq1 hz with rfl | rfl
        · exact huz rfl
        · exact hvz rfl
    constructor
    · rcases hq1 with ⟨t, ht0, ht1, rfl⟩
      refine ⟨t, lt_of_le_of_ne ht0 (fun h => hq_not_uv.1 (by subst h; simp)),
        lt_of_le_of_ne ht1 (fun h => hq_not_uv.2 (by subst h; simp)), rfl⟩
    · rcases hq2 with ⟨t, ht0, ht1, rfl⟩
      refine ⟨t, lt_of_le_of_ne ht0 (fun h => hq_not_wz.1 (by subst h; simp)),
        lt_of_le_of_ne ht1 (fun h => hq_not_wz.2 (by subst h; simp)), rfl⟩
  obtain ⟨⟨t, ht0, ht1, hxt⟩, ⟨s, hs0, hs1, hxs⟩⟩ :=
    hopen a₁ b₁ a₂ b₂ x ha₁ hb₁ ha₂ hb₂ h12 h34 h13 h14 h23 h24 hx1 hx2
  obtain ⟨⟨t', ht'0, ht'1, hyt⟩, ⟨s', hs'0, hs'1, hys⟩⟩ :=
    hopen a₁ b₂ a₂ b₁ y ha₁ hb₂ ha₂ hb₁ h14 h23.symm h13 h12 h34.symm h24.symm hy1 hy2
  have eq1 : (1 - t) • a₁ + t • b₁ = (1 - s) • a₂ + s • b₂ := hxt.symm.trans hxs
  have eq2 : (1 - t') • a₁ + t' • b₂ = (1 - s') • a₂ + s' • b₁ := hyt.symm.trans hys
  let α : ℝ := t' * (1 - t) + s * (1 - t')
  let β : ℝ := t' * t - s * s'
  let γ : ℝ := t' * (1 - s) + s * (1 - s')
  have hα : 0 < α := by dsimp only [α]; nlinarith
  have hγ : 0 < γ := by dsimp only [γ]; nlinarith
  have hsum : α + β = γ := by dsimp only [α, β, γ]; ring
  -- Linear identity: α • a₁ + β • b₁ = γ • a₂
  have hlin : α • a₁ + β • b₁ = γ • a₂ := by
    have hcomb : t' • ((1 - t) • a₁ + t • b₁) + s • ((1 - t') • a₁ + t' • b₂) =
        t' • ((1 - s) • a₂ + s • b₂) + s • ((1 - s') • a₂ + s' • b₁) := by
      rw [eq1, eq2]
    ext i
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v i) hcomb
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
    dsimp only [α, β, γ]
    ring_nf at hi ⊢; linarith
  rcases lt_trichotomy β 0 with hβ_lt | hβ_eq | hβ_gt
  · -- β < 0 => a₁ = (γ / α) • a₂ + ((-β) / α) • b₁ ∈ oseg2 a₂ b₁
    have hmem : a₁ ∈ oseg2 a₂ b₁ := by
      refine ⟨(-β) / α, div_pos (by linarith) hα, (div_lt_one hα).mpr (by linarith), ?_⟩
      ext i
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v i) hlin
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
      have hαne : α ≠ 0 := hα.ne'
      field_simp [hαne]; linarith
    have := sphere_not_mem_oseg2 hr ha₂ hb₁ h23.symm hmem
    linarith
  · -- β = 0 => α = γ > 0 and α • a₁ = α • a₂ => a₁ = a₂
    have heq : α • a₁ = α • a₂ := by
      have : α = γ := by linarith
      rw [hβ_eq, zero_smul, add_zero, ← this] at hlin; exact hlin
    exact h13 (smul_right_injective _ hα.ne' heq)
  · -- β > 0 => a₂ = (α / γ) • a₁ + (β / γ) • b₁ ∈ oseg2 a₁ b₁
    have hmem : a₂ ∈ oseg2 a₁ b₁ := by
      refine ⟨β / γ, div_pos hβ_gt hγ, (div_lt_one hγ).mpr (by linarith), ?_⟩
      ext i
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v i) hlin
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
      have hγne : γ ≠ 0 := hγ.ne'
      field_simp [hγne]; linarith
    have := sphere_not_mem_oseg2 hr ha₁ hb₁ h12 hmem
    linarith

private lemma two_circle_chords_inter_subsingleton {p a₁ b₁ a₂ b₂ : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (ha₁ : dist a₁ p = r) (hb₁ : dist b₁ p = r) (ha₂ : dist a₂ p = r) (_hb₂ : dist b₂ p = r)
    (h12 : a₁ ≠ b₁) (h13 : a₁ ≠ a₂) (_h14 : a₁ ≠ b₂)
    (h23 : b₁ ≠ a₂) (_h24 : b₁ ≠ b₂) (_h34 : a₂ ≠ b₂) :
    (seg2 a₁ b₁ ∩ seg2 a₂ b₂).Subsingleton := by
  intro x hx y hy
  by_contra hxy
  rcases hx with ⟨⟨t₁, _, _, hxt1⟩, ⟨s₁, _, _, hxs1⟩⟩
  rcases hy with ⟨⟨t₂, _, _, hyt2⟩, ⟨s₂, _, _, hys2⟩⟩
  have htne : t₂ - t₁ ≠ 0 := fun h => hxy (by
    have : t₁ = t₂ := by linarith
    rw [hxt1, hyt2, this])
  have hsne : s₂ - s₁ ≠ 0 := fun h => hxy (by
    have : s₁ = s₂ := by linarith
    rw [hxs1, hys2, this])
  -- All 3 points a₁, b₁, a₂ lie on the line {x + λ • (y - x)}!
  let v := y - x
  have hv_pos : 0 < ‖v‖ ^ 2 := by
    have : v ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
    positivity
  have hline : ∀ (u w : EuclideanSpace ℝ (Fin 2)) (c₁ c₂ : ℝ), c₂ - c₁ ≠ 0 →
      x = (1 - c₁) • u + c₁ • w → y = (1 - c₂) • u + c₂ • w →
      (u = x + (-c₁ / (c₂ - c₁)) • v) ∧ (w = x + ((1 - c₁) / (c₂ - c₁)) • v) := by
    intro u w c₁ c₂ hne hx' hy'
    constructor <;> (ext i
                     have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z i) hx'
                     have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z i) hy'
                     simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, v] at h1 h2 ⊢
                     field_simp [hne]; rw [h1, h2]; ring)
  obtain ⟨ha1_eq, hb1_eq⟩ := hline a₁ b₁ t₁ t₂ htne hxt1 hyt2
  obtain ⟨ha2_eq, _⟩ := hline a₂ b₂ s₁ s₂ hsne hxs1 hys2
  let lam₁ := -t₁ / (t₂ - t₁)
  let lam₂ := (1 - t₁) / (t₂ - t₁)
  let lam₃ := -s₁ / (s₂ - s₁)
  have hlam12 : lam₁ ≠ lam₂ := fun h => h12 (by rw [ha1_eq, hb1_eq]; exact congrArg (fun c => x + c • v) h)
  have hlam13 : lam₁ ≠ lam₃ := fun h => h13 (by rw [ha1_eq, ha2_eq]; exact congrArg (fun c => x + c • v) h)
  have hlam23 : lam₂ ≠ lam₃ := fun h => h23 (by rw [hb1_eq, ha2_eq]; exact congrArg (fun c => x + c • v) h)
  -- Each lam satisfies A * lam^2 + B * lam + C = r^2 with A = ‖v‖^2 > 0
  let B : ℝ := 2 * ((x 0 - p 0) * v 0 + (x 1 - p 1) * v 1)
  let C : ℝ := ‖x - p‖ ^ 2
  have hquad : ∀ (q : EuclideanSpace ℝ (Fin 2)) (c : ℝ), q = x + c • v → dist q p = r →
      ‖v‖ ^ 2 * c ^ 2 + B * c + C = r ^ 2 := by
    intro q c hq hd
    rw [dist_eq_norm] at hd
    have hqp : q - p = (x - p) + c • v := by rw [hq]; abel
    have hsq : ‖q - p‖ ^ 2 = ‖v‖ ^ 2 * c ^ 2 + B * c + C := by
      rw [hqp, norm_sq_eq_coords, norm_sq_eq_coords]
      have h0 : ((x - p) + c • v) 0 = (x 0 - p 0) + c * v 0 := by simp
      have h1 : ((x - p) + c • v) 1 = (x 1 - p 1) + c * v 1 := by simp
      have hx0 : (x - p) 0 = x 0 - p 0 := rfl
      have hx1 : (x - p) 1 = x 1 - p 1 := rfl
      dsimp only [B, C]; rw [h0, h1, norm_sq_eq_coords, hx0, hx1]; ring
    rw [← hsq, hd]
  have hq1 := hquad a₁ lam₁ ha1_eq ha₁
  have hq2 := hquad b₁ lam₂ hb1_eq hb₁
  have hq3 := hquad a₂ lam₃ ha2_eq ha₂
  have h12' : ‖v‖ ^ 2 * (lam₁ + lam₂) + B = 0 := by
    have : (lam₁ - lam₂) * (‖v‖ ^ 2 * (lam₁ + lam₂) + B) = 0 := by nlinarith
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hlam12)
  have h13' : ‖v‖ ^ 2 * (lam₁ + lam₃) + B = 0 := by
    have : (lam₁ - lam₃) * (‖v‖ ^ 2 * (lam₁ + lam₃) + B) = 0 := by nlinarith
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hlam13)
  have : ‖v‖ ^ 2 * (lam₂ - lam₃) = 0 := by linarith
  exact hlam23 (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hv_pos.ne'))

/- #### Piecewise continuous curve combinators on `unitInterval` -/

private noncomputable def clampI (x : ℝ) : unitInterval :=
  ⟨min 1 (max 0 x), ⟨le_min zero_le_one (le_max_left 0 x), min_le_left 1 _⟩⟩

private lemma continuous_clampI : Continuous clampI :=
  Continuous.subtype_mk (continuous_const.min (continuous_const.max continuous_id)) _

private lemma clampI_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    (clampI x : unitInterval).1 = x := by
  dsimp only [clampI]; rw [max_eq_right h0, min_eq_right h1]

private def curveReverse (γ : C(unitInterval, EuclideanSpace ℝ (Fin 2))) :
    C(unitInterval, EuclideanSpace ℝ (Fin 2)) :=
  γ.comp ⟨unitInterval.symm, continuous_iff_continuousAt.mpr fun _ =>
    (Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _).continuousAt⟩

private lemma curveReverse_apply (γ : C(unitInterval, EuclideanSpace ℝ (Fin 2))) (t : unitInterval) :
    curveReverse γ t = γ (unitInterval.symm t) := rfl

private lemma curveReverse_inj {γ : C(unitInterval, EuclideanSpace ℝ (Fin 2))}
    (h : Function.Injective γ) : Function.Injective (curveReverse γ) :=
  fun _ _ heq => unitInterval.symm_bijective.1 (h heq)

private lemma curveReverse_range (γ : C(unitInterval, EuclideanSpace ℝ (Fin 2))) :
    Set.range (curveReverse γ) = Set.range γ := by
  ext x; constructor
  · rintro ⟨t, rfl⟩; exact ⟨unitInterval.symm t, rfl⟩
  · rintro ⟨t, rfl⟩; exact ⟨unitInterval.symm t, by simp [curveReverse_apply]⟩

/-- Splice prefix `γ₁[0..t₁]` + straight chord `[γ₁ t₁, γ₂ t₂]` + suffix `γ₂[t₂..1]`. -/
private noncomputable def curveSpliceChord
    (γ₁ γ₂ : C(unitInterval, EuclideanSpace ℝ (Fin 2)))
    (t₁ t₂ : unitInterval) : C(unitInterval, EuclideanSpace ℝ (Fin 2)) :=
  let f₁ : unitInterval → EuclideanSpace ℝ (Fin 2) := fun t => γ₁ (clampI (3 * t.1 * t₁.1))
  let f₂ : unitInterval → EuclideanSpace ℝ (Fin 2) :=
    fun t => (1 - (3 * t.1 - 1)) • γ₁ t₁ + (3 * t.1 - 1) • γ₂ t₂
  let f₃ : unitInterval → EuclideanSpace ℝ (Fin 2) :=
    fun t => γ₂ (clampI (t₂.1 + (3 * t.1 - 2) * (1 - t₂.1)))
  have hf₁ : Continuous f₁ := γ₁.continuous.comp (continuous_clampI.comp (by fun_prop))
  have hf₂ : Continuous f₂ := by fun_prop
  have hf₃ : Continuous f₃ := γ₂.continuous.comp (continuous_clampI.comp (by fun_prop))
  have h23 : Continuous (fun t : unitInterval => if t.1 ≤ 2 / 3 then f₂ t else f₃ t) :=
    Continuous.if_le hf₂ hf₃ continuous_subtype_val continuous_const (fun t ht => by
      dsimp only [f₂, f₃]
      have hc : clampI (t₂.1 + (3 * t.1 - 2) * (1 - t₂.1)) = t₂ := by
        apply Subtype.ext
        rw [ht]; norm_num
        exact clampI_of_mem t₂.2.1 t₂.2.2
      rw [hc, ht]; norm_num)
  ⟨fun t => if t.1 ≤ 1 / 3 then f₁ t else if t.1 ≤ 2 / 3 then f₂ t else f₃ t,
    Continuous.if_le hf₁ h23 continuous_subtype_val continuous_const (fun t ht => by
      have hle2 : t.1 ≤ 2 / 3 := by linarith
      rw [if_pos hle2]
      dsimp only [f₁, f₂]
      have hc : clampI (3 * t.1 * t₁.1) = t₁ := by
        apply Subtype.ext
        rw [ht]; norm_num
        exact clampI_of_mem t₁.2.1 t₁.2.2
      rw [hc, ht]; norm_num)⟩

private lemma curveSpliceChord_zero (γ₁ γ₂ : C(unitInterval, EuclideanSpace ℝ (Fin 2)))
    (t₁ t₂ : unitInterval) : curveSpliceChord γ₁ γ₂ t₁ t₂ 0 = γ₁ 0 := by
  change (if (0 : ℝ) ≤ 1 / 3 then γ₁ (clampI (3 * 0 * t₁.1)) else _) = γ₁ 0
  rw [if_pos (by norm_num)]
  congr 1; apply Subtype.ext; simp [clampI]

private lemma curveSpliceChord_one (γ₁ γ₂ : C(unitInterval, EuclideanSpace ℝ (Fin 2)))
    (t₁ t₂ : unitInterval) : curveSpliceChord γ₁ γ₂ t₁ t₂ 1 = γ₂ 1 := by
  change (if (1 : ℝ) ≤ 1 / 3 then _ else if (1 : ℝ) ≤ 2 / 3 then _ else
    γ₂ (clampI (t₂.1 + (3 * 1 - 2) * (1 - t₂.1)))) = γ₂ 1
  rw [if_neg (by norm_num), if_neg (by norm_num)]
  congr 1; apply Subtype.ext
  have : t₂.1 + (3 * 1 - 2) * (1 - t₂.1) = 1 := by ring
  rw [this]; exact clampI_of_mem zero_le_one (le_refl 1)

private lemma curveSpliceChord_range (γ₁ γ₂ : C(unitInterval, EuclideanSpace ℝ (Fin 2)))
    (t₁ t₂ : unitInterval) (ht₁ : 0 < t₁) (ht₂ : t₂ < 1) :
    Set.range (curveSpliceChord γ₁ γ₂ t₁ t₂) =
      (γ₁ '' Set.Icc 0 t₁) ∪ seg2 (γ₁ t₁) (γ₂ t₂) ∪ (γ₂ '' Set.Icc t₂ 1) := by
  ext x; constructor
  · rintro ⟨t, rfl⟩
    change (if t.1 ≤ 1 / 3 then γ₁ (clampI (3 * t.1 * t₁.1))
            else if t.1 ≤ 2 / 3 then (1 - (3 * t.1 - 1)) • γ₁ t₁ + (3 * t.1 - 1) • γ₂ t₂
            else γ₂ (clampI (t₂.1 + (3 * t.1 - 2) * (1 - t₂.1)))) ∈ _
    split_ifs with h1 h2
    · left; left
      refine ⟨clampI (3 * t.1 * t₁.1), ⟨?_, ?_⟩, rfl⟩
      · exact (clampI _).2.1
      · show (clampI (3 * t.1 * t₁.1)).1 ≤ t₁.1
        rw [clampI_of_mem (by nlinarith [t.2.1, t₁.2.1]) (by nlinarith [t.2.1, t₁.2.2])]
        nlinarith [t₁.2.1]
    · left; right
      exact ⟨3 * t.1 - 1, by linarith, by linarith, rfl⟩
    · right
      refine ⟨clampI (t₂.1 + (3 * t.1 - 2) * (1 - t₂.1)), ⟨?_, ?_⟩, rfl⟩
      · show t₂.1 ≤ (clampI _).1
        rw [clampI_of_mem (by nlinarith [t.2.2, t₂.2.1, t₂.2.2]) (by nlinarith [t.2.2, t₂.2.1, t₂.2.2])]
        nlinarith [t₂.2.2]
      · exact (clampI _).2.2
  · rintro ((⟨s, ⟨hs0, hs1⟩, rfl⟩ | ⟨u, hu0, hu1, rfl⟩) | ⟨s, ⟨hs0, hs1⟩, rfl⟩)
    · have ht1p : (0 : ℝ) < t₁.1 := ht₁
      let t : unitInterval := ⟨s.1 / (3 * t₁.1), ⟨div_nonneg s.2.1 (by linarith), by
        rw [div_le_iff₀ (by linarith)]; have : s.1 ≤ t₁.1 := hs1; linarith⟩⟩
      refine ⟨t, ?_⟩
      change (if t.1 ≤ 1 / 3 then γ₁ (clampI (3 * t.1 * t₁.1)) else _) = γ₁ s
      have hle : t.1 ≤ 1 / 3 := by
        show s.1 / (3 * t₁.1) ≤ 1 / 3
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        have : s.1 ≤ t₁.1 := hs1; linarith
      rw [if_pos hle]
      congr 1; apply Subtype.ext
      have hmul : 3 * (s.1 / (3 * t₁.1)) * t₁.1 = s.1 := by field_simp [ht1p.ne']
      show (clampI (3 * (s.1 / (3 * t₁.1)) * t₁.1)).1 = s.1
      rw [hmul]; exact clampI_of_mem s.2.1 s.2.2
    · let t : unitInterval := ⟨(u + 1) / 3, ⟨by linarith, by linarith⟩⟩
      refine ⟨t, ?_⟩
      change (if t.1 ≤ 1 / 3 then γ₁ (clampI (3 * t.1 * t₁.1)) else if t.1 ≤ 2 / 3 then
        (1 - (3 * t.1 - 1)) • γ₁ t₁ + (3 * t.1 - 1) • γ₂ t₂ else _) = _
      by_cases hu0' : u = 0
      · subst hu0'
        rw [if_pos (by show (0 + 1 : ℝ) / 3 ≤ 1 / 3; norm_num)]
        have hc : clampI (3 * ((0 + 1 : ℝ) / 3) * t₁.1) = t₁ := by
          apply Subtype.ext; norm_num; exact clampI_of_mem t₁.2.1 t₁.2.2
        dsimp only [t]; rw [hc]; simp
      · rw [if_neg (by show ¬ ((u + 1) / 3 ≤ 1 / 3); have : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu0'); linarith),
            if_pos (by show (u + 1) / 3 ≤ 2 / 3; linarith)]
        have h3 : 3 * ((u + 1) / 3) - 1 = u := by ring
        simp [t, h3]
    · have ht2p : (0 : ℝ) < 1 - t₂.1 := by have : t₂.1 < 1 := ht₂; linarith
      let t : unitInterval := ⟨(2 + (s.1 - t₂.1) / (1 - t₂.1)) / 3, by
        have hge : 0 ≤ (s.1 - t₂.1) / (1 - t₂.1) := div_nonneg (by have : t₂.1 ≤ s.1 := hs0; linarith) ht2p.le
        have hle : (s.1 - t₂.1) / (1 - t₂.1) ≤ 1 := (div_le_one ht2p).mpr (by have := s.2.2; linarith)
        exact ⟨by linarith, by linarith⟩⟩
      refine ⟨t, ?_⟩
      change (if t.1 ≤ 1 / 3 then _ else if t.1 ≤ 2 / 3 then
        (1 - (3 * t.1 - 1)) • γ₁ t₁ + (3 * t.1 - 1) • γ₂ t₂ else
        γ₂ (clampI (t₂.1 + (3 * t.1 - 2) * (1 - t₂.1)))) = γ₂ s
      by_cases hst2 : s = t₂
      · rw [hst2]
        have htval : t.1 = 2 / 3 := by dsimp only [t]; rw [hst2]; ring
        rw [if_neg (by linarith), if_pos (by linarith), htval]; norm_num
      · have hgt : t₂.1 < s.1 := lt_of_le_of_ne hs0 (fun h => hst2 (Subtype.ext h.symm))
        have hpos_q : 0 < (s.1 - t₂.1) / (1 - t₂.1) := div_pos (by linarith) ht2p
        rw [if_neg (by show ¬ ((2 + (s.1 - t₂.1) / (1 - t₂.1)) / 3 ≤ 1 / 3); linarith),
            if_neg (by show ¬ ((2 + (s.1 - t₂.1) / (1 - t₂.1)) / 3 ≤ 2 / 3); linarith)]
        congr 1; apply Subtype.ext
        have hval : t₂.1 + (3 * ((2 + (s.1 - t₂.1) / (1 - t₂.1)) / 3) - 2) * (1 - t₂.1) = s.1 := by
          field_simp [ht2p.ne']; ring
        show (clampI _).1 = s.1
        rw [hval]; exact clampI_of_mem s.2.1 s.2.2

private lemma curveSpliceChord_inj
    {γ₁ γ₂ : C(unitInterval, EuclideanSpace ℝ (Fin 2))} {t₁ t₂ : unitInterval}
    (ht₁ : 0 < t₁) (ht₂ : t₂ < 1)
    (hinj₁ : Function.Injective γ₁) (hinj₂ : Function.Injective γ₂)
    (hne_ab : γ₁ t₁ ≠ γ₂ t₂)
    (hdisj12 : ∀ s : unitInterval, s < t₁ → γ₁ s ∉ seg2 (γ₁ t₁) (γ₂ t₂))
    (hdisj23 : ∀ s : unitInterval, t₂ < s → γ₂ s ∉ seg2 (γ₁ t₁) (γ₂ t₂))
    (hdisj13 : ∀ s₁ : unitInterval, s₁ ≤ t₁ → ∀ s₂ : unitInterval, t₂ ≤ s₂ → γ₁ s₁ ≠ γ₂ s₂) :
    Function.Injective (curveSpliceChord γ₁ γ₂ t₁ t₂) := by
  have ht1p : (0 : ℝ) < t₁.1 := ht₁
  have ht2p : (0 : ℝ) < 1 - t₂.1 := by have : t₂.1 < 1 := ht₂; linarith
  -- Helper: evaluate in the 3 regions [0, 1/3), [1/3, 2/3], (2/3, 1]
  have hmem1 : ∀ t : unitInterval, t.1 < 1 / 3 →
      ∃ s : unitInterval, s < t₁ ∧ curveSpliceChord γ₁ γ₂ t₁ t₂ t = γ₁ s ∧ s.1 = 3 * t.1 * t₁.1 := by
    intro t ht
    refine ⟨clampI (3 * t.1 * t₁.1), ?_, ?_, clampI_of_mem (by nlinarith [t.2.1, t₁.2.1]) (by nlinarith [t.2.1, t₁.2.2])⟩
    · show (clampI (3 * t.1 * t₁.1)).1 < t₁.1
      rw [clampI_of_mem (by nlinarith [t.2.1, t₁.2.1]) (by nlinarith [t.2.1, t₁.2.2])]
      nlinarith
    · change (if t.1 ≤ 1 / 3 then γ₁ (clampI (3 * t.1 * t₁.1)) else _) = _
      rw [if_pos ht.le]
  have hmem2 : ∀ t : unitInterval, 1 / 3 ≤ t.1 → t.1 ≤ 2 / 3 →
      curveSpliceChord γ₁ γ₂ t₁ t₂ t = (1 - (3 * t.1 - 1)) • γ₁ t₁ + (3 * t.1 - 1) • γ₂ t₂ := by
    intro t h1 h2
    change (if t.1 ≤ 1 / 3 then γ₁ (clampI (3 * t.1 * t₁.1))
            else if t.1 ≤ 2 / 3 then (1 - (3 * t.1 - 1)) • γ₁ t₁ + (3 * t.1 - 1) • γ₂ t₂ else _) = _
    by_cases heq : t.1 = 1 / 3
    · rw [if_pos heq.le]
      have hc : clampI (3 * t.1 * t₁.1) = t₁ := by
        apply Subtype.ext; rw [heq]; norm_num; exact clampI_of_mem t₁.2.1 t₁.2.2
      rw [hc, heq]; norm_num
    · rw [if_neg (not_le.mpr (lt_of_le_of_ne h1 (Ne.symm heq))), if_pos h2]
  have hmem3 : ∀ t : unitInterval, 2 / 3 < t.1 →
      ∃ s : unitInterval, t₂ < s ∧ curveSpliceChord γ₁ γ₂ t₁ t₂ t = γ₂ s ∧
        s.1 = t₂.1 + (3 * t.1 - 2) * (1 - t₂.1) := by
    intro t ht
    refine ⟨clampI (t₂.1 + (3 * t.1 - 2) * (1 - t₂.1)), ?_, ?_,
      clampI_of_mem (by nlinarith [t.2.2, t₂.2.1, t₂.2.2]) (by nlinarith [t.2.2, t₂.2.1, t₂.2.2])⟩
    · show t₂.1 < (clampI _).1
      rw [clampI_of_mem (by nlinarith [t.2.2, t₂.2.1, t₂.2.2]) (by nlinarith [t.2.2, t₂.2.1, t₂.2.2])]
      nlinarith
    · change (if t.1 ≤ 1 / 3 then _ else if t.1 ≤ 2 / 3 then _ else _) = _
      rw [if_neg (by linarith), if_neg (by linarith)]
  have hseg_inj : ∀ u v : ℝ, (1 - u) • γ₁ t₁ + u • γ₂ t₂ = (1 - v) • γ₁ t₁ + v • γ₂ t₂ → u = v := by
    intro u v heq
    have hdiff : (u - v) • (γ₂ t₂ - γ₁ t₁) = 0 := by
      rw [sub_smul, smul_sub, smul_sub]
      have h1 : (1 - u) • γ₁ t₁ + u • γ₂ t₂ - ((1 - v) • γ₁ t₁ + v • γ₂ t₂) = 0 := sub_eq_zero.mpr heq
      rw [sub_smul, sub_smul, one_smul] at h1
      abel_nf at h1 ⊢; exact h1
    exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hne_ab.symm))
  intro x y heq
  apply Subtype.ext
  by_cases hx1 : x.1 < 1 / 3 <;> by_cases hy1 : y.1 < 1 / 3
  · obtain ⟨sx, -, hfx, hsx⟩ := hmem1 x hx1
    obtain ⟨sy, -, hfy, hsy⟩ := hmem1 y hy1
    have := congrArg Subtype.val (hinj₁ (hfx.symm.trans (heq.trans hfy)))
    nlinarith
  · obtain ⟨sx, hsx_lt, hfx, -⟩ := hmem1 x hx1
    by_cases hy2 : y.1 ≤ 2 / 3
    · exfalso
      have hfy := hmem2 y (not_lt.mp hy1) hy2
      exact hdisj12 sx hsx_lt ⟨3 * y.1 - 1, by linarith [not_lt.mp hy1], by linarith, hfx.symm.trans (heq.trans hfy)⟩
    · exfalso
      obtain ⟨sy, hsy_gt, hfy, -⟩ := hmem3 y (not_le.mp hy2)
      exact hdisj13 sx hsx_lt.le sy hsy_gt.le (hfx.symm.trans (heq.trans hfy))
  · obtain ⟨sy, hsy_lt, hfy, -⟩ := hmem1 y hy1
    by_cases hx2 : x.1 ≤ 2 / 3
    · exfalso
      have hfx := hmem2 x (not_lt.mp hx1) hx2
      exact hdisj12 sy hsy_lt ⟨3 * x.1 - 1, by linarith [not_lt.mp hx1], by linarith, hfy.symm.trans (heq.symm.trans hfx)⟩
    · exfalso
      obtain ⟨sx, hsx_gt, hfx, -⟩ := hmem3 x (not_le.mp hx2)
      exact hdisj13 sy hsy_lt.le sx hsx_gt.le (hfy.symm.trans (heq.symm.trans hfx))
  · by_cases hx2 : x.1 ≤ 2 / 3 <;> by_cases hy2 : y.1 ≤ 2 / 3
    · have hfx := hmem2 x (not_lt.mp hx1) hx2
      have hfy := hmem2 y (not_lt.mp hy1) hy2
      have := hseg_inj (3 * x.1 - 1) (3 * y.1 - 1) (hfx.symm.trans (heq.trans hfy))
      linarith
    · exfalso
      have hfx := hmem2 x (not_lt.mp hx1) hx2
      obtain ⟨sy, hsy_gt, hfy, -⟩ := hmem3 y (not_le.mp hy2)
      exact hdisj23 sy hsy_gt ⟨3 * x.1 - 1, by linarith [not_lt.mp hx1], by linarith, hfy.symm.trans (heq.symm.trans hfx)⟩
    · exfalso
      obtain ⟨sx, hsx_gt, hfx, -⟩ := hmem3 x (not_le.mp hx2)
      have hfy := hmem2 y (not_lt.mp hy1) hy2
      exact hdisj23 sx hsx_gt ⟨3 * y.1 - 1, by linarith [not_lt.mp hy1], by linarith, hfx.symm.trans (heq.trans hfy)⟩
    · obtain ⟨sx, -, hfx, hsx⟩ := hmem3 x (not_le.mp hx2)
      obtain ⟨sy, -, hfy, hsy⟩ := hmem3 y (not_le.mp hy2)
      have := congrArg Subtype.val (hinj₂ (hfx.symm.trans (heq.trans hfy)))
      nlinarith

/-- Concatenate prefix `γ₁[0..s₀]` with suffix `γ₂[u₀..1]` at a shared point `γ₁ s₀ = γ₂ u₀`. -/
private noncomputable def curveConcatAt
    (γ₁ γ₂ : C(unitInterval, EuclideanSpace ℝ (Fin 2)))
    (s₀ u₀ : unitInterval) (hmatch : γ₁ s₀ = γ₂ u₀) :
    C(unitInterval, EuclideanSpace ℝ (Fin 2)) :=
  let f₁ : unitInterval → EuclideanSpace ℝ (Fin 2) := fun t => γ₁ (clampI (2 * t.1 * s₀.1))
  let f₂ : unitInterval → EuclideanSpace ℝ (Fin 2) :=
    fun t => γ₂ (clampI (u₀.1 + (2 * t.1 - 1) * (1 - u₀.1)))
  have hf₁ : Continuous f₁ := γ₁.continuous.comp (continuous_clampI.comp (by fun_prop))
  have hf₂ : Continuous f₂ := γ₂.continuous.comp (continuous_clampI.comp (by fun_prop))
  ⟨fun t => if t.1 ≤ 1 / 2 then f₁ t else f₂ t,
    Continuous.if_le hf₁ hf₂ continuous_subtype_val continuous_const (fun t ht => by
      dsimp only [f₁, f₂]
      have h1 : clampI (2 * t.1 * s₀.1) = s₀ := by
        apply Subtype.ext; rw [ht]; norm_num; exact clampI_of_mem s₀.2.1 s₀.2.2
      have h2 : clampI (u₀.1 + (2 * t.1 - 1) * (1 - u₀.1)) = u₀ := by
        apply Subtype.ext; rw [ht]; norm_num; exact clampI_of_mem u₀.2.1 u₀.2.2
      rw [h1, h2, hmatch])⟩

private lemma curveConcatAt_zero (γ₁ γ₂ : C(unitInterval, EuclideanSpace ℝ (Fin 2)))
    (s₀ u₀ : unitInterval) (hmatch : γ₁ s₀ = γ₂ u₀) :
    curveConcatAt γ₁ γ₂ s₀ u₀ hmatch 0 = γ₁ 0 := by
  change (if (0 : ℝ) ≤ 1 / 2 then γ₁ (clampI (2 * 0 * s₀.1)) else _) = γ₁ 0
  rw [if_pos (by norm_num)]; congr 1; apply Subtype.ext; simp [clampI]

private lemma curveConcatAt_one (γ₁ γ₂ : C(unitInterval, EuclideanSpace ℝ (Fin 2)))
    (s₀ u₀ : unitInterval) (hmatch : γ₁ s₀ = γ₂ u₀) :
    curveConcatAt γ₁ γ₂ s₀ u₀ hmatch 1 = γ₂ 1 := by
  change (if (1 : ℝ) ≤ 1 / 2 then _ else γ₂ (clampI (u₀.1 + (2 * 1 - 1) * (1 - u₀.1)))) = γ₂ 1
  rw [if_neg (by norm_num)]; congr 1; apply Subtype.ext
  have : u₀.1 + (2 * 1 - 1) * (1 - u₀.1) = 1 := by ring
  rw [this]; exact clampI_of_mem zero_le_one (le_refl 1)

private lemma curveConcatAt_range (γ₁ γ₂ : C(unitInterval, EuclideanSpace ℝ (Fin 2)))
    (s₀ u₀ : unitInterval) (hmatch : γ₁ s₀ = γ₂ u₀) (hs₀ : 0 < s₀) (hu₀ : u₀ < 1) :
    Set.range (curveConcatAt γ₁ γ₂ s₀ u₀ hmatch) = (γ₁ '' Set.Icc 0 s₀) ∪ (γ₂ '' Set.Icc u₀ 1) := by
  ext x; constructor
  · rintro ⟨t, rfl⟩
    change (if t.1 ≤ 1 / 2 then γ₁ (clampI (2 * t.1 * s₀.1))
            else γ₂ (clampI (u₀.1 + (2 * t.1 - 1) * (1 - u₀.1)))) ∈ _
    split_ifs with h1
    · left
      refine ⟨clampI (2 * t.1 * s₀.1), ⟨(clampI _).2.1, ?_⟩, rfl⟩
      show (clampI (2 * t.1 * s₀.1)).1 ≤ s₀.1
      rw [clampI_of_mem (by nlinarith [t.2.1, s₀.2.1]) (by nlinarith [t.2.1, s₀.2.2])]
      nlinarith [s₀.2.1]
    · right
      refine ⟨clampI (u₀.1 + (2 * t.1 - 1) * (1 - u₀.1)), ⟨?_, (clampI _).2.2⟩, rfl⟩
      show u₀.1 ≤ (clampI _).1
      rw [clampI_of_mem (by nlinarith [t.2.2, u₀.2.1, u₀.2.2]) (by nlinarith [t.2.2, u₀.2.1, u₀.2.2])]
      nlinarith [u₀.2.2]
  · rintro (⟨s, ⟨hs0, hs1⟩, rfl⟩ | ⟨s, ⟨hs0, hs1⟩, rfl⟩)
    · have hs0p : (0 : ℝ) < s₀.1 := hs₀
      let t : unitInterval := ⟨s.1 / (2 * s₀.1), ⟨div_nonneg s.2.1 (by linarith), by
        rw [div_le_iff₀ (by linarith)]; have : s.1 ≤ s₀.1 := hs1; linarith⟩⟩
      refine ⟨t, ?_⟩
      change (if t.1 ≤ 1 / 2 then γ₁ (clampI (2 * t.1 * s₀.1)) else _) = γ₁ s
      have hle : t.1 ≤ 1 / 2 := by
        show s.1 / (2 * s₀.1) ≤ 1 / 2
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        have : s.1 ≤ s₀.1 := hs1; linarith
      rw [if_pos hle]; congr 1; apply Subtype.ext
      have hmul : 2 * (s.1 / (2 * s₀.1)) * s₀.1 = s.1 := by field_simp [hs0p.ne']
      show (clampI _).1 = s.1; rw [hmul]; exact clampI_of_mem s.2.1 s.2.2
    · have hu0p : (0 : ℝ) < 1 - u₀.1 := by have : u₀.1 < 1 := hu₀; linarith
      by_cases hsu : s = u₀
      · rw [hsu]
        refine ⟨⟨1 / 2, by norm_num, by norm_num⟩, ?_⟩
        change (if (1 / 2 : ℝ) ≤ 1 / 2 then γ₁ (clampI (2 * (1 / 2) * s₀.1)) else _) = γ₂ u₀
        rw [if_pos le_rfl]
        have hc : clampI (2 * (1 / 2 : ℝ) * s₀.1) = s₀ := by
          apply Subtype.ext; norm_num; exact clampI_of_mem s₀.2.1 s₀.2.2
        rw [hc, hmatch]
      · have hgt : u₀.1 < s.1 := lt_of_le_of_ne hs0 (fun h => hsu (Subtype.ext h.symm))
        let t : unitInterval := ⟨(1 + (s.1 - u₀.1) / (1 - u₀.1)) / 2, by
          have hge : 0 ≤ (s.1 - u₀.1) / (1 - u₀.1) := div_nonneg (by linarith) hu0p.le
          have hle : (s.1 - u₀.1) / (1 - u₀.1) ≤ 1 := (div_le_one hu0p).mpr (by have := s.2.2; linarith)
          exact ⟨by linarith, by linarith⟩⟩
        refine ⟨t, ?_⟩
        change (if t.1 ≤ 1 / 2 then _ else γ₂ (clampI (u₀.1 + (2 * t.1 - 1) * (1 - u₀.1)))) = γ₂ s
        have hpos : 0 < (s.1 - u₀.1) / (1 - u₀.1) := div_pos (by linarith) hu0p
        rw [if_neg (by show ¬ ((1 + (s.1 - u₀.1) / (1 - u₀.1)) / 2 ≤ 1 / 2); linarith)]
        congr 1; apply Subtype.ext
        have hval : u₀.1 + (2 * ((1 + (s.1 - u₀.1) / (1 - u₀.1)) / 2) - 1) * (1 - u₀.1) = s.1 := by
          field_simp [hu0p.ne']; ring
        show (clampI _).1 = s.1; rw [hval]; exact clampI_of_mem s.2.1 s.2.2

private lemma curveConcatAt_inj
    {γ₁ γ₂ : C(unitInterval, EuclideanSpace ℝ (Fin 2))} {s₀ u₀ : unitInterval}
    (hmatch : γ₁ s₀ = γ₂ u₀) (hs₀ : 0 < s₀) (hu₀ : u₀ < 1)
    (hinj₁ : Function.Injective γ₁) (hinj₂ : Function.Injective γ₂)
    (hdisj : ∀ s : unitInterval, s < s₀ → ∀ u : unitInterval, u₀ ≤ u → γ₁ s ≠ γ₂ u) :
    Function.Injective (curveConcatAt γ₁ γ₂ s₀ u₀ hmatch) := by
  have hs0p : (0 : ℝ) < s₀.1 := hs₀
  have hu0p : (0 : ℝ) < 1 - u₀.1 := by have : u₀.1 < 1 := hu₀; linarith
  intro x y heq
  apply Subtype.ext
  change (if x.1 ≤ 1 / 2 then γ₁ (clampI (2 * x.1 * s₀.1)) else γ₂ (clampI (u₀.1 + (2 * x.1 - 1) * (1 - u₀.1)))) =
         (if y.1 ≤ 1 / 2 then γ₁ (clampI (2 * y.1 * s₀.1)) else γ₂ (clampI (u₀.1 + (2 * y.1 - 1) * (1 - u₀.1)))) at heq
  split_ifs at heq with hx hy hy
  · have h1 := congrArg Subtype.val (hinj₁ heq)
    rw [clampI_of_mem (by nlinarith [x.2.1, s₀.2.1]) (by nlinarith [x.2.1, s₀.2.2]),
        clampI_of_mem (by nlinarith [y.2.1, s₀.2.1]) (by nlinarith [y.2.1, s₀.2.2])] at h1
    nlinarith
  · exfalso
    by_cases hx_eq : x.1 = 1 / 2
    · have hcx : clampI (2 * x.1 * s₀.1) = s₀ := by
        apply Subtype.ext; rw [hx_eq]; norm_num; exact clampI_of_mem s₀.2.1 s₀.2.2
      rw [hcx, hmatch] at heq
      have h1 := congrArg Subtype.val (hinj₂ heq)
      rw [clampI_of_mem (by nlinarith [y.2.2, u₀.2.1, u₀.2.2]) (by nlinarith [y.2.2, u₀.2.1, u₀.2.2])] at h1
      nlinarith
    · have hs_lt : clampI (2 * x.1 * s₀.1) < s₀ := by
        show (clampI (2 * x.1 * s₀.1)).1 < s₀.1
        rw [clampI_of_mem (by nlinarith [x.2.1, s₀.2.1]) (by nlinarith [x.2.1, s₀.2.2])]
        have hxlt : x.1 < 1 / 2 := lt_of_le_of_ne hx hx_eq
        nlinarith
      have hu_ge : u₀ ≤ clampI (u₀.1 + (2 * y.1 - 1) * (1 - u₀.1)) := by
        show u₀.1 ≤ (clampI _).1
        rw [clampI_of_mem (by nlinarith [y.2.2, u₀.2.1, u₀.2.2]) (by nlinarith [y.2.2, u₀.2.1, u₀.2.2])]
        nlinarith
      exact hdisj _ hs_lt _ hu_ge heq
  · exfalso
    by_cases hy_eq : y.1 = 1 / 2
    · have hcy : clampI (2 * y.1 * s₀.1) = s₀ := by
        apply Subtype.ext; rw [hy_eq]; norm_num; exact clampI_of_mem s₀.2.1 s₀.2.2
      rw [hcy, hmatch] at heq
      have h1 := congrArg Subtype.val (hinj₂ heq)
      rw [clampI_of_mem (by nlinarith [x.2.2, u₀.2.1, u₀.2.2]) (by nlinarith [x.2.2, u₀.2.1, u₀.2.2])] at h1
      nlinarith
    · have hs_lt : clampI (2 * y.1 * s₀.1) < s₀ := by
        show (clampI (2 * y.1 * s₀.1)).1 < s₀.1
        rw [clampI_of_mem (by nlinarith [y.2.1, s₀.2.1]) (by nlinarith [y.2.1, s₀.2.2])]
        have hylt : y.1 < 1 / 2 := lt_of_le_of_ne hy hy_eq
        nlinarith
      have hu_ge : u₀ ≤ clampI (u₀.1 + (2 * x.1 - 1) * (1 - u₀.1)) := by
        show u₀.1 ≤ (clampI _).1
        rw [clampI_of_mem (by nlinarith [x.2.2, u₀.2.1, u₀.2.2]) (by nlinarith [x.2.2, u₀.2.1, u₀.2.2])]
        nlinarith
      exact hdisj _ hs_lt _ hu_ge heq.symm
  · have h1 := congrArg Subtype.val (hinj₂ heq)
    rw [clampI_of_mem (by nlinarith [x.2.2, u₀.2.1, u₀.2.2]) (by nlinarith [x.2.2, u₀.2.1, u₀.2.2]),
        clampI_of_mem (by nlinarith [y.2.2, u₀.2.1, u₀.2.2]) (by nlinarith [y.2.2, u₀.2.1, u₀.2.2])] at h1
    nlinarith

/-- Set-cardinality comparison via union and intersection inclusion. -/
private lemma ncard_add_le_of_union_inter {α : Type*} {X₁' X₂' X₁ X₂ : Set α}
    (h1 : X₁.Finite) (h2 : X₂.Finite)
    (hun : X₁' ∪ X₂' ⊆ X₁ ∪ X₂) (hin : X₁' ∩ X₂' ⊆ X₁ ∩ X₂) :
    X₁'.ncard + X₂'.ncard ≤ X₁.ncard + X₂.ncard := by
  have h1' : X₁'.Finite := (h1.union h2).subset (Set.subset_union_left.trans hun)
  have h2' : X₂'.Finite := (h1.union h2).subset (Set.subset_union_right.trans hun)
  have hL := Set.ncard_union_add_ncard_inter X₁' X₂' h1' h2'
  have hR := Set.ncard_union_add_ncard_inter X₁ X₂ h1 h2
  have hle1 : (X₁' ∪ X₂').ncard ≤ (X₁ ∪ X₂).ncard := Set.ncard_le_ncard hun (h1.union h2)
  have hle2 : (X₁' ∩ X₂').ncard ≤ (X₁ ∩ X₂).ncard := Set.ncard_le_ncard hin (h1.inter_of_left X₂)
  omega

/-- Split a finite set's `ncard` across a ball `B`: `S.ncard = (S \ B).ncard + (S ∩ B).ncard`. -/
private lemma ncard_split_ball {α : Type*} {S B : Set α} (hS : S.Finite) :
    S.ncard = (S \ B).ncard + (S ∩ B).ncard := by
  have hdisj : Disjoint (S \ B) (S ∩ B) := by
    rw [Set.disjoint_left]; intro x h1 h2; exact h1.2 h2.2
  rw [← Set.ncard_union_eq hdisj hS.sdiff (hS.inter_of_left B), Set.sdiff_union_inter]

private lemma ncard_le_one_of_subsingleton {α : Type*} {S : Set α} (hS : S.Subsingleton) :
    S.ncard ≤ 1 := by
  rcases hS.eq_empty_or_singleton with rfl | ⟨a, rfl⟩
  · simp
  · simp

/-- Single step of adjacent-crossing elimination: if two distinct edges sharing a vertex intersect
outside `A`, we can strictly decrease `totalCrossings` by at least 2. -/
private lemma adjacent_crossing_step
    (A : Finset (EuclideanSpace ℝ (Fin 2))) (E : Finset ℕ) (D : CurveDrawing A E)
    {i₁ i₂ : ℕ} (hi₁ : i₁ ∈ E) (hi₂ : i₂ ∈ E) (h12 : i₁ ≠ i₂)
    (hadj : D.γ i₁ 0 = D.γ i₂ 0 ∨ D.γ i₁ 0 = D.γ i₂ 1 ∨ D.γ i₁ 1 = D.γ i₂ 0 ∨ D.γ i₁ 1 = D.γ i₂ 1)
    (hcr : ((Set.range (D.γ i₁) ∩ Set.range (D.γ i₂)) \ (A : Set _)).Nonempty) :
    ∃ D' : CurveDrawing A E, totalCrossings D' + 2 ≤ totalCrossings D := by
  classical
  -- Step 1: First re-orient i₁ and i₂ so that γ i₁ 0 = γ i₂ 0!
  suffices hsame0 : ∀ (D0 : CurveDrawing A E),
      D0.γ i₁ 0 = D0.γ i₂ 0 →
      ((Set.range (D0.γ i₁) ∩ Set.range (D0.γ i₂)) \ (A : Set _)).Nonempty →
      ∃ D' : CurveDrawing A E, totalCrossings D' + 2 ≤ totalCrossings D0 by
    let rev₁ : Bool := decide (D.γ i₁ 1 = D.γ i₂ 0 ∨ D.γ i₁ 1 = D.γ i₂ 1)
    let rev₂ : Bool := decide ((if rev₁ then D.γ i₁ 1 else D.γ i₁ 0) = D.γ i₂ 1)
    let γ0 (k : ℕ) : C(unitInterval, EuclideanSpace ℝ (Fin 2)) :=
      if k = i₁ then (if rev₁ then curveReverse (D.γ i₁) else D.γ i₁)
      else if k = i₂ then (if rev₂ then curveReverse (D.γ i₂) else D.γ i₂)
      else D.γ k
    have hrange0 : ∀ k, Set.range (γ0 k) = Set.range (D.γ k) := by
      intro k; dsimp only [γ0]
      split_ifs with h1 h2 h3 h4
      · subst h1; exact curveReverse_range _
      · subst h1; rfl
      · subst h3; exact curveReverse_range _
      · subst h3; rfl
      · rfl
    have hends0 : ∀ k, ({γ0 k 0, γ0 k 1} : Finset _) = {D.γ k 0, D.γ k 1} := by
      intro k; dsimp only [γ0]
      split_ifs with h1 h2 h3 h4
      · subst h1; simp [curveReverse_apply, Finset.pair_comm]
      · subst h1; rfl
      · subst h3; simp [curveReverse_apply, Finset.pair_comm]
      · subst h3; rfl
      · rfl
    have hD0_inj : ∀ k ∈ E, Function.Injective (γ0 k) := by
      intro k hk; dsimp only [γ0]
      split_ifs
      · exact curveReverse_inj (D.hinj i₁ hi₁)
      · exact D.hinj i₁ hi₁
      · exact curveReverse_inj (D.hinj i₂ hi₂)
      · exact D.hinj i₂ hi₂
      · exact D.hinj k hk
    have hD0_ends : ∀ k ∈ E, γ0 k 0 ∈ A ∧ γ0 k 1 ∈ A := by
      intro k hk
      have hmem : ∀ x ∈ ({γ0 k 0, γ0 k 1} : Finset _), x ∈ A := by
        rw [hends0 k]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl; exact D.h0 k hk; exact D.h1 k hk
      exact ⟨hmem _ (Finset.mem_insert_self _ _), hmem _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
    have hD0_int : ∀ k ∈ E, ∀ t : unitInterval, 0 < t → t < 1 → γ0 k t ∉ A := by
      intro k hk t h0 h1
      have hsymm : 0 < unitInterval.symm t ∧ unitInterval.symm t < 1 := by
        constructor
        · show (0 : ℝ) < 1 - t.1; have : t.1 < 1 := h1; linarith
        · show 1 - t.1 < (1 : ℝ); have : 0 < t.1 := h0; linarith
      dsimp only [γ0]
      split_ifs
      · exact D.hint i₁ hi₁ _ hsymm.1 hsymm.2
      · exact D.hint i₁ hi₁ t h0 h1
      · exact D.hint i₂ hi₂ _ hsymm.1 hsymm.2
      · exact D.hint i₂ hi₂ t h0 h1
      · exact D.hint k hk t h0 h1
    let D0 : CurveDrawing A E :=
      { γ := γ0
        hinj := hD0_inj
        h0 := fun k hk => (hD0_ends k hk).1
        h1 := fun k hk => (hD0_ends k hk).2
        hint := hD0_int
        hsimple := fun a ha b hb heq => by
          apply D.hsimple ha hb; dsimp only; rw [← hends0 a, ← hends0 b]; exact heq
        hfin := fun a ha b hb hne => by
          rw [hrange0 a, hrange0 b]; exact D.hfin a ha b hb hne }
    have hX0 : totalCrossings D0 = totalCrossings D := by
      dsimp only [totalCrossings, D0]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      rw [hrange0 a, hrange0 b]
    have h0eq : D0.γ i₁ 0 = D0.γ i₂ 0 := by
      dsimp only [D0, γ0]
      rw [if_pos rfl, if_neg h12.symm, if_pos rfl]
      by_cases hr1 : D.γ i₁ 1 = D.γ i₂ 0 ∨ D.γ i₁ 1 = D.γ i₂ 1
      · have hrv1 : rev₁ = true := decide_eq_true hr1
        simp only [hrv1, ↓reduceIte, curveReverse_apply, unitInterval.symm_zero]
        rcases hr1 with h1 | h2
        · by_cases h2' : D.γ i₁ 1 = D.γ i₂ 1
          · exfalso; exact curveDrawing_ends_ne D hi₂ (h1.symm.trans h2')
          · have hrv2 : rev₂ = false := by dsimp only [rev₂]; simp [hrv1, h2']
            simp [hrv2, h1]
        · have hrv2 : rev₂ = true := by dsimp only [rev₂]; simp [hrv1, h2]
          simp [hrv2, curveReverse_apply, h2]
      · have hrv1 : rev₁ = false := decide_eq_false hr1
        simp only [hrv1, Bool.false_eq_true, ↓reduceIte]
        have h0or : D.γ i₁ 0 = D.γ i₂ 0 ∨ D.γ i₁ 0 = D.γ i₂ 1 := by tauto
        rcases h0or with h1 | h2
        · by_cases h2' : D.γ i₁ 0 = D.γ i₂ 1
          · exfalso; exact curveDrawing_ends_ne D hi₂ (h1.symm.trans h2')
          · have hrv2 : rev₂ = false := by dsimp only [rev₂]; simp [hrv1, h2']
            simp [hrv2, h1]
        · have hrv2 : rev₂ = true := by dsimp only [rev₂]; simp [hrv1, h2]
          simp [hrv2, curveReverse_apply, h2]
    obtain ⟨D', hlt⟩ := hsame0 D0 h0eq (by dsimp only [D0]; rw [hrange0 i₁, hrange0 i₂]; exact hcr)
    exact ⟨D', hX0 ▸ hlt⟩
  -- Now assume D.γ i₁ 0 = D.γ i₂ 0!
  clear hadj hcr D
  intro D h0eq hcr
  have h1ne : D.γ i₁ 1 ≠ D.γ i₂ 1 := by
    intro heq
    apply h12
    apply D.hsimple hi₁ hi₂
    dsimp only; rw [h0eq, heq]
  -- Step 2: Pick the FIRST interior intersection p = D.γ i₁ t₁ = D.γ i₂ t₂ minimizing t₁!
  let I12 : Set (EuclideanSpace ℝ (Fin 2)) := (Set.range (D.γ i₁) ∩ Set.range (D.γ i₂)) \ (A : Set _)
  have hI12_fin : I12.Finite := D.hfin i₁ hi₁ i₂ hi₂ h12
  let T12 : Finset unitInterval :=
    hI12_fin.toFinset.image (fun x => if h : x ∈ Set.range (D.γ i₁) then h.choose else 0)
  have hT12_ne : T12.Nonempty := by
    obtain ⟨x, hx⟩ := hcr
    exact ⟨_, Finset.mem_image_of_mem _ (hI12_fin.mem_toFinset.mpr hx)⟩
  obtain ⟨t₁, ht₁_mem, ht₁_min⟩ := Finset.exists_min_image T12 id hT12_ne
  obtain ⟨p, hp_fin, hp_t₁⟩ := Finset.mem_image.mp ht₁_mem
  have hp_I12 : p ∈ I12 := hI12_fin.mem_toFinset.mp hp_fin
  have hp_r1 : p ∈ Set.range (D.γ i₁) := hp_I12.1.1
  have hp_r2 : p ∈ Set.range (D.γ i₂) := hp_I12.1.2
  have hp_nA : p ∉ (A : Set _) := hp_I12.2
  have hp_eq1 : D.γ i₁ t₁ = p := by
    rw [← hp_t₁, dif_pos hp_r1]; exact hp_r1.choose_spec
  have ⟨t₂, hp_eq2⟩ := hp_r2
  have ht₁_int : 0 < t₁ ∧ t₁ < 1 := by
    constructor
    · exact lt_of_le_of_ne t₁.2.1 (fun h => hp_nA (hp_eq1 ▸ h ▸ D.h0 i₁ hi₁))
    · exact lt_of_le_of_ne t₁.2.2 (fun h => hp_nA (hp_eq1 ▸ h ▸ D.h1 i₁ hi₁))
  have ht₂_int : 0 < t₂ ∧ t₂ < 1 := by
    constructor
    · exact lt_of_le_of_ne t₂.2.1 (fun h => hp_nA (hp_eq2 ▸ h ▸ D.h0 i₂ hi₂))
    · exact lt_of_le_of_ne t₂.2.2 (fun h => hp_nA (hp_eq2 ▸ h ▸ D.h1 i₂ hi₂))
  have ht₁_first : ∀ s : unitInterval, 0 < s → s < t₁ → D.γ i₁ s ∉ Set.range (D.γ i₂) := by
    intro s hs0 hst hmem2
    have hsnA : D.γ i₁ s ∉ (A : Set _) := D.hint i₁ hi₁ s hs0 (hst.trans ht₁_int.2)
    have hI : D.γ i₁ s ∈ I12 := ⟨⟨⟨s, rfl⟩, hmem2⟩, hsnA⟩
    have hs_in : s ∈ T12 := by
      refine Finset.mem_image.mpr ⟨D.γ i₁ s, hI12_fin.mem_toFinset.mpr hI, ?_⟩
      have hr : D.γ i₁ s ∈ Set.range (D.γ i₁) := ⟨s, rfl⟩
      rw [dif_pos hr]; exact D.hinj i₁ hi₁ hr.choose_spec
    exact not_lt.mpr (ht₁_min s hs_in) hst
  -- Step 3: Let H = {k ∈ E | p ∈ range (γ k)}, choose small ε > 0 isolating B̄(p, ε)
  let H : Finset ℕ := E.filter (fun k => p ∈ Set.range (D.γ k))
  have hi₁H : i₁ ∈ H := Finset.mem_filter.mpr ⟨hi₁, hp_r1⟩
  have hi₂H : i₂ ∈ H := Finset.mem_filter.mpr ⟨hi₂, hp_r2⟩
  -- Collect all bad sets disjoint from {p}: A, range(γ k) for k ∈ E \ H, and other intersections!
  let KnonH : Set (EuclideanSpace ℝ (Fin 2)) :=
    (A : Set _) ∪ ⋃ k ∈ (E \ H), Set.range (D.γ k)
  let Kother : Set (EuclideanSpace ℝ (Fin 2)) :=
    ⋃ k ∈ E, ⋃ m ∈ E.erase k, ((Set.range (D.γ k) ∩ Set.range (D.γ m)) \ (A : Set _)) \ {p}
  have hKnonH_comp : IsCompact KnonH :=
    A.finite_toSet.isCompact.union (Finset.isCompact_biUnion _ fun k _ => isCompact_range (D.γ k).continuous)
  have hKother_fin : Kother.Finite :=
    E.finite_toSet.biUnion fun k hk => (E.erase k).finite_toSet.biUnion fun m hm =>
      (D.hfin k hk m (Finset.mem_erase.mp hm).2 (Finset.mem_erase.mp hm).1.symm).sdiff
  have hK_comp : IsCompact (KnonH ∪ Kother) := hKnonH_comp.union hKother_fin.isCompact
  have hK_disj : Disjoint ({p} : Set _) (KnonH ∪ Kother) := by
    rw [Set.disjoint_singleton_left]
    rintro ((hpA | hmem_nonH) | hmem_other)
    · exact hp_nA hpA
    · simp only [Set.mem_iUnion, Finset.mem_sdiff] at hmem_nonH
      obtain ⟨k, ⟨hkE, hknH⟩, hpr⟩ := hmem_nonH
      exact hknH (Finset.mem_filter.mpr ⟨hkE, hpr⟩)
    · simp only [Kother, Set.mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff, not_true_eq_false,
        and_false, exists_false] at hmem_other
  obtain ⟨d0, hd0, hd0_sep⟩ := exists_pos_dist_of_disjoint_compact isCompact_singleton hK_comp hK_disj
  let ε : ℝ := d0 / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall p ε
  have hB_disj_A : ∀ w ∈ A, w ∉ B := fun w hw hB => by
    have h1 := hd0_sep p rfl w (Or.inl (Or.inl hw))
    have h2 : dist w p ≤ ε := hB
    rw [_root_.dist_comm] at h2; dsimp only [ε] at h2; linarith
  have hB_disj_nonH : ∀ k ∈ E, k ∉ H → ∀ x ∈ Set.range (D.γ k), x ∉ B := fun k hk hknH x hx hB => by
    have h1 := hd0_sep p rfl x (Or.inl (Or.inr (Set.mem_biUnion (Finset.mem_sdiff.mpr ⟨hk, hknH⟩) hx)))
    have h2 : dist x p ≤ ε := hB
    rw [_root_.dist_comm] at h2; dsimp only [ε] at h2; linarith
  have hB_no_other : ∀ k ∈ E, ∀ m ∈ E, k ≠ m → ∀ x,
      x ∈ Set.range (D.γ k) → x ∈ Set.range (D.γ m) → x ∈ B → x = p := by
    intro k hk m hm hne x hxk hxm hxB
    by_contra hxp
    have hxnA : x ∉ (A : Set _) := fun hA => hB_disj_A x hA hxB
    have hmem : x ∈ Kother := by
      refine Set.mem_biUnion hk (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hne.symm, hm⟩) ?_)
      exact ⟨⟨⟨hxk, hxm⟩, hxnA⟩, hxp⟩
    have h1 := hd0_sep p rfl x (Or.inr hmem)
    have h2 : dist x p ≤ ε := hxB
    rw [_root_.dist_comm] at h2; dsimp only [ε] at h2; linarith
  -- Step 4: For every k ∈ H, find first entry t⁻ k and last exit t⁺ k of D.γ k in B̄(p, ε)
  have hex_pm : ∀ k ∈ H, ∃ (tM tP : unitInterval),
      0 < tM ∧ tM < tP ∧ tP < 1 ∧
      dist (D.γ k tM) p = ε ∧ dist (D.γ k tP) p = ε ∧
      (∀ t : unitInterval, t < tM → ε < dist (D.γ k t) p) ∧
      (∀ t : unitInterval, tP < t → ε < dist (D.γ k t) p) ∧
      (∀ t : unitInterval, D.γ k t = p → tM < t ∧ t < tP) := by
    intro k hk
    have hkE : k ∈ E := (Finset.mem_filter.mp hk).1
    obtain ⟨tk, htk⟩ := (Finset.mem_filter.mp hk).2
    let S : Set unitInterval := {t | dist (D.γ k t) p ≤ ε}
    have hS_cl : IsClosed S :=
      isClosed_le (continuous_dist.comp ((D.γ k).continuous.prodMk continuous_const)) continuous_const
    have hS_ne : S.Nonempty := ⟨tk, by simp [S, htk, hε_pos.le]⟩
    obtain ⟨tM, htM_S, htM_min⟩ := hS_cl.isCompact.exists_isMinOn hS_ne continuous_id.continuousOn
    obtain ⟨tP, htP_S, htP_max⟩ := hS_cl.isCompact.exists_isMaxOn hS_ne continuous_id.continuousOn
    have h0_out : ε < dist (D.γ k 0) p := by
      have := hB_disj_A (D.γ k 0) (D.h0 k hkE); exact not_le.mp this
    have h1_out : ε < dist (D.γ k 1) p := by
      have := hB_disj_A (D.γ k 1) (D.h1 k hkE); exact not_le.mp this
    have htM_pos : 0 < tM := lt_of_le_of_ne tM.2.1 (fun h => by
      have : dist (D.γ k 0) p ≤ ε := h ▸ htM_S; linarith)
    have htP_lt1 : tP < 1 := lt_of_le_of_ne tP.2.2 (fun h => by
      have : dist (D.γ k 1) p ≤ ε := h ▸ htP_S; linarith)
    have htM_lt : ∀ t : unitInterval, t < tM → ε < dist (D.γ k t) p := fun t h => by
      by_contra hle; push Not at hle; exact not_lt.mpr (htM_min hle) h
    have htP_gt : ∀ t : unitInterval, tP < t → ε < dist (D.γ k t) p := fun t h => by
      by_contra hle; push Not at hle; exact not_lt.mpr (htP_max hle) h
    have htM_dist : dist (D.γ k tM) p = ε := by
      apply le_antisymm htM_S
      by_contra hlt; push Not at hlt
      have hopen : IsOpen {t : unitInterval | dist (D.γ k t) p < ε} :=
        isOpen_lt (continuous_dist.comp ((D.γ k).continuous.prodMk continuous_const)) continuous_const
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hlt)
      have hpos : 0 < tM.1 := htM_pos
      have hm0 : 0 < min (r / 2) (tM.1 / 2) := lt_min (by linarith) (by linarith)
      have hm1 : min (r / 2) (tM.1 / 2) ≤ r / 2 := min_le_left _ _
      have hm2 : min (r / 2) (tM.1 / 2) ≤ tM.1 / 2 := min_le_right _ _
      let t : unitInterval := ⟨tM.1 - min (r / 2) (tM.1 / 2), ⟨by linarith, by have := tM.2.2; linarith⟩⟩
      have htb : t ∈ Metric.ball tM r := by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
        have hsub : t.1 - tM.1 = -min (r / 2) (tM.1 / 2) := by dsimp only [t]; ring
        rw [hsub, abs_neg, abs_of_pos hm0]; linarith
      exact not_lt.mpr (htM_lt t (show t.1 < tM.1 by dsimp only [t]; linarith)).le (hball htb)
    have htP_dist : dist (D.γ k tP) p = ε := by
      apply le_antisymm htP_S
      by_contra hlt; push Not at hlt
      have hopen : IsOpen {t : unitInterval | dist (D.γ k t) p < ε} :=
        isOpen_lt (continuous_dist.comp ((D.γ k).continuous.prodMk continuous_const)) continuous_const
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hlt)
      have hlt1 : tP.1 < 1 := htP_lt1
      have hm0 : 0 < min (r / 2) ((1 - tP.1) / 2) := lt_min (by linarith) (by linarith)
      have hm1 : min (r / 2) ((1 - tP.1) / 2) ≤ r / 2 := min_le_left _ _
      have hm2 : min (r / 2) ((1 - tP.1) / 2) ≤ (1 - tP.1) / 2 := min_le_right _ _
      let t : unitInterval := ⟨tP.1 + min (r / 2) ((1 - tP.1) / 2), ⟨by have := tP.2.1; linarith, by linarith⟩⟩
      have htb : t ∈ Metric.ball tP r := by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
        have hsub : t.1 - tP.1 = min (r / 2) ((1 - tP.1) / 2) := by dsimp only [t]; ring
        rw [hsub, abs_of_pos hm0]; linarith
      exact not_lt.mpr (htP_gt t (show tP.1 < t.1 by dsimp only [t]; linarith)).le (hball htb)
    have htk_between : ∀ t : unitInterval, D.γ k t = p → tM < t ∧ t < tP := by
      intro t ht
      have htS : t ∈ S := by simp [S, ht, hε_pos.le]
      constructor
      · exact lt_of_le_of_ne (htM_min htS) (fun h => by
          have : dist (D.γ k t) p = ε := h ▸ htM_dist
          rw [ht, _root_.dist_self] at this; linarith)
      · exact lt_of_le_of_ne (htP_max htS) (fun h => by
          have : dist (D.γ k t) p = ε := h ▸ htP_dist
          rw [ht, _root_.dist_self] at this; linarith)
    have htMP : tM < tP := (htk_between tk htk).1.trans (htk_between tk htk).2
    exact ⟨tM, tP, htM_pos, htMP, htP_lt1, htM_dist, htP_dist, htM_lt, htP_gt, htk_between⟩
  let tM (k : ℕ) : unitInterval := if h : k ∈ H then (hex_pm k h).choose else 0
  let tP (k : ℕ) : unitInterval := if h : k ∈ H then (hex_pm k h).choose_spec.choose else 1
  have hpm_spec : ∀ k ∈ H,
      0 < tM k ∧ tM k < tP k ∧ tP k < 1 ∧
      dist (D.γ k (tM k)) p = ε ∧ dist (D.γ k (tP k)) p = ε ∧
      (∀ t : unitInterval, t < tM k → ε < dist (D.γ k t) p) ∧
      (∀ t : unitInterval, tP k < t → ε < dist (D.γ k t) p) ∧
      (∀ t : unitInterval, D.γ k t = p → tM k < t ∧ t < tP k) := by
    intro k hk; dsimp only [tM, tP]; rw [dif_pos hk, dif_pos hk]
    exact (hex_pm k hk).choose_spec.choose_spec
  let aPt (k : ℕ) := D.γ k (tM k)
  let bPt (k : ℕ) := D.γ k (tP k)
  -- All 2*|H| sphere points {aPt k, bPt k | k ∈ H} are pairwise distinct!
  have hab_ne : ∀ k ∈ H, aPt k ≠ bPt k := fun k hk h => by
    have hkE := (Finset.mem_filter.mp hk).1
    exact (hpm_spec k hk).2.1.ne (D.hinj k hkE h)
  have hpts_disj : ∀ k ∈ H, ∀ m ∈ H, k ≠ m →
      aPt k ≠ aPt m ∧ aPt k ≠ bPt m ∧ bPt k ≠ aPt m ∧ bPt k ≠ bPt m := by
    intro k hk m hm hne
    have hkE := (Finset.mem_filter.mp hk).1
    have hmE := (Finset.mem_filter.mp hm).1
    have hsp_k := hpm_spec k hk
    have hsp_m := hpm_spec m hm
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq
    · have hp' := hB_no_other k hkE m hmE hne (aPt k) ⟨tM k, rfl⟩ ⟨tM m, heq.symm⟩ hsp_k.2.2.2.1.le
      have hdist : dist (aPt k) p = ε := hsp_k.2.2.2.1
      rw [hp', _root_.dist_self] at hdist; linarith
    · have hp' := hB_no_other k hkE m hmE hne (aPt k) ⟨tM k, rfl⟩ ⟨tP m, heq.symm⟩ hsp_k.2.2.2.1.le
      have hdist : dist (aPt k) p = ε := hsp_k.2.2.2.1
      rw [hp', _root_.dist_self] at hdist; linarith
    · have hp' := hB_no_other k hkE m hmE hne (bPt k) ⟨tP k, rfl⟩ ⟨tM m, heq.symm⟩ hsp_k.2.2.2.2.1.le
      have hdist : dist (bPt k) p = ε := hsp_k.2.2.2.2.1
      rw [hp', _root_.dist_self] at hdist; linarith
    · have hp' := hB_no_other k hkE m hmE hne (bPt k) ⟨tP k, rfl⟩ ⟨tP m, heq.symm⟩ hsp_k.2.2.2.2.1.le
      have hdist : dist (bPt k) p = ε := hsp_k.2.2.2.2.1
      rw [hp', _root_.dist_self] at hdist; linarith
  -- Helper: standard chord-shortcut for any k ∈ H
  have hshort_ok : ∀ k ∈ H,
      let γk := curveSpliceChord (D.γ k) (D.γ k) (tM k) (tP k)
      Function.Injective γk ∧
      γk 0 = D.γ k 0 ∧ γk 1 = D.γ k 1 ∧
      (∀ t : unitInterval, 0 < t → t < 1 → γk t ∉ A) ∧
      Set.range γk \ B ⊆ Set.range (D.γ k) \ B ∧
      Set.range γk ∩ B = seg2 (aPt k) (bPt k) := by
    intro k hk
    have hkE := (Finset.mem_filter.mp hk).1
    have hsp := hpm_spec k hk
    have hrange := curveSpliceChord_range (D.γ k) (D.γ k) (tM k) (tP k) hsp.1 hsp.2.2.1
    have hch_B : seg2 (aPt k) (bPt k) ⊆ B :=
      fun _ hx => dist_seg2_le hsp.2.2.2.1.le hsp.2.2.2.2.1.le hx
    have hinj : Function.Injective (curveSpliceChord (D.γ k) (D.γ k) (tM k) (tP k)) := by
      apply curveSpliceChord_inj hsp.1 hsp.2.2.1 (D.hinj k hkE) (D.hinj k hkE) (hab_ne k hk)
      · intro s hs hmem
        have h1 := hsp.2.2.2.2.2.1 s hs
        have h2 : dist (D.γ k s) p ≤ ε := hch_B hmem
        linarith
      · intro s hs hmem
        have h1 := hsp.2.2.2.2.2.2.1 s hs
        have h2 : dist (D.γ k s) p ≤ ε := hch_B hmem
        linarith
      · intro s₁ hs₁ s₂ hs₂ heq
        have hss := D.hinj k hkE heq
        subst hss
        exact not_lt.mpr (hs₂.trans hs₁) hsp.2.1
    refine ⟨hinj, curveSpliceChord_zero _ _ _ _, curveSpliceChord_one _ _ _ _, ?_, ?_, ?_⟩
    · intro t h0 h1 hA
      have hmem : curveSpliceChord (D.γ k) (D.γ k) (tM k) (tP k) t ∈ Set.range (curveSpliceChord (D.γ k) (D.γ k) (tM k) (tP k)) := ⟨t, rfl⟩
      rw [hrange] at hmem
      rcases hmem with (⟨s, ⟨_, hs1⟩, heq⟩ | hseg) | ⟨s, ⟨hs0, _⟩, heq⟩
      · have hs0' : s = 0 := by
          by_contra hne
          exact D.hint k hkE s (lt_of_le_of_ne s.2.1 (Ne.symm hne)) (lt_of_le_of_lt hs1 (hsp.2.1.trans hsp.2.2.1)) (heq ▸ hA)
        subst hs0'
        exact h0.ne' (hinj (heq.symm.trans (curveSpliceChord_zero _ _ _ _).symm))
      · exact hB_disj_A _ hA (hch_B hseg)
      · have hs1' : s = 1 := by
          by_contra hne
          exact D.hint k hkE s (lt_of_lt_of_le (hsp.1.trans hsp.2.1) hs0) (lt_of_le_of_ne s.2.2 hne) (heq ▸ hA)
        subst hs1'
        exact h1.ne (hinj (heq.symm.trans (curveSpliceChord_one _ _ _ _).symm))
    · rintro x ⟨hx, hxnB⟩
      rw [hrange] at hx
      rcases hx with (⟨s, _, rfl⟩ | hseg) | ⟨s, _, rfl⟩
      · exact ⟨⟨s, rfl⟩, hxnB⟩
      · exact (hxnB (hch_B hseg)).elim
      · exact ⟨⟨s, rfl⟩, hxnB⟩
    · ext x; constructor
      · rintro ⟨hx, hxB⟩
        rw [hrange] at hx
        rcases hx with (⟨s, ⟨_, hs1⟩, rfl⟩ | hseg) | ⟨s, ⟨hs0, _⟩, rfl⟩
        · have hs_eq : s = tM k := le_antisymm hs1 (by
            by_contra hlt; push Not at hlt
            exact not_lt.mpr hxB (hsp.2.2.2.2.2.1 s hlt))
          subst hs_eq; exact ⟨0, le_refl _, zero_le_one, by simp [aPt]⟩
        · exact hseg
        · have hs_eq : s = tP k := le_antisymm (by
            by_contra hlt; push Not at hlt
            exact not_lt.mpr hxB (hsp.2.2.2.2.2.2.1 s hlt)) hs0
          subst hs_eq; exact ⟨1, zero_le_one, le_refl _, by simp [bPt]⟩
      · intro hseg
        exact ⟨by rw [hrange]; exact Or.inl (Or.inr hseg), hch_B hseg⟩
  -- Apply 4-point circle chord lemma to aPt i₁, bPt i₁, aPt i₂, bPt i₂!
  have hsp1 := hpm_spec i₁ hi₁H
  have hsp2 := hpm_spec i₂ hi₂H
  have hsp1_lt : ∀ t : unitInterval, t < tM i₁ → ε < dist (D.γ i₁ t) p := hsp1.2.2.2.2.2.1
  have hsp1_gt : ∀ t : unitInterval, tP i₁ < t → ε < dist (D.γ i₁ t) p := hsp1.2.2.2.2.2.2.1
  have hsp2_lt : ∀ t : unitInterval, t < tM i₂ → ε < dist (D.γ i₂ t) p := hsp2.2.2.2.2.2.1
  have hsp2_gt : ∀ t : unitInterval, tP i₂ < t → ε < dist (D.γ i₂ t) p := hsp2.2.2.2.2.2.2.1
  obtain ⟨haa, hab12, hba21, hbb⟩ := hpts_disj i₁ hi₁H i₂ hi₂H h12
  rcases four_point_circle_chords hε_pos hsp1.2.2.2.1 hsp1.2.2.2.2.1 hsp2.2.2.2.1 hsp2.2.2.2.2.1
      (hab_ne i₁ hi₁H) haa hab12 hba21 hbb (hab_ne i₂ hi₂H) with hUncross | hSwap
  · -- OPTION A: [a₁, b₁] ∩ [a₂, b₂] = ∅! Shortcut every k ∈ H to [a_k, b_k]!
    let γ' (k : ℕ) : C(unitInterval, EuclideanSpace ℝ (Fin 2)) :=
      if k ∈ H then curveSpliceChord (D.γ k) (D.γ k) (tM k) (tP k) else D.γ k
    have hγ'_range_out : ∀ k ∈ E, Set.range (γ' k) \ B ⊆ Set.range (D.γ k) \ B := by
      intro k hk; dsimp only [γ']; split_ifs with hkH
      · exact (hshort_ok k hkH).2.2.2.2.1
      · exact Set.Subset.rfl
    have hγ'_range_in : ∀ k ∈ E, Set.range (γ' k) ∩ B = if k ∈ H then seg2 (aPt k) (bPt k) else ∅ := by
      intro k hk; dsimp only [γ']; split_ifs with hkH
      · exact (hshort_ok k hkH).2.2.2.2.2
      · ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hx, hxB⟩; exact hB_disj_nonH k hk hkH x hx hxB
    have hpair_fin : ∀ k ∈ E, ∀ m ∈ E, k ≠ m →
        ((Set.range (γ' k) ∩ Set.range (γ' m)) \ (A : Set _)).Finite := by
      intro k hk m hm hne
      have hsub : (Set.range (γ' k) ∩ Set.range (γ' m)) \ (A : Set _) ⊆
          ((Set.range (D.γ k) ∩ Set.range (D.γ m)) \ (A : Set _)) ∪
          ((Set.range (γ' k) ∩ B) ∩ (Set.range (γ' m) ∩ B)) := by
        intro x ⟨⟨hxk, hxm⟩, hxnA⟩
        by_cases hxB : x ∈ B
        · exact Or.inr ⟨⟨hxk, hxB⟩, ⟨hxm, hxB⟩⟩
        · exact Or.inl ⟨⟨(hγ'_range_out k hk ⟨hxk, hxB⟩).1, (hγ'_range_out m hm ⟨hxm, hxB⟩).1⟩, hxnA⟩
      have hin_fin : ((Set.range (γ' k) ∩ B) ∩ (Set.range (γ' m) ∩ B)).Finite := by
        rw [hγ'_range_in k hk, hγ'_range_in m hm]
        split_ifs with hkH hmH
        · obtain ⟨d1, d2, d3, d4⟩ := hpts_disj k hkH m hmH hne
          exact (two_circle_chords_inter_subsingleton
            (hpm_spec k hkH).2.2.2.1 (hpm_spec k hkH).2.2.2.2.1
            (hpm_spec m hmH).2.2.2.1 (hpm_spec m hmH).2.2.2.2.1
            (hab_ne k hkH) d1 d2 d3 d4 (hab_ne m hmH)).finite
        · simp
        · simp
        · simp
      exact ((D.hfin k hk m hm hne).union hin_fin).subset hsub
    let D' : CurveDrawing A E :=
      { γ := γ'
        hinj := fun k hk => by dsimp only [γ']; split_ifs with hkH; exact (hshort_ok k hkH).1; exact D.hinj k hk
        h0 := fun k hk => by dsimp only [γ']; split_ifs with hkH; rw [(hshort_ok k hkH).2.1]; exact D.h0 k hk; exact D.h0 k hk
        h1 := fun k hk => by dsimp only [γ']; split_ifs with hkH; rw [(hshort_ok k hkH).2.2.1]; exact D.h1 k hk; exact D.h1 k hk
        hint := fun k hk t h0 h1 => by
          dsimp only [γ']; split_ifs with hkH; exact (hshort_ok k hkH).2.2.2.1 t h0 h1; exact D.hint k hk t h0 h1
        hsimple := fun a ha b hb heq => by
          apply D.hsimple ha hb
          have ha0 : γ' a 0 = D.γ a 0 := by dsimp only [γ']; split_ifs with h; exact (hshort_ok a h).2.1; rfl
          have ha1 : γ' a 1 = D.γ a 1 := by dsimp only [γ']; split_ifs with h; exact (hshort_ok a h).2.2.1; rfl
          have hb0 : γ' b 0 = D.γ b 0 := by dsimp only [γ']; split_ifs with h; exact (hshort_ok b h).2.1; rfl
          have hb1 : γ' b 1 = D.γ b 1 := by dsimp only [γ']; split_ifs with h; exact (hshort_ok b h).2.2.1; rfl
          dsimp only at heq
          rwa [ha0, ha1, hb0, hb1] at heq
        hfin := hpair_fin }
    -- Compare every pair (k, m): c' k m ≤ c k m, and for {i₁, i₂} strictly drops by ≥ 1!
    have hpair_le : ∀ k ∈ E, ∀ m ∈ E, k ≠ m →
        ((Set.range (γ' k) ∩ Set.range (γ' m)) \ (A : Set _)).ncard ≤
        ((Set.range (D.γ k) ∩ Set.range (D.γ m)) \ (A : Set _)).ncard := by
      intro k hk m hm hne
      rw [ncard_split_ball (B := B) (hpair_fin k hk m hm hne),
          ncard_split_ball (B := B) (D.hfin k hk m hm hne)]
      have hout : (((Set.range (γ' k) ∩ Set.range (γ' m)) \ (A : Set _)) \ B).ncard ≤
          (((Set.range (D.γ k) ∩ Set.range (D.γ m)) \ (A : Set _)) \ B).ncard := by
        apply Set.ncard_le_ncard _ (D.hfin k hk m hm hne).sdiff
        rintro x ⟨⟨⟨hxk, hxm⟩, hxnA⟩, hxnB⟩
        exact ⟨⟨⟨(hγ'_range_out k hk ⟨hxk, hxnB⟩).1, (hγ'_range_out m hm ⟨hxm, hxnB⟩).1⟩, hxnA⟩, hxnB⟩
      have hin : (((Set.range (γ' k) ∩ Set.range (γ' m)) \ (A : Set _)) ∩ B).ncard ≤
          (((Set.range (D.γ k) ∩ Set.range (D.γ m)) \ (A : Set _)) ∩ B).ncard := by
        by_cases hkmH : k ∈ H ∧ m ∈ H
        · have hsub1 : ((Set.range (γ' k) ∩ Set.range (γ' m)) \ (A : Set _)) ∩ B ⊆
              seg2 (aPt k) (bPt k) ∩ seg2 (aPt m) (bPt m) := by
            rintro x ⟨⟨⟨hxk, hxm⟩, _⟩, hxB⟩
            have h1 : x ∈ Set.range (γ' k) ∩ B := ⟨hxk, hxB⟩
            have h2 : x ∈ Set.range (γ' m) ∩ B := ⟨hxm, hxB⟩
            rw [hγ'_range_in k hk, if_pos hkmH.1] at h1
            rw [hγ'_range_in m hm, if_pos hkmH.2] at h2
            exact ⟨h1, h2⟩
          obtain ⟨d1, d2, d3, d4⟩ := hpts_disj k hkmH.1 m hkmH.2 hne
          have hsub_ss := (two_circle_chords_inter_subsingleton
            (hpm_spec k hkmH.1).2.2.2.1 (hpm_spec k hkmH.1).2.2.2.2.1
            (hpm_spec m hkmH.2).2.2.2.1 (hpm_spec m hkmH.2).2.2.2.2.1
            (hab_ne k hkmH.1) d1 d2 d3 d4 (hab_ne m hkmH.2)).anti hsub1
          have hle1 : (((Set.range (γ' k) ∩ Set.range (γ' m)) \ (A : Set _)) ∩ B).ncard ≤ 1 :=
            ncard_le_one_of_subsingleton hsub_ss
          have hge1 : 1 ≤ (((Set.range (D.γ k) ∩ Set.range (D.γ m)) \ (A : Set _)) ∩ B).ncard := by
            have hp_in : p ∈ ((Set.range (D.γ k) ∩ Set.range (D.γ m)) \ (A : Set _)) ∩ B :=
              ⟨⟨⟨(Finset.mem_filter.mp hkmH.1).2, (Finset.mem_filter.mp hkmH.2).2⟩, hp_nA⟩,
                Metric.mem_closedBall_self hε_pos.le⟩
            exact Set.ncard_pos ((D.hfin k hk m hm hne).inter_of_left B) |>.mpr ⟨p, hp_in⟩
          omega
        · have hemp : ((Set.range (γ' k) ∩ Set.range (γ' m)) \ (A : Set _)) ∩ B = ∅ := by
            ext x; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false]
            rintro ⟨⟨⟨hxk, hxm⟩, _⟩, hxB⟩
            by_cases hkH : k ∈ H
            · have hmH : m ∉ H := fun h => hkmH ⟨hkH, h⟩
              have h2 : x ∈ Set.range (γ' m) ∩ B := ⟨hxm, hxB⟩
              rw [hγ'_range_in m hm, if_neg hmH] at h2; exact h2
            · have h1 : x ∈ Set.range (γ' k) ∩ B := ⟨hxk, hxB⟩
              rw [hγ'_range_in k hk, if_neg hkH] at h1; exact h1
          rw [hemp, Set.ncard_empty]; exact Nat.zero_le _
      omega
    have hpair_drop : ∀ k m, (k = i₁ ∧ m = i₂) ∨ (k = i₂ ∧ m = i₁) →
        ((Set.range (γ' k) ∩ Set.range (γ' m)) \ (A : Set _)).ncard + 1 ≤
        ((Set.range (D.γ k) ∩ Set.range (D.γ m)) \ (A : Set _)).ncard := by
      intro k m hkm
      have hkE : k ∈ E := by rcases hkm with ⟨hk, _⟩ | ⟨hk, _⟩ <;> rw [hk] <;> assumption
      have hmE : m ∈ E := by rcases hkm with ⟨_, hm⟩ | ⟨_, hm⟩ <;> rw [hm] <;> assumption
      have hne : k ≠ m := by rcases hkm with ⟨hk, hm⟩ | ⟨hk, hm⟩ <;> rw [hk, hm]; exact h12; exact h12.symm
      rw [ncard_split_ball (B := B) (hpair_fin k hkE m hmE hne),
          ncard_split_ball (B := B) (D.hfin k hkE m hmE hne)]
      have hout : (((Set.range (γ' k) ∩ Set.range (γ' m)) \ (A : Set _)) \ B).ncard ≤
          (((Set.range (D.γ k) ∩ Set.range (D.γ m)) \ (A : Set _)) \ B).ncard := by
        apply Set.ncard_le_ncard _ (D.hfin k hkE m hmE hne).sdiff
        rintro x ⟨⟨⟨hxk, hxm⟩, hxnA⟩, hxnB⟩
        exact ⟨⟨⟨(hγ'_range_out k hkE ⟨hxk, hxnB⟩).1, (hγ'_range_out m hmE ⟨hxm, hxnB⟩).1⟩, hxnA⟩, hxnB⟩
      have hin0 : ((Set.range (γ' k) ∩ Set.range (γ' m)) \ (A : Set _)) ∩ B = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨⟨hxk, hxm⟩, _⟩, hxB⟩
        rcases hkm with ⟨hk, hm⟩ | ⟨hk, hm⟩
        · rw [hk] at hxk; rw [hm] at hxm
          have h1 : x ∈ seg2 (aPt i₁) (bPt i₁) := by
            have : x ∈ Set.range (γ' i₁) ∩ B := ⟨hxk, hxB⟩
            rwa [hγ'_range_in i₁ hi₁, if_pos hi₁H] at this
          have h2 : x ∈ seg2 (aPt i₂) (bPt i₂) := by
            have : x ∈ Set.range (γ' i₂) ∩ B := ⟨hxm, hxB⟩
            rwa [hγ'_range_in i₂ hi₂, if_pos hi₂H] at this
          exact (hUncross ▸ ⟨h1, h2⟩ : x ∈ (∅ : Set _))
        · rw [hk] at hxk; rw [hm] at hxm
          have h1 : x ∈ seg2 (aPt i₂) (bPt i₂) := by
            have : x ∈ Set.range (γ' i₂) ∩ B := ⟨hxk, hxB⟩
            rwa [hγ'_range_in i₂ hi₂, if_pos hi₂H] at this
          have h2 : x ∈ seg2 (aPt i₁) (bPt i₁) := by
            have : x ∈ Set.range (γ' i₁) ∩ B := ⟨hxm, hxB⟩
            rwa [hγ'_range_in i₁ hi₁, if_pos hi₁H] at this
          exact (hUncross ▸ ⟨h2, h1⟩ : x ∈ (∅ : Set _))
      have hge1 : 1 ≤ (((Set.range (D.γ k) ∩ Set.range (D.γ m)) \ (A : Set _)) ∩ B).ncard := by
        have hp_in : p ∈ ((Set.range (D.γ k) ∩ Set.range (D.γ m)) \ (A : Set _)) ∩ B := by
          refine ⟨⟨⟨?_, ?_⟩, hp_nA⟩, Metric.mem_closedBall_self hε_pos.le⟩
          · rcases hkm with ⟨hk, _⟩ | ⟨hk, _⟩ <;> rw [hk]; exact hp_r1; exact hp_r2
          · rcases hkm with ⟨_, hm⟩ | ⟨_, hm⟩ <;> rw [hm]; exact hp_r2; exact hp_r1
        exact (Set.ncard_pos ((D.hfin k hkE m hmE hne).inter_of_left B)).mpr ⟨p, hp_in⟩
      rw [hin0, Set.ncard_empty]; omega
    refine ⟨D', ?_⟩
    -- Sum drop over E × E
    let c (k m : ℕ) := ((Set.range (D.γ k) ∩ Set.range (D.γ m)) \ (A : Set _)).ncard
    let c' (k m : ℕ) := ((Set.range (γ' k) ∩ Set.range (γ' m)) \ (A : Set _)).ncard
    have hrow : ∀ k ∈ E, (∑ m ∈ E.erase k, c' k m) + (if k = i₁ ∨ k = i₂ then 1 else 0) ≤
        ∑ m ∈ E.erase k, c k m := by
      intro k hk
      split_ifs with hk12
      · rcases hk12 with hk1 | hk2
        · rw [hk1]
          have hi2_er : i₂ ∈ E.erase i₁ := Finset.mem_erase.mpr ⟨h12.symm, hi₂⟩
          rw [← Finset.add_sum_erase _ _ hi2_er, ← Finset.add_sum_erase _ _ hi2_er]
          have hd : c' i₁ i₂ + 1 ≤ c i₁ i₂ := hpair_drop i₁ i₂ (Or.inl ⟨rfl, rfl⟩)
          have hrest : ∑ m ∈ (E.erase i₁).erase i₂, c' i₁ m ≤ ∑ m ∈ (E.erase i₁).erase i₂, c i₁ m :=
            Finset.sum_le_sum fun m hm => hpair_le i₁ hi₁ m (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).2
              (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1.symm
          omega
        · rw [hk2]
          have hi1_er : i₁ ∈ E.erase i₂ := Finset.mem_erase.mpr ⟨h12, hi₁⟩
          rw [← Finset.add_sum_erase _ _ hi1_er, ← Finset.add_sum_erase _ _ hi1_er]
          have hd : c' i₂ i₁ + 1 ≤ c i₂ i₁ := hpair_drop i₂ i₁ (Or.inr ⟨rfl, rfl⟩)
          have hrest : ∑ m ∈ (E.erase i₂).erase i₁, c' i₂ m ≤ ∑ m ∈ (E.erase i₂).erase i₁, c i₂ m :=
            Finset.sum_le_sum fun m hm => hpair_le i₂ hi₂ m (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).2
              (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1.symm
          omega
      · rw [add_zero]
        exact Finset.sum_le_sum fun m hm => hpair_le k hk m (Finset.mem_erase.mp hm).2 (Finset.mem_erase.mp hm).1.symm
    have hsum := Finset.sum_le_sum hrow
    rw [Finset.sum_add_distrib] at hsum
    have h2 : ∑ k ∈ E, (if k = i₁ ∨ k = i₂ then (1 : ℕ) else 0) = 2 := by
      rw [← Finset.card_filter]
      have hf : E.filter (fun k => k = i₁ ∨ k = i₂) = {i₁, i₂} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact And.right
        · rintro (rfl | rfl); exact ⟨hi₁, Or.inl rfl⟩; exact ⟨hi₂, Or.inr rfl⟩
      rw [hf, Finset.card_pair h12]
    rw [h2] at hsum
    exact hsum
  · -- OPTION B: [a₁, b₂] ∩ [a₂, b₁] = ∅! Swap prefixes/tails of i₁, i₂ across B̄(p, ε)!
    -- First build γ'₂ = γ₁[0..tM i₁] ++ [a₁, b₂] ++ γ₂[tP i₂..1] (automatically injective!)
    let γ₂' := curveSpliceChord (D.γ i₁) (D.γ i₂) (tM i₁) (tP i₂)
    have hch12_B : seg2 (aPt i₁) (bPt i₂) ⊆ B :=
      fun _ hx => dist_seg2_le hsp1.2.2.2.1.le hsp2.2.2.2.2.1.le hx
    have hγ₂'_range := curveSpliceChord_range (D.γ i₁) (D.γ i₂) (tM i₁) (tP i₂) hsp1.1 hsp2.2.2.1
    have hγ₂'_inj : Function.Injective γ₂' := by
      apply curveSpliceChord_inj hsp1.1 hsp2.2.2.1 (D.hinj i₁ hi₁) (D.hinj i₂ hi₂) hab12
      · intro s hs hmem
        have h1 := hsp1_lt s hs
        have h2 : dist (D.γ i₁ s) p ≤ ε := hch12_B hmem
        linarith
      · intro s hs hmem
        have h1 := hsp2_gt s hs
        have h2 : dist (D.γ i₂ s) p ≤ ε := hch12_B hmem
        linarith
      · intro s₁ hs₁ s₂ hs₂ heq
        by_cases hs10 : s₁ = 0
        · subst hs10
          have : D.γ i₂ 0 = D.γ i₂ s₂ := h0eq.symm.trans heq
          have : (0 : unitInterval) = s₂ := D.hinj i₂ hi₂ this
          exact (hsp2.1.trans hsp2.2.1).not_ge (this ▸ hs₂)
        · have hs1_lt : s₁ < t₁ := lt_of_le_of_lt hs₁ (hsp1.2.2.2.2.2.2.2 t₁ hp_eq1).1
          exact ht₁_first s₁ (lt_of_le_of_ne s₁.2.1 (Ne.symm hs10)) hs1_lt ⟨s₂, heq.symm⟩
    have hγ₂'_0 : γ₂' 0 = D.γ i₂ 0 := (curveSpliceChord_zero _ _ _ _).trans h0eq
    have hγ₂'_1 : γ₂' 1 = D.γ i₂ 1 := curveSpliceChord_one _ _ _ _
    have hγ₂'_int : ∀ t : unitInterval, 0 < t → t < 1 → γ₂' t ∉ A := by
      intro t h0 h1 hA
      have hmem : γ₂' t ∈ Set.range γ₂' := ⟨t, rfl⟩
      rw [hγ₂'_range] at hmem
      rcases hmem with (⟨s, ⟨_, hs1⟩, heq⟩ | hseg) | ⟨s, ⟨hs0, _⟩, heq⟩
      · have hs0' : s = 0 := by
          by_contra hne
          exact D.hint i₁ hi₁ s (lt_of_le_of_ne s.2.1 (Ne.symm hne)) (lt_of_le_of_lt hs1 (hsp1.2.1.trans hsp1.2.2.1)) (heq ▸ hA)
        subst hs0'
        exact h0.ne' (hγ₂'_inj (heq.symm.trans (curveSpliceChord_zero _ _ _ _).symm))
      · exact hB_disj_A _ hA (hch12_B hseg)
      · have hs1' : s = 1 := by
          by_contra hne
          exact D.hint i₂ hi₂ s (lt_of_lt_of_le (hsp2.1.trans hsp2.2.1) hs0) (lt_of_le_of_ne s.2.2 hne) (heq ▸ hA)
        subst hs1'
        exact h1.ne (hγ₂'_inj (heq.symm.trans (curveSpliceChord_one _ _ _ _).symm))
    have hγ₂'_inB : Set.range γ₂' ∩ B = seg2 (aPt i₁) (bPt i₂) := by
      ext x; constructor
      · rintro ⟨hx, hxB⟩; rw [hγ₂'_range] at hx
        rcases hx with (⟨s, ⟨_, hs1⟩, rfl⟩ | hseg) | ⟨s, ⟨hs0, _⟩, rfl⟩
        · have hs_eq : s = tM i₁ := le_antisymm hs1 (by
            by_contra hlt; push Not at hlt; exact not_lt.mpr hxB (hsp1_lt s hlt))
          subst hs_eq; exact ⟨0, le_refl _, zero_le_one, by simp [aPt]⟩
        · exact hseg
        · have hs_eq : s = tP i₂ := le_antisymm (by
            by_contra hlt; push Not at hlt; exact not_lt.mpr hxB (hsp2_gt s hlt)) hs0
          subst hs_eq; exact ⟨1, zero_le_one, le_refl _, by simp [bPt]⟩
      · intro hseg; exact ⟨by rw [hγ₂'_range]; exact Or.inl (Or.inr hseg), hch12_B hseg⟩
    -- Next build γ'₁: either shortcut γ₂[0..s₀] ++ γ₁[u₀..1] if self-intersection exists, else splice chord [a₂, b₁]!
    have hγ₁'_ex : ∃ γ₁' : C(unitInterval, EuclideanSpace ℝ (Fin 2)),
        Function.Injective γ₁' ∧ γ₁' 0 = D.γ i₁ 0 ∧ γ₁' 1 = D.γ i₁ 1 ∧
        (∀ t : unitInterval, 0 < t → t < 1 → γ₁' t ∉ A) ∧
        Set.range γ₁' \ B ⊆ (D.γ i₂ '' Set.Icc 0 (tM i₂)) ∪ (D.γ i₁ '' Set.Icc (tP i₁) 1) ∧
        Set.range γ₁' ∩ B ⊆ seg2 (aPt i₂) (bPt i₁) := by
      let Sself : Set (EuclideanSpace ℝ (Fin 2)) :=
        (D.γ i₂ '' Set.Icc 0 (tM i₂)) ∩ (D.γ i₁ '' Set.Icc (tP i₁) 1)
      by_cases hself : Sself.Nonempty
      · -- Self-intersection exists: excise loop at minimum s₀ along γ₂!
        have hSself_sub : Sself ⊆ I12 := by
          rintro x ⟨⟨s, ⟨_, hs1⟩, rfl⟩, ⟨u, ⟨hu0, _⟩, hu_eq⟩⟩
          refine ⟨⟨⟨u, hu_eq⟩, ⟨s, rfl⟩⟩, fun hA => ?_⟩
          by_cases hs0 : s = 0
          · subst hs0
            have : D.γ i₁ u = D.γ i₁ 0 := hu_eq.trans h0eq.symm
            exact (hsp1.1.trans hsp1.2.1).not_ge (D.hinj i₁ hi₁ this ▸ hu0)
          · exact D.hint i₂ hi₂ s (lt_of_le_of_ne s.2.1 (Ne.symm hs0))
              (lt_of_le_of_lt hs1 (hsp2.2.1.trans hsp2.2.2.1)) hA
        have hSself_fin : Sself.Finite := hI12_fin.subset hSself_sub
        let Ts : Finset unitInterval :=
          hSself_fin.toFinset.image (fun x => if h : x ∈ Set.range (D.γ i₂) then h.choose else 0)
        have hTs_ne : Ts.Nonempty := by
          obtain ⟨x, hx⟩ := hself
          exact ⟨_, Finset.mem_image_of_mem _ (hSself_fin.mem_toFinset.mpr hx)⟩
        obtain ⟨s₀, hs₀_mem, hs₀_min⟩ := Finset.exists_min_image Ts id hTs_ne
        obtain ⟨q, hq_fin, hq_s₀⟩ := Finset.mem_image.mp hs₀_mem
        have hq_S : q ∈ Sself := hSself_fin.mem_toFinset.mp hq_fin
        have hq_r2 : q ∈ Set.range (D.γ i₂) := by rcases hq_S.1 with ⟨s, _, rfl⟩; exact ⟨s, rfl⟩
        have hq_eq2 : D.γ i₂ s₀ = q := by rw [← hq_s₀, dif_pos hq_r2]; exact hq_r2.choose_spec
        obtain ⟨s', ⟨_, hs'1⟩, hs'_eq⟩ := hq_S.1
        have hs₀_le : s₀ ≤ tM i₂ := by
          have : s₀ = s' := D.hinj i₂ hi₂ (hq_eq2.trans hs'_eq.symm); exact this ▸ hs'1
        obtain ⟨u₀, ⟨hu₀_ge, _⟩, hu₀_eq⟩ := hq_S.2
        have hmatch : D.γ i₂ s₀ = D.γ i₁ u₀ := hq_eq2.trans hu₀_eq.symm
        have hq_nA : q ∉ (A : Set _) := (hSself_sub hq_S).2
        have hs₀_pos : 0 < s₀ := lt_of_le_of_ne s₀.2.1 (fun h => hq_nA (hq_eq2 ▸ h ▸ D.h0 i₂ hi₂))
        have hu₀_lt1 : u₀ < 1 := lt_of_le_of_ne u₀.2.2 (fun h => hq_nA (hu₀_eq ▸ h ▸ D.h1 i₁ hi₁))
        have hs₀_lt : s₀ < tM i₂ := lt_of_le_of_ne hs₀_le (fun h => by
          have ha2_eq : aPt i₂ = D.γ i₁ u₀ := by dsimp only [aPt]; rw [← h]; exact hmatch
          have hp' := hB_no_other i₂ hi₂ i₁ hi₁ h12.symm (aPt i₂) ⟨tM i₂, rfl⟩ ⟨u₀, ha2_eq.symm⟩ hsp2.2.2.2.1.le
          have hdist : dist (aPt i₂) p = ε := hsp2.2.2.2.1
          rw [hp', _root_.dist_self] at hdist; linarith)
        have hu₀_gt : tP i₁ < u₀ := lt_of_le_of_ne hu₀_ge (fun h => by
          have hb1_eq : bPt i₁ = D.γ i₂ s₀ := by dsimp only [bPt]; rw [h]; exact hmatch.symm
          have hp' := hB_no_other i₁ hi₁ i₂ hi₂ h12 (bPt i₁) ⟨tP i₁, rfl⟩ ⟨s₀, hb1_eq.symm⟩ hsp1.2.2.2.2.1.le
          have hdist : dist (bPt i₁) p = ε := hsp1.2.2.2.2.1
          rw [hp', _root_.dist_self] at hdist; linarith)
        have hdisj_su : ∀ s : unitInterval, s < s₀ → ∀ u : unitInterval, u₀ ≤ u → D.γ i₂ s ≠ D.γ i₁ u := by
          intro s hs u hu heq
          have hmemS : D.γ i₂ s ∈ Sself := ⟨⟨s, ⟨s.2.1, hs.le.trans hs₀_le⟩, rfl⟩, ⟨u, ⟨hu₀_ge.trans hu, u.2.2⟩, heq.symm⟩⟩
          have hs_in : s ∈ Ts := by
            refine Finset.mem_image.mpr ⟨D.γ i₂ s, hSself_fin.mem_toFinset.mpr hmemS, ?_⟩
            have hr : D.γ i₂ s ∈ Set.range (D.γ i₂) := ⟨s, rfl⟩
            rw [dif_pos hr]; exact D.hinj i₂ hi₂ hr.choose_spec
          exact not_lt.mpr (hs₀_min s hs_in) hs
        let γ₁' := curveConcatAt (D.γ i₂) (D.γ i₁) s₀ u₀ hmatch
        have hinj₁' := curveConcatAt_inj hmatch hs₀_pos hu₀_lt1 (D.hinj i₂ hi₂) (D.hinj i₁ hi₁) hdisj_su
        have hrange₁' := curveConcatAt_range (D.γ i₂) (D.γ i₁) s₀ u₀ hmatch hs₀_pos hu₀_lt1
        refine ⟨γ₁', hinj₁', (curveConcatAt_zero _ _ _ _ _).trans h0eq.symm, curveConcatAt_one _ _ _ _ _, ?_, ?_, ?_⟩
        · intro t h0 h1 hA
          have hmem : γ₁' t ∈ Set.range γ₁' := ⟨t, rfl⟩
          rw [hrange₁'] at hmem
          rcases hmem with ⟨s, ⟨_, hs1⟩, heq⟩ | ⟨u, ⟨hu0, _⟩, heq⟩
          · have hs0' : s = 0 := by
              by_contra hne
              exact D.hint i₂ hi₂ s (lt_of_le_of_ne s.2.1 (Ne.symm hne))
                (lt_of_le_of_lt (hs1.trans hs₀_le) (hsp2.2.1.trans hsp2.2.2.1)) (heq ▸ hA)
            subst hs0'
            exact h0.ne' (hinj₁' (heq.symm.trans (curveConcatAt_zero _ _ _ _ _).symm))
          · have hu1' : u = 1 := by
              by_contra hne
              exact D.hint i₁ hi₁ u (lt_of_lt_of_le (hsp1.1.trans hsp1.2.1) (hu₀_ge.trans hu0))
                (lt_of_le_of_ne u.2.2 hne) (heq ▸ hA)
            subst hu1'
            exact h1.ne (hinj₁' (heq.symm.trans (curveConcatAt_one _ _ _ _ _).symm))
        · rintro x ⟨hx, _⟩
          rw [hrange₁'] at hx
          rcases hx with ⟨s, ⟨hs0, hs1⟩, rfl⟩ | ⟨u, ⟨hu0, hu1⟩, rfl⟩
          · exact Or.inl ⟨s, ⟨hs0, hs1.trans hs₀_le⟩, rfl⟩
          · exact Or.inr ⟨u, ⟨hu₀_ge.trans hu0, hu1⟩, rfl⟩
        · rintro x ⟨hx, hxB⟩
          exfalso; rw [hrange₁'] at hx
          rcases hx with ⟨s, ⟨_, hs1⟩, rfl⟩ | ⟨u, ⟨hu0, _⟩, rfl⟩
          · exact not_lt.mpr hxB (hsp2_lt s (lt_of_le_of_lt hs1 hs₀_lt))
          · exact not_lt.mpr hxB (hsp1_gt u (lt_of_lt_of_le hu₀_gt hu0))
      · -- No self-intersection: splice chord [a₂, b₁]!
        rw [Set.not_nonempty_iff_eq_empty] at hself
        let γ₁' := curveSpliceChord (D.γ i₂) (D.γ i₁) (tM i₂) (tP i₁)
        have hch21_B : seg2 (aPt i₂) (bPt i₁) ⊆ B :=
          fun _ hx => dist_seg2_le hsp2.2.2.2.1.le hsp1.2.2.2.2.1.le hx
        have hrange₁' := curveSpliceChord_range (D.γ i₂) (D.γ i₁) (tM i₂) (tP i₁) hsp2.1 hsp1.2.2.1
        have hinj₁' : Function.Injective γ₁' := by
          apply curveSpliceChord_inj hsp2.1 hsp1.2.2.1 (D.hinj i₂ hi₂) (D.hinj i₁ hi₁) hba21.symm
          · intro s hs hmem
            exact not_lt.mpr (hch21_B hmem) (hsp2_lt s hs)
          · intro s hs hmem
            exact not_lt.mpr (hch21_B hmem) (hsp1_gt s hs)
          · intro s₁ hs₁ s₂ hs₂ heq
            have hmem : D.γ i₂ s₁ ∈ Sself := ⟨⟨s₁, ⟨s₁.2.1, hs₁⟩, rfl⟩, ⟨s₂, ⟨hs₂, s₂.2.2⟩, heq.symm⟩⟩
            rw [hself] at hmem; exact hmem
        refine ⟨γ₁', hinj₁', (curveSpliceChord_zero _ _ _ _).trans h0eq.symm, curveSpliceChord_one _ _ _ _, ?_, ?_, ?_⟩
        · intro t h0 h1 hA
          have hmem : γ₁' t ∈ Set.range γ₁' := ⟨t, rfl⟩
          rw [hrange₁'] at hmem
          rcases hmem with (⟨s, ⟨_, hs1⟩, heq⟩ | hseg) | ⟨s, ⟨hs0, _⟩, heq⟩
          · have hs0' : s = 0 := by
              by_contra hne
              exact D.hint i₂ hi₂ s (lt_of_le_of_ne s.2.1 (Ne.symm hne)) (lt_of_le_of_lt hs1 (hsp2.2.1.trans hsp2.2.2.1)) (heq ▸ hA)
            subst hs0'
            exact h0.ne' (hinj₁' (heq.symm.trans (curveSpliceChord_zero _ _ _ _).symm))
          · exact hB_disj_A _ hA (hch21_B hseg)
          · have hs1' : s = 1 := by
              by_contra hne
              exact D.hint i₁ hi₁ s (lt_of_lt_of_le (hsp1.1.trans hsp1.2.1) hs0) (lt_of_le_of_ne s.2.2 hne) (heq ▸ hA)
            subst hs1'
            exact h1.ne (hinj₁' (heq.symm.trans (curveSpliceChord_one _ _ _ _).symm))
        · rintro x ⟨hx, hxnB⟩
          rw [hrange₁'] at hx
          rcases hx with (h1 | hseg) | h2
          · exact Or.inl h1
          · exact (hxnB (hch21_B hseg)).elim
          · exact Or.inr h2
        · rintro x ⟨hx, hxB⟩
          rw [hrange₁'] at hx
          rcases hx with (⟨s, ⟨_, hs1⟩, rfl⟩ | hseg) | ⟨s, ⟨hs0, _⟩, rfl⟩
          · have hs_eq : s = tM i₂ := le_antisymm hs1 (by
              by_contra hlt; push Not at hlt; exact not_lt.mpr hxB (hsp2_lt s hlt))
            subst hs_eq; exact ⟨0, le_refl _, zero_le_one, by simp [aPt]⟩
          · exact hseg
          · have hs_eq : s = tP i₁ := le_antisymm (by
              by_contra hlt; push Not at hlt; exact not_lt.mpr hxB (hsp1_gt s hlt)) hs0
            subst hs_eq; exact ⟨1, zero_le_one, le_refl _, by simp [bPt]⟩
    obtain ⟨γ₁', hγ₁'_inj, hγ₁'_0, hγ₁'_1, hγ₁'_int, hγ₁'_out, hγ₁'_in⟩ := hγ₁'_ex
    have hγ₂'_out : Set.range γ₂' \ B ⊆ (D.γ i₁ '' Set.Icc 0 (tM i₁)) ∪ (D.γ i₂ '' Set.Icc (tP i₂) 1) := by
      rintro x ⟨hx, hxnB⟩; rw [hγ₂'_range] at hx
      rcases hx with (h1 | hseg) | h2
      · exact Or.inl h1
      · exact (hxnB (hch12_B hseg)).elim
      · exact Or.inr h2
    -- Build new curve family γ' for Option B!
    let γ' (k : ℕ) : C(unitInterval, EuclideanSpace ℝ (Fin 2)) :=
      if k = i₁ then γ₁'
      else if k = i₂ then γ₂'
      else if k ∈ H then curveSpliceChord (D.γ k) (D.γ k) (tM k) (tP k)
      else D.γ k
    have hγ'_i1 : γ' i₁ = γ₁' := if_pos rfl
    have hγ'_i2 : γ' i₂ = γ₂' := by dsimp only [γ']; rw [if_neg h12.symm, if_pos rfl]
    have hγ'_other : ∀ k, k ≠ i₁ → k ≠ i₂ →
        γ' k = if k ∈ H then curveSpliceChord (D.γ k) (D.γ k) (tM k) (tP k) else D.γ k := by
      intro k h1 h2; dsimp only [γ']; rw [if_neg h1, if_neg h2]
    have hγ'_ends : ∀ k ∈ E, γ' k 0 = D.γ k 0 ∧ γ' k 1 = D.γ k 1 := by
      intro k hk; dsimp only [γ']
      split_ifs with h1 h2 hkH
      · rw [h1]; exact ⟨hγ₁'_0, hγ₁'_1⟩
      · rw [h2]; exact ⟨hγ₂'_0, hγ₂'_1⟩
      · exact ⟨(hshort_ok k hkH).2.1, (hshort_ok k hkH).2.2.1⟩
      · exact ⟨rfl, rfl⟩
    have hγ'_other_out : ∀ k ∈ E, k ≠ i₁ → k ≠ i₂ → Set.range (γ' k) \ B ⊆ Set.range (D.γ k) \ B := by
      intro k hk h1 h2; rw [hγ'_other k h1 h2]; split_ifs with hkH
      · exact (hshort_ok k hkH).2.2.2.2.1
      · exact Set.Subset.rfl
    have hγ'_other_in : ∀ k ∈ E, k ≠ i₁ → k ≠ i₂ →
        Set.range (γ' k) ∩ B = if k ∈ H then seg2 (aPt k) (bPt k) else ∅ := by
      intro k hk h1 h2; rw [hγ'_other k h1 h2]; split_ifs with hkH
      · exact (hshort_ok k hkH).2.2.2.2.2
      · ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hx, hxB⟩; exact hB_disj_nonH k hk hkH x hx hxB
    -- Outside B: range γ₁' ∩ range γ₂' ⊆ range γ₁ ∩ range γ₂!
    have h12_out_sub : (Set.range γ₁' ∩ Set.range γ₂') \ B ⊆ (Set.range (D.γ i₁) ∩ Set.range (D.γ i₂)) \ B := by
      rintro x ⟨⟨hx1, hx2⟩, hxnB⟩
      have h1 := hγ₁'_out ⟨hx1, hxnB⟩
      have h2 := hγ₂'_out ⟨hx2, hxnB⟩
      refine ⟨⟨?_, ?_⟩, hxnB⟩
      · rcases h1 with ⟨s2, ⟨_, hs2⟩, rfl⟩ | ⟨u1, ⟨hu1, _⟩, rfl⟩
        · rcases h2 with ⟨s1, _, heq⟩ | ⟨u2, ⟨hu2, _⟩, heq⟩
          · exact ⟨s1, heq⟩
          · exfalso
            have := D.hinj i₂ hi₂ heq
            exact hsp2.2.1.not_ge (hs2.trans' (this ▸ hu2))
        · exact ⟨u1, rfl⟩
      · rcases h1 with ⟨s2, _, rfl⟩ | ⟨u1, ⟨hu1, _⟩, rfl⟩
        · exact ⟨s2, rfl⟩
        · rcases h2 with ⟨s1, ⟨_, hs1⟩, heq⟩ | ⟨u2, _, heq⟩
          · exfalso
            have := D.hinj i₁ hi₁ heq
            exact hsp1.2.1.not_ge (hs1.trans' (this ▸ hu1))
          · exact ⟨u2, heq⟩
    have h12_in_empty : (Set.range γ₁' ∩ Set.range γ₂') ∩ B = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨hx1, hx2⟩, hxB⟩
      have h1 : x ∈ seg2 (aPt i₂) (bPt i₁) := hγ₁'_in ⟨hx1, hxB⟩
      have h2 : x ∈ seg2 (aPt i₁) (bPt i₂) := by rw [← hγ₂'_inB]; exact ⟨hx2, hxB⟩
      exact (hSwap ▸ ⟨h2, h1⟩ : x ∈ (∅ : Set _))
    -- Inside B, every pair (k, m) with k ≠ m meets in a subsingleton (finite, ncard ≤ 1)!
    have hin_subsing : ∀ k ∈ E, ∀ m ∈ E, k ≠ m →
        ((Set.range (γ' k) ∩ Set.range (γ' m)) ∩ B).Subsingleton := by
      intro k hk m hm hne
      have hchord : ∀ u ∈ E, ∃ (S : Set (EuclideanSpace ℝ (Fin 2))),
          Set.range (γ' u) ∩ B ⊆ S ∧
          (S = ∅ ∨
           (u = i₁ ∧ S = seg2 (aPt i₂) (bPt i₁)) ∨
           (u = i₂ ∧ S = seg2 (aPt i₁) (bPt i₂)) ∨
           (u ≠ i₁ ∧ u ≠ i₂ ∧ u ∈ H ∧ S = seg2 (aPt u) (bPt u))) := by
        intro u hu
        by_cases hu1 : u = i₁
        · exact ⟨seg2 (aPt i₂) (bPt i₁), by rw [hu1, hγ'_i1]; exact hγ₁'_in, Or.inr (Or.inl ⟨hu1, rfl⟩)⟩
        · by_cases hu2 : u = i₂
          · exact ⟨seg2 (aPt i₁) (bPt i₂), by rw [hu2, hγ'_i2, hγ₂'_inB], Or.inr (Or.inr (Or.inl ⟨hu2, rfl⟩))⟩
          · by_cases huH : u ∈ H
            · exact ⟨seg2 (aPt u) (bPt u), by rw [hγ'_other_in u hu hu1 hu2, if_pos huH], Or.inr (Or.inr (Or.inr ⟨hu1, hu2, huH, rfl⟩))⟩
            · exact ⟨∅, by rw [hγ'_other_in u hu hu1 hu2, if_neg huH], Or.inl rfl⟩
      obtain ⟨Sk, hSk_sub, hSk_case⟩ := hchord k hk
      obtain ⟨Sm, hSm_sub, hSm_case⟩ := hchord m hm
      have hboth : (Set.range (γ' k) ∩ Set.range (γ' m)) ∩ B ⊆ Sk ∩ Sm := by
        rintro x ⟨⟨hxk, hxm⟩, hxB⟩; exact ⟨hSk_sub ⟨hxk, hxB⟩, hSm_sub ⟨hxm, hxB⟩⟩
      refine Set.Subsingleton.anti ?_ hboth
      rcases hSk_case with rfl | ⟨hk_eq, rfl⟩ | ⟨hk_eq, rfl⟩ | ⟨hk1, hk2, hkH, rfl⟩
      · simp
      · rcases hSm_case with rfl | ⟨hm_eq, rfl⟩ | ⟨hm_eq, rfl⟩ | ⟨hm1, hm2, hmH, rfl⟩
        · simp
        · exact (hne (hk_eq.trans hm_eq.symm)).elim
        · rw [Set.inter_comm, hSwap]; exact Set.subsingleton_empty
        · obtain ⟨d1, d2, d3, d4⟩ := hpts_disj i₂ hi₂H m hmH hm2.symm
          obtain ⟨e1, e2, e3, e4⟩ := hpts_disj i₁ hi₁H m hmH hm1.symm
          exact two_circle_chords_inter_subsingleton hsp2.2.2.2.1 hsp1.2.2.2.2.1
            (hpm_spec m hmH).2.2.2.1 (hpm_spec m hmH).2.2.2.2.1
            hba21.symm d1 d2 e3 e4 (hab_ne m hmH)
      · rcases hSm_case with rfl | ⟨hm_eq, rfl⟩ | ⟨hm_eq, rfl⟩ | ⟨hm1, hm2, hmH, rfl⟩
        · simp
        · rw [hSwap]; exact Set.subsingleton_empty
        · exact (hne (hk_eq.trans hm_eq.symm)).elim
        · obtain ⟨d1, d2, d3, d4⟩ := hpts_disj i₁ hi₁H m hmH hm1.symm
          obtain ⟨e1, e2, e3, e4⟩ := hpts_disj i₂ hi₂H m hmH hm2.symm
          exact two_circle_chords_inter_subsingleton hsp1.2.2.2.1 hsp2.2.2.2.2.1
            (hpm_spec m hmH).2.2.2.1 (hpm_spec m hmH).2.2.2.2.1
            hab12 d1 d2 e3 e4 (hab_ne m hmH)
      · rcases hSm_case with rfl | ⟨hm_eq, rfl⟩ | ⟨hm_eq, rfl⟩ | ⟨hm1, hm2, hmH, rfl⟩
        · simp
        · obtain ⟨d1, d2, d3, d4⟩ := hpts_disj k hkH i₂ hi₂H hk2
          obtain ⟨e1, e2, e3, e4⟩ := hpts_disj k hkH i₁ hi₁H hk1
          exact two_circle_chords_inter_subsingleton (hpm_spec k hkH).2.2.2.1 (hpm_spec k hkH).2.2.2.2.1
            hsp2.2.2.2.1 hsp1.2.2.2.2.1
            (hab_ne k hkH) d1 e2 d3 e4 hba21.symm
        · obtain ⟨d1, d2, d3, d4⟩ := hpts_disj k hkH i₁ hi₁H hk1
          obtain ⟨e1, e2, e3, e4⟩ := hpts_disj k hkH i₂ hi₂H hk2
          exact two_circle_chords_inter_subsingleton (hpm_spec k hkH).2.2.2.1 (hpm_spec k hkH).2.2.2.2.1
            hsp1.2.2.2.1 hsp2.2.2.2.2.1
            (hab_ne k hkH) d1 e2 d3 e4 hab12
        · obtain ⟨d1, d2, d3, d4⟩ := hpts_disj k hkH m hmH hne
          exact two_circle_chords_inter_subsingleton (hpm_spec k hkH).2.2.2.1 (hpm_spec k hkH).2.2.2.2.1
            (hpm_spec m hmH).2.2.2.1 (hpm_spec m hmH).2.2.2.2.1
            (hab_ne k hkH) d1 d2 d3 d4 (hab_ne m hmH)
    have hpair_fin : ∀ k ∈ E, ∀ m ∈ E, k ≠ m →
        ((Set.range (γ' k) ∩ Set.range (γ' m)) \ (A : Set _)).Finite := by
      intro k hk m hm hne
      have hsub_tot : (Set.range (γ' k) ∩ Set.range (γ' m)) \ (A : Set _) ⊆
          (((Set.range (γ' k) ∩ Set.range (γ' m)) \ (A : Set _)) \ B) ∪
          ((Set.range (γ' k) ∩ Set.range (γ' m)) ∩ B) := by
        intro x hx; by_cases hxB : x ∈ B
        · exact Or.inr ⟨hx.1, hxB⟩
        · exact Or.inl ⟨hx, hxB⟩
      have hout_fin : (((Set.range (γ' k) ∩ Set.range (γ' m)) \ (A : Set _)) \ B).Finite := by
        have hout_sub : ∀ u ∈ E, Set.range (γ' u) \ B ⊆
            if u = i₁ ∨ u = i₂ then (Set.range (D.γ i₁) ∪ Set.range (D.γ i₂)) \ B else Set.range (D.γ u) \ B := by
          intro u hu
          split_ifs with hu12
          · rcases hu12 with hu1 | hu2
            · rw [hu1, hγ'_i1]; rintro x hx; refine ⟨?_, hx.2⟩
              rcases hγ₁'_out hx with ⟨s, _, rfl⟩ | ⟨s, _, rfl⟩
              · exact Or.inr ⟨s, rfl⟩
              · exact Or.inl ⟨s, rfl⟩
            · rw [hu2, hγ'_i2]; rintro x hx; refine ⟨?_, hx.2⟩
              rcases hγ₂'_out hx with ⟨s, _, rfl⟩ | ⟨s, _, rfl⟩
              · exact Or.inl ⟨s, rfl⟩
              · exact Or.inr ⟨s, rfl⟩
          · push Not at hu12; exact hγ'_other_out u hu hu12.1 hu12.2
        by_cases hk12 : k = i₁ ∨ k = i₂
        · by_cases hm12 : m = i₁ ∨ m = i₂
          · have hsub : ((Set.range (γ' k) ∩ Set.range (γ' m)) \ (A : Set _)) \ B ⊆
                (Set.range (D.γ i₁) ∩ Set.range (D.γ i₂)) \ (A : Set _) := by
              rintro x ⟨⟨⟨hxk, hxm⟩, hxnA⟩, hxnB⟩
              rcases hk12 with hk1 | hk2 <;> rcases hm12 with hm1 | hm2
              · exact (hne (hk1.trans hm1.symm)).elim
              · rw [hk1, hγ'_i1] at hxk; rw [hm2, hγ'_i2] at hxm
                exact ⟨(h12_out_sub ⟨⟨hxk, hxm⟩, hxnB⟩).1, hxnA⟩
              · rw [hk2, hγ'_i2] at hxk; rw [hm1, hγ'_i1] at hxm
                exact ⟨(h12_out_sub ⟨⟨hxm, hxk⟩, hxnB⟩).1, hxnA⟩
              · exact (hne (hk2.trans hm2.symm)).elim
            exact (D.hfin i₁ hi₁ i₂ hi₂ h12).subset hsub
          · push Not at hm12
            have hsub : ((Set.range (γ' k) ∩ Set.range (γ' m)) \ (A : Set _)) \ B ⊆
                ((Set.range (D.γ i₁) ∩ Set.range (D.γ m)) \ (A : Set _)) ∪
                ((Set.range (D.γ i₂) ∩ Set.range (D.γ m)) \ (A : Set _)) := by
              rintro x ⟨⟨⟨hxk, hxm⟩, hxnA⟩, hxnB⟩
              have h1 := hout_sub k hk ⟨hxk, hxnB⟩; rw [if_pos hk12] at h1
              have h2 := hγ'_other_out m hm hm12.1 hm12.2 ⟨hxm, hxnB⟩
              rcases h1.1 with hx1 | hx2
              · exact Or.inl ⟨⟨hx1, h2.1⟩, hxnA⟩
              · exact Or.inr ⟨⟨hx2, h2.1⟩, hxnA⟩
            exact ((D.hfin i₁ hi₁ m hm hm12.1.symm).union (D.hfin i₂ hi₂ m hm hm12.2.symm)).subset hsub
        · push Not at hk12
          by_cases hm12 : m = i₁ ∨ m = i₂
          · have hsub : ((Set.range (γ' k) ∩ Set.range (γ' m)) \ (A : Set _)) \ B ⊆
                ((Set.range (D.γ k) ∩ Set.range (D.γ i₁)) \ (A : Set _)) ∪
                ((Set.range (D.γ k) ∩ Set.range (D.γ i₂)) \ (A : Set _)) := by
              rintro x ⟨⟨⟨hxk, hxm⟩, hxnA⟩, hxnB⟩
              have h1 := hγ'_other_out k hk hk12.1 hk12.2 ⟨hxk, hxnB⟩
              have h2 := hout_sub m hm ⟨hxm, hxnB⟩; rw [if_pos hm12] at h2
              rcases h2.1 with hx1 | hx2
              · exact Or.inl ⟨⟨h1.1, hx1⟩, hxnA⟩
              · exact Or.inr ⟨⟨h1.1, hx2⟩, hxnA⟩
            exact ((D.hfin k hk i₁ hi₁ hk12.1).union (D.hfin k hk i₂ hi₂ hk12.2)).subset hsub
          · push Not at hm12
            have hsub : ((Set.range (γ' k) ∩ Set.range (γ' m)) \ (A : Set _)) \ B ⊆
                (Set.range (D.γ k) ∩ Set.range (D.γ m)) \ (A : Set _) := by
              rintro x ⟨⟨⟨hxk, hxm⟩, hxnA⟩, hxnB⟩
              exact ⟨⟨(hγ'_other_out k hk hk12.1 hk12.2 ⟨hxk, hxnB⟩).1,
                (hγ'_other_out m hm hm12.1 hm12.2 ⟨hxm, hxnB⟩).1⟩, hxnA⟩
            exact (D.hfin k hk m hm hne).subset hsub
      exact (hout_fin.union (hin_subsing k hk m hm hne).finite).subset hsub_tot
    let D' : CurveDrawing A E :=
      { γ := γ'
        hinj := fun k hk => by
          dsimp only [γ']; split_ifs with h1 h2 hkH
          · exact hγ₁'_inj
          · exact hγ₂'_inj
          · exact (hshort_ok k hkH).1
          · exact D.hinj k hk
        h0 := fun k hk => (hγ'_ends k hk).1.symm ▸ D.h0 k hk
        h1 := fun k hk => (hγ'_ends k hk).2.symm ▸ D.h1 k hk
        hint := fun k hk t h0 h1 => by
          dsimp only [γ']; split_ifs with h1' h2' hkH
          · exact hγ₁'_int t h0 h1
          · exact hγ₂'_int t h0 h1
          · exact (hshort_ok k hkH).2.2.2.1 t h0 h1
          · exact D.hint k hk t h0 h1
        hsimple := fun a ha b hb heq => by
          apply D.hsimple ha hb
          dsimp only at heq ⊢
          rw [← (hγ'_ends a ha).1, ← (hγ'_ends a ha).2, ← (hγ'_ends b hb).1, ← (hγ'_ends b hb).2]
          exact heq
        hfin := hpair_fin }
    -- Now compare totalCrossings D' vs totalCrossings D!
    let c (k m : ℕ) := ((Set.range (D.γ k) ∩ Set.range (D.γ m)) \ (A : Set _)).ncard
    let c' (k m : ℕ) := ((Set.range (γ' k) ∩ Set.range (γ' m)) \ (A : Set _)).ncard
    have hc_symm : ∀ k m, c k m = c m k := fun k m => by dsimp only [c]; rw [Set.inter_comm]
    have hc'_symm : ∀ k m, c' k m = c' m k := fun k m => by dsimp only [c']; rw [Set.inter_comm]
    -- (1) For k, m ∉ {i₁, i₂}, c' k m ≤ c k m
    have hother_le : ∀ k ∈ E, k ≠ i₁ → k ≠ i₂ → ∀ m ∈ E, m ≠ i₁ → m ≠ i₂ → k ≠ m →
        c' k m ≤ c k m := by
      intro k hk hk1 hk2 m hm hm1 hm2 hne
      dsimp only [c', c]
      rw [ncard_split_ball (B := B) (hpair_fin k hk m hm hne),
          ncard_split_ball (B := B) (D.hfin k hk m hm hne)]
      have hout : (((Set.range (γ' k) ∩ Set.range (γ' m)) \ (A : Set _)) \ B).ncard ≤
          (((Set.range (D.γ k) ∩ Set.range (D.γ m)) \ (A : Set _)) \ B).ncard := by
        apply Set.ncard_le_ncard _ (D.hfin k hk m hm hne).sdiff
        rintro x ⟨⟨⟨hxk, hxm⟩, hxnA⟩, hxnB⟩
        exact ⟨⟨⟨(hγ'_other_out k hk hk1 hk2 ⟨hxk, hxnB⟩).1,
          (hγ'_other_out m hm hm1 hm2 ⟨hxm, hxnB⟩).1⟩, hxnA⟩, hxnB⟩
      have hin : (((Set.range (γ' k) ∩ Set.range (γ' m)) \ (A : Set _)) ∩ B).ncard ≤
          (((Set.range (D.γ k) ∩ Set.range (D.γ m)) \ (A : Set _)) ∩ B).ncard := by
        by_cases hkmH : k ∈ H ∧ m ∈ H
        · have hss : (((Set.range (γ' k) ∩ Set.range (γ' m)) \ (A : Set _)) ∩ B).Subsingleton :=
            (hin_subsing k hk m hm hne).anti (fun _ hx => ⟨hx.1.1, hx.2⟩)
          have hle1 : (((Set.range (γ' k) ∩ Set.range (γ' m)) \ (A : Set _)) ∩ B).ncard ≤ 1 :=
            ncard_le_one_of_subsingleton hss
          have hge1 : 1 ≤ (((Set.range (D.γ k) ∩ Set.range (D.γ m)) \ (A : Set _)) ∩ B).ncard := by
            have hp_in : p ∈ ((Set.range (D.γ k) ∩ Set.range (D.γ m)) \ (A : Set _)) ∩ B :=
              ⟨⟨⟨(Finset.mem_filter.mp hkmH.1).2, (Finset.mem_filter.mp hkmH.2).2⟩, hp_nA⟩,
                Metric.mem_closedBall_self hε_pos.le⟩
            exact (Set.ncard_pos ((D.hfin k hk m hm hne).inter_of_left B)).mpr ⟨p, hp_in⟩
          omega
        · have hemp : ((Set.range (γ' k) ∩ Set.range (γ' m)) \ (A : Set _)) ∩ B = ∅ := by
            ext x; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false]
            rintro ⟨⟨⟨hxk, hxm⟩, _⟩, hxB⟩
            by_cases hkH : k ∈ H
            · have hmH : m ∉ H := fun h => hkmH ⟨hkH, h⟩
              have h2 : x ∈ Set.range (γ' m) ∩ B := ⟨hxm, hxB⟩
              rw [hγ'_other_in m hm hm1 hm2, if_neg hmH] at h2; exact h2
            · have h1 : x ∈ Set.range (γ' k) ∩ B := ⟨hxk, hxB⟩
              rw [hγ'_other_in k hk hk1 hk2, if_neg hkH] at h1; exact h1
          rw [hemp, Set.ncard_empty]; exact Nat.zero_le _
      omega
    -- (2) For k ∉ {i₁, i₂}, c' k i₁ + c' k i₂ ≤ c k i₁ + c k i₂!
    have hcross_pair_le : ∀ k ∈ E, k ≠ i₁ → k ≠ i₂ →
        c' k i₁ + c' k i₂ ≤ c k i₁ + c k i₂ := by
      intro k hk hk1 hk2
      dsimp only [c', c]
      rw [ncard_split_ball (B := B) (hpair_fin k hk i₁ hi₁ hk1),
          ncard_split_ball (B := B) (hpair_fin k hk i₂ hi₂ hk2),
          ncard_split_ball (B := B) (D.hfin k hk i₁ hi₁ hk1),
          ncard_split_ball (B := B) (D.hfin k hk i₂ hi₂ hk2)]
      have hout : (((Set.range (γ' k) ∩ Set.range (γ' i₁)) \ (A : Set _)) \ B).ncard +
                  (((Set.range (γ' k) ∩ Set.range (γ' i₂)) \ (A : Set _)) \ B).ncard ≤
                  (((Set.range (D.γ k) ∩ Set.range (D.γ i₁)) \ (A : Set _)) \ B).ncard +
                  (((Set.range (D.γ k) ∩ Set.range (D.γ i₂)) \ (A : Set _)) \ B).ncard := by
        apply ncard_add_le_of_union_inter (D.hfin k hk i₁ hi₁ hk1).sdiff (D.hfin k hk i₂ hi₂ hk2).sdiff
        · rintro x (⟨⟨⟨hxk, hx1⟩, hxnA⟩, hxnB⟩ | ⟨⟨⟨hxk, hx2⟩, hxnA⟩, hxnB⟩)
          · have h1 := (hγ'_other_out k hk hk1 hk2 ⟨hxk, hxnB⟩).1
            rw [hγ'_i1] at hx1
            rcases hγ₁'_out ⟨hx1, hxnB⟩ with ⟨s, _, rfl⟩ | ⟨s, _, rfl⟩
            · exact Or.inr ⟨⟨⟨h1, ⟨s, rfl⟩⟩, hxnA⟩, hxnB⟩
            · exact Or.inl ⟨⟨⟨h1, ⟨s, rfl⟩⟩, hxnA⟩, hxnB⟩
          · have h1 := (hγ'_other_out k hk hk1 hk2 ⟨hxk, hxnB⟩).1
            rw [hγ'_i2] at hx2
            rcases hγ₂'_out ⟨hx2, hxnB⟩ with ⟨s, _, rfl⟩ | ⟨s, _, rfl⟩
            · exact Or.inl ⟨⟨⟨h1, ⟨s, rfl⟩⟩, hxnA⟩, hxnB⟩
            · exact Or.inr ⟨⟨⟨h1, ⟨s, rfl⟩⟩, hxnA⟩, hxnB⟩
        · rintro x ⟨⟨⟨⟨hxk, hx1⟩, hxnA⟩, hxnB⟩, ⟨⟨⟨_, hx2⟩, _⟩, _⟩⟩
          have hk' := (hγ'_other_out k hk hk1 hk2 ⟨hxk, hxnB⟩).1
          rw [hγ'_i1] at hx1; rw [hγ'_i2] at hx2
          have h12 := (h12_out_sub ⟨⟨hx1, hx2⟩, hxnB⟩).1
          exact ⟨⟨⟨⟨hk', h12.1⟩, hxnA⟩, hxnB⟩, ⟨⟨⟨hk', h12.2⟩, hxnA⟩, hxnB⟩⟩
      have hin : (((Set.range (γ' k) ∩ Set.range (γ' i₁)) \ (A : Set _)) ∩ B).ncard +
                 (((Set.range (γ' k) ∩ Set.range (γ' i₂)) \ (A : Set _)) ∩ B).ncard ≤
                 (((Set.range (D.γ k) ∩ Set.range (D.γ i₁)) \ (A : Set _)) ∩ B).ncard +
                 (((Set.range (D.γ k) ∩ Set.range (D.γ i₂)) \ (A : Set _)) ∩ B).ncard := by
        by_cases hkH : k ∈ H
        · have hss1 : (((Set.range (γ' k) ∩ Set.range (γ' i₁)) \ (A : Set _)) ∩ B).Subsingleton :=
            (hin_subsing k hk i₁ hi₁ hk1).anti (fun _ hx => ⟨hx.1.1, hx.2⟩)
          have hss2 : (((Set.range (γ' k) ∩ Set.range (γ' i₂)) \ (A : Set _)) ∩ B).Subsingleton :=
            (hin_subsing k hk i₂ hi₂ hk2).anti (fun _ hx => ⟨hx.1.1, hx.2⟩)
          have hle1 : (((Set.range (γ' k) ∩ Set.range (γ' i₁)) \ (A : Set _)) ∩ B).ncard ≤ 1 :=
            ncard_le_one_of_subsingleton hss1
          have hle2 : (((Set.range (γ' k) ∩ Set.range (γ' i₂)) \ (A : Set _)) ∩ B).ncard ≤ 1 :=
            ncard_le_one_of_subsingleton hss2
          have hge1 : 1 ≤ (((Set.range (D.γ k) ∩ Set.range (D.γ i₁)) \ (A : Set _)) ∩ B).ncard :=
            (Set.ncard_pos ((D.hfin k hk i₁ hi₁ hk1).inter_of_left B)).mpr
              ⟨p, ⟨⟨(Finset.mem_filter.mp hkH).2, hp_r1⟩, hp_nA⟩, Metric.mem_closedBall_self hε_pos.le⟩
          have hge2 : 1 ≤ (((Set.range (D.γ k) ∩ Set.range (D.γ i₂)) \ (A : Set _)) ∩ B).ncard :=
            (Set.ncard_pos ((D.hfin k hk i₂ hi₂ hk2).inter_of_left B)).mpr
              ⟨p, ⟨⟨(Finset.mem_filter.mp hkH).2, hp_r2⟩, hp_nA⟩, Metric.mem_closedBall_self hε_pos.le⟩
          omega
        · have he1 : ((Set.range (γ' k) ∩ Set.range (γ' i₁)) \ (A : Set _)) ∩ B = ∅ := by
            ext x; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false]
            rintro ⟨⟨⟨hxk, _⟩, _⟩, hxB⟩
            have h1 : x ∈ Set.range (γ' k) ∩ B := ⟨hxk, hxB⟩
            rw [hγ'_other_in k hk hk1 hk2, if_neg hkH] at h1; exact h1
          have he2 : ((Set.range (γ' k) ∩ Set.range (γ' i₂)) \ (A : Set _)) ∩ B = ∅ := by
            ext x; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false]
            rintro ⟨⟨⟨hxk, _⟩, _⟩, hxB⟩
            have h1 : x ∈ Set.range (γ' k) ∩ B := ⟨hxk, hxB⟩
            rw [hγ'_other_in k hk hk1 hk2, if_neg hkH] at h1; exact h1
          rw [he1, he2, Set.ncard_empty]; omega
      omega
    -- (3) For (i₁, i₂), c' i₁ i₂ + 1 ≤ c i₁ i₂!
    have h12_drop : c' i₁ i₂ + 1 ≤ c i₁ i₂ := by
      dsimp only [c', c]
      rw [ncard_split_ball (B := B) (hpair_fin i₁ hi₁ i₂ hi₂ h12),
          ncard_split_ball (B := B) (D.hfin i₁ hi₁ i₂ hi₂ h12)]
      have hout : (((Set.range (γ' i₁) ∩ Set.range (γ' i₂)) \ (A : Set _)) \ B).ncard ≤
          (((Set.range (D.γ i₁) ∩ Set.range (D.γ i₂)) \ (A : Set _)) \ B).ncard := by
        apply Set.ncard_le_ncard _ (D.hfin i₁ hi₁ i₂ hi₂ h12).sdiff
        rintro x ⟨⟨⟨hx1, hx2⟩, hxnA⟩, hxnB⟩
        rw [hγ'_i1] at hx1; rw [hγ'_i2] at hx2
        exact ⟨⟨(h12_out_sub ⟨⟨hx1, hx2⟩, hxnB⟩).1, hxnA⟩, hxnB⟩
      have hin0 : ((Set.range (γ' i₁) ∩ Set.range (γ' i₂)) \ (A : Set _)) ∩ B = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨⟨hx1, hx2⟩, _⟩, hxB⟩
        rw [hγ'_i1] at hx1; rw [hγ'_i2] at hx2
        exact (h12_in_empty ▸ ⟨⟨hx1, hx2⟩, hxB⟩ : x ∈ (∅ : Set _))
      have hge1 : 1 ≤ (((Set.range (D.γ i₁) ∩ Set.range (D.γ i₂)) \ (A : Set _)) ∩ B).ncard :=
        (Set.ncard_pos ((D.hfin i₁ hi₁ i₂ hi₂ h12).inter_of_left B)).mpr
          ⟨p, ⟨⟨hp_r1, hp_r2⟩, hp_nA⟩, Metric.mem_closedBall_self hε_pos.le⟩
      rw [hin0, Set.ncard_empty]; omega
    -- Assemble totalCrossings D' + 2 ≤ totalCrossings D by splitting E = {i₁, i₂} ∪ Erest!
    refine ⟨D', ?_⟩
    let Erest := (E.erase i₁).erase i₂
    have hsplit_sum : ∀ (f : ℕ → ℕ → ℕ), (∀ a b, f a b = f b a) →
        (∑ k ∈ E, ∑ m ∈ E.erase k, f k m) =
        2 * f i₁ i₂ + 2 * (∑ k ∈ Erest, (f k i₁ + f k i₂)) +
        ∑ k ∈ Erest, ∑ m ∈ Erest.erase k, f k m := by
      intro f hfsymm
      have hi2_in : i₂ ∈ E.erase i₁ := Finset.mem_erase.mpr ⟨h12.symm, hi₂⟩
      rw [← Finset.add_sum_erase E (fun k => ∑ m ∈ E.erase k, f k m) hi₁,
          ← Finset.add_sum_erase (E.erase i₁) (fun k => ∑ m ∈ E.erase k, f k m) hi2_in]
      have hrow1 : ∑ m ∈ E.erase i₁, f i₁ m = f i₁ i₂ + ∑ k ∈ Erest, f k i₁ := by
        rw [← Finset.add_sum_erase (E.erase i₁) _ hi2_in]
        congr 1; exact Finset.sum_congr rfl fun k _ => hfsymm i₁ k
      have hrow2 : ∑ m ∈ E.erase i₂, f i₂ m = f i₁ i₂ + ∑ k ∈ Erest, f k i₂ := by
        have hi1_in : i₁ ∈ E.erase i₂ := Finset.mem_erase.mpr ⟨h12, hi₁⟩
        rw [← Finset.add_sum_erase (E.erase i₂) _ hi1_in, hfsymm i₂ i₁]
        congr 1
        have heq_er : (E.erase i₂).erase i₁ = Erest := by
          ext x; simp only [Erest, Finset.mem_erase]; tauto
        rw [heq_er]; exact Finset.sum_congr rfl fun k _ => hfsymm i₂ k
      have hrest : ∑ k ∈ Erest, ∑ m ∈ E.erase k, f k m =
          (∑ k ∈ Erest, (f k i₁ + f k i₂)) + ∑ k ∈ Erest, ∑ m ∈ Erest.erase k, f k m := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro k hk
        have hk2 : k ≠ i₂ := (Finset.mem_erase.mp hk).1
        have hk1 : k ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have hi1_ek : i₁ ∈ E.erase k := Finset.mem_erase.mpr ⟨hk1.symm, hi₁⟩
        have hi2_ek : i₂ ∈ (E.erase k).erase i₁ := Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_erase.mpr ⟨hk2.symm, hi₂⟩⟩
        rw [← Finset.add_sum_erase (E.erase k) _ hi1_ek,
            ← Finset.add_sum_erase ((E.erase k).erase i₁) _ hi2_ek]
        have heq_set : ((E.erase k).erase i₁).erase i₂ = Erest.erase k := by
          ext x; simp only [Erest, Finset.mem_erase]; tauto
        rw [heq_set]; omega
      rw [hrow1, hrow2, hrest, Finset.sum_add_distrib]
      omega
    have hX' := hsplit_sum c' hc'_symm
    have hX := hsplit_sum c hc_symm
    have hsum_cross : ∑ k ∈ Erest, (c' k i₁ + c' k i₂) ≤ ∑ k ∈ Erest, (c k i₁ + c k i₂) := by
      apply Finset.sum_le_sum; intro k hk
      have hk2 := (Finset.mem_erase.mp hk).1
      have hk1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hkE := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2
      exact hcross_pair_le k hkE hk1 hk2
    have hsum_other : ∑ k ∈ Erest, ∑ m ∈ Erest.erase k, c' k m ≤
        ∑ k ∈ Erest, ∑ m ∈ Erest.erase k, c k m := by
      apply Finset.sum_le_sum; intro k hk
      apply Finset.sum_le_sum; intro m hm
      have hk2 := (Finset.mem_erase.mp hk).1
      have hk1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hkE := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2
      have hkm := (Finset.mem_erase.mp hm).1
      have hm_r := (Finset.mem_erase.mp hm).2
      have hm2 := (Finset.mem_erase.mp hm_r).1
      have hm1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hm_r).2).1
      have hmE := (Finset.mem_erase.mp (Finset.mem_erase.mp hm_r).2).2
      exact hother_le k hkE hk1 hk2 m hmE hm1 hm2 hkm.symm
    change (∑ k ∈ E, ∑ m ∈ E.erase k, c' k m) + 2 ≤ ∑ k ∈ E, ∑ m ∈ E.erase k, c k m
    rw [hX', hX]
    omega

/-- Eliminating all adjacent-edge crossings without increasing `totalCrossings`, by strong
induction on `totalCrossings`. -/
private lemma exists_no_adj_crossing
    (A : Finset (EuclideanSpace ℝ (Fin 2))) (E : Finset ℕ) (D : CurveDrawing A E) :
    ∃ D' : CurveDrawing A E,
      totalCrossings D' ≤ totalCrossings D ∧
      ∀ i ∈ E, ∀ j ∈ E, i ≠ j →
        (D'.γ i 0 = D'.γ j 0 ∨ D'.γ i 0 = D'.γ j 1 ∨ D'.γ i 1 = D'.γ j 0 ∨ D'.γ i 1 = D'.γ j 1) →
        (Set.range (D'.γ i) ∩ Set.range (D'.γ j)) \ (A : Set _) = ∅ := by
  suffices h : ∀ (N : ℕ) (D0 : CurveDrawing A E), totalCrossings D0 = N →
      ∃ D' : CurveDrawing A E,
        totalCrossings D' ≤ totalCrossings D0 ∧
        ∀ i ∈ E, ∀ j ∈ E, i ≠ j →
          (D'.γ i 0 = D'.γ j 0 ∨ D'.γ i 0 = D'.γ j 1 ∨ D'.γ i 1 = D'.γ j 0 ∨ D'.γ i 1 = D'.γ j 1) →
          (Set.range (D'.γ i) ∩ Set.range (D'.γ j)) \ (A : Set _) = ∅ from
    h (totalCrossings D) D rfl
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro D0 hN
    by_cases hbad : ∃ i ∈ E, ∃ j ∈ E, i ≠ j ∧
        (D0.γ i 0 = D0.γ j 0 ∨ D0.γ i 0 = D0.γ j 1 ∨ D0.γ i 1 = D0.γ j 0 ∨ D0.γ i 1 = D0.γ j 1) ∧
        ((Set.range (D0.γ i) ∩ Set.range (D0.γ j)) \ (A : Set _)).Nonempty
    · obtain ⟨i, hi, j, hj, hne, hadj, hcr⟩ := hbad
      obtain ⟨D1, hdrop⟩ := adjacent_crossing_step A E D0 hi hj hne hadj hcr
      obtain ⟨D', hle, hno⟩ := ih (totalCrossings D1) (by omega) D1 rfl
      exact ⟨D', hle.trans (by omega), hno⟩
    · refine ⟨D0, le_refl _, fun i hi j hj hne hadj => ?_⟩
      by_contra hne_emp
      exact hbad ⟨i, hi, j, hj, hne, hadj, Set.nonempty_iff_ne_empty.mpr hne_emp⟩


private lemma planar_curveDrawing_bound (Q : Finset ℝ²) (J : Finset ℕ) (D : CurveDrawing Q J)
    (zero : totalCrossings D = 0) : J.card ≤ 3 * Q.card := by
  classical
  let ends (i : ℕ) : Finset Q :=
    if hi : i ∈ J then {⟨D.γ i 0, D.h0 i hi⟩, ⟨D.γ i 1, D.h1 i hi⟩} else ∅
  let curve (i : ℕ) : Set ℝ² := Set.range (D.γ i)
  have end_mem {i : ℕ} (hi : i ∈ J) {v : Q} (hv : (v : ℝ²) ∈ curve i) : v ∈ ends i := by
    obtain ⟨t, ht⟩ := hv
    rw [show ends i = _ from dif_pos hi]
    by_cases h0 : t = 0
    · subst t
      exact Finset.mem_insert.mpr (Or.inl (Subtype.ext ht.symm))
    by_cases h1 : t = 1
    · subst t
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Subtype.ext ht.symm)))
    have bad := D.hint i hi t (lt_of_le_of_ne (unitInterval.nonneg t) (Ne.symm h0))
      (lt_of_le_of_ne (unitInterval.le_one t) h1)
    exact (bad (ht.symm ▸ v.property)).elim
  have drawn (i : ℕ) (hi : i ∈ J) :
      ∃ x y : Q, x ≠ y ∧ ends i = {x,y} ∧
      ∃ p : Path (x : ℝ²) (y : ℝ²), Function.Injective p ∧ curve i = Set.range p ∧
        ∀ v : Q, (v : ℝ²) ∈ curve i → v ∈ ends i := by
    refine ⟨⟨D.γ i 0, D.h0 i hi⟩, ⟨D.γ i 1, D.h1 i hi⟩,
      fun h => curveDrawing_ends_ne D hi (congrArg Subtype.val h), dif_pos hi,
      ⟨D.γ i, rfl, rfl⟩, D.hinj i hi, rfl, fun _ => end_mem hi⟩
  have simple : Set.InjOn ends (J : Set ℕ) := by
    intro i hi j hj eq
    apply D.hsimple hi hj
    simpa only [ends, dif_pos (show i ∈ J from hi), dif_pos (show j ∈ J from hj),
      Finset.image_insert, Finset.image_singleton] using
      congrArg (Finset.image (Subtype.val : Q → ℝ²)) eq
  have meet (i : ℕ) (hi : i ∈ J) (j : ℕ) (hj : j ∈ J) (ne : i ≠ j) :
      curve i ∩ curve j ⊆ Subtype.val '' ((ends i ∩ ends j : Finset Q) : Set Q) := by
    intro z hz
    have bound : ((curve i ∩ curve j) \ (Q : Set ℝ²)).ncard ≤ totalCrossings D := by
      calc
        _ ≤ ∑ k ∈ J.erase i, ((curve i ∩ curve k) \ (Q : Set ℝ²)).ncard :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨ne.symm, hj⟩)
        _ ≤ totalCrossings D := by
          unfold totalCrossings
          exact Finset.single_le_sum (s := J) (f := fun l =>
            ∑ k ∈ J.erase l, ((curve l ∩ curve k) \ (Q : Set ℝ²)).ncard)
            (fun _ _ => Nat.zero_le _) hi
    have empty : (curve i ∩ curve j) \ (Q : Set ℝ²) = ∅ :=
      (Set.ncard_eq_zero (D.hfin i hi j hj ne)).mp (by
        rw [zero] at bound
        exact Nat.eq_zero_of_le_zero bound)
    have zQ : z ∈ Q := by
      by_contra hn
      have hmem : z ∈ (curve i ∩ curve j) \ (Q : Set ℝ²) := ⟨hz, hn⟩
      rwa [empty] at hmem
    exact ⟨⟨z, zQ⟩, Finset.mem_inter.mpr ⟨end_mem hi hz.1, end_mem hj hz.2⟩, rfl⟩
  simpa using OMA.Grid652.plane_drawing_bound Q Finset.univ J ends curve drawn
    (fun _ _ => Finset.subset_univ _) simple meet


open scoped EuclideanGeometry

theorem oriented_crossing_bound
    (Q : Finset ℝ²) (E : Finset (ℝ² × ℝ²))
    (γ : (ℝ² × ℝ²) → ℝ → ℝ²) (hQ : 0 < Q.card) (dense : 6 * Q.card ≤ E.card)
    (good : ∀ e ∈ E, e.1 ∈ Q ∧ e.2 ∈ Q ∧ e.1 ≠ e.2 ∧ e.swap ∉ E ∧
      γ e 0 = e.1 ∧ γ e 1 = e.2 ∧ ContinuousOn (γ e) (Set.Icc 0 1) ∧
      Set.InjOn (γ e) (Set.Icc 0 1) ∧ ∀ x ∈ Set.Ioo (0 : ℝ) 1, γ e x ∉ Q)
    (finite : ∀ e ∈ E, ∀ f ∈ E, e ≠ f →
      ((γ e '' Set.Ioo (0 : ℝ) 1) ∩ (γ f '' Set.Ioo (0 : ℝ) 1)).Finite) :
    let X := ∑ e ∈ E, ∑ f ∈ E.erase e,
      ((γ e '' Set.Ioo (0 : ℝ) 1) ∩ (γ f '' Set.Ioo (0 : ℝ) 1)).ncard
    E.card ^ 3 ≤ 1024 * Q.card ^ 2 * X := by
  classical
  let : Nonempty ↥E := ⟨(Finset.card_pos.mp (by omega : 0 < E.card)).choose,
    (Finset.card_pos.mp (by omega : 0 < E.card)).choose_spec⟩
  let emb : ↥E ↪ ℕ :=
    (Fintype.equivFin ↥E).toEmbedding.trans ⟨Fin.val, Fin.val_injective⟩
  let J := E.attach.map emb
  let e (i : ℕ) : ↥E := Function.invFun emb i
  have left (a : ↥E) : e (emb a) = a := Function.leftInverse_invFun emb.injective a
  have right {i : ℕ} (hi : i ∈ J) : emb (e i) = i := by
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hi
    rw [left]
  have einj : Set.InjOn (fun i => (e i).val) (J : Set ℕ) := by
    intro i hi j hj h
    rw [← right hi, ← right hj, Subtype.ext h]
  let arc (i : ℕ) : C(unitInterval, ℝ²) :=
    ⟨fun t => γ (e i) t,
      (good (e i) (e i).property).2.2.2.2.2.2.1.comp_continuous
        continuous_subtype_val (fun _ => Subtype.property _)⟩
  have arc0 (i : ℕ) : arc i 0 = (e i).val.1 :=
    (good (e i) (e i).property).2.2.2.2.1
  have arc1 (i : ℕ) : arc i 1 = (e i).val.2 :=
    (good (e i) (e i).property).2.2.2.2.2.1
  have int_mem (i : ℕ) (t : unitInterval) (h0 : 0 < t) (h1 : t < 1) : arc i t ∉ Q :=
    (good (e i) (e i).property).2.2.2.2.2.2.2.2 t ⟨h0, h1⟩
  have image_eq (i : ℕ) : Set.range (arc i) \ (Q : Set ℝ²) =
      γ (e i) '' Set.Ioo (0 : ℝ) 1 := by
    ext z
    constructor
    · rintro ⟨⟨t, rfl⟩, h⟩
      have h0 : t ≠ 0 := fun eq => h (by rw [eq, arc0]; exact (good (e i) (e i).property).1)
      have h1 : t ≠ 1 := fun eq => h (by rw [eq, arc1]; exact (good (e i) (e i).property).2.1)
      refine ⟨t.val, ⟨?_, ?_⟩, rfl⟩
      · exact lt_of_le_of_ne t.property.1 (fun eq => h0 (Subtype.ext eq.symm))
      · exact lt_of_le_of_ne t.property.2 (fun eq => h1 (Subtype.ext eq))
    · rintro ⟨t, ht, rfl⟩
      let t' : unitInterval := ⟨t, ht.1.le, ht.2.le⟩
      exact ⟨⟨t', rfl⟩, int_mem i t' ht.1 ht.2⟩
  have meet_eq (i j : ℕ) : (Set.range (arc i) ∩ Set.range (arc j)) \ (Q : Set ℝ²) =
      (γ (e i) '' Set.Ioo (0 : ℝ) 1) ∩ (γ (e j) '' Set.Ioo (0 : ℝ) 1) := by
    rw [← image_eq i, ← image_eq j]
    ext z
    simp only [Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  let D : CurveDrawing Q J := {
    γ := arc
    hinj i _ t s h := Subtype.ext
      ((good (e i) (e i).property).2.2.2.2.2.2.2.1 t.property s.property h)
    h0 i _ := by rw [arc0]; exact (good (e i) (e i).property).1
    h1 i _ := by rw [arc1]; exact (good (e i) (e i).property).2.1
    hint i _ := int_mem i
    hsimple := by
      intro i hi j hj h
      simp only [arc0, arc1] at h
      have gi := good (e i) (e i).property
      have hfirst : (e i).val.1 = (e j).val.1 ∨ (e i).val.1 = (e j).val.2 := by
        have hmem : (e i).val.1 ∈ ({(e j).val.1, (e j).val.2} : Finset ℝ²) := by
          rw [← h]
          simp
        simpa using hmem
      have hsecond : (e i).val.2 = (e j).val.1 ∨ (e i).val.2 = (e j).val.2 := by
        have hmem : (e i).val.2 ∈ ({(e j).val.1, (e j).val.2} : Finset ℝ²) := by
          rw [← h]
          simp
        simpa using hmem
      apply einj hi hj
      rcases hfirst with h₁ | h₁ <;> rcases hsecond with h₂ | h₂
      · exact (gi.2.2.1 (h₁.trans h₂.symm)).elim
      · exact Prod.ext h₁ h₂
      · have eq : (e j).val = (e i).val.swap := Prod.ext h₂.symm h₁.symm
        exact (gi.2.2.2.1 (eq ▸ (e j).property)).elim
      · exact (gi.2.2.1 (h₁.trans h₂.symm)).elim
    hfin i hi j hj hne := by
      rw [meet_eq]
      exact finite (e i) (e i).property (e j) (e j).property (fun h => hne (einj hi hj h)) }
  let cross (a b : ℝ² × ℝ²) :=
    ((γ a '' Set.Ioo (0 : ℝ) 1) ∩ (γ b '' Set.Ioo (0 : ℝ) 1)).ncard
  have hX : totalCrossings D = ∑ a ∈ E, ∑ b ∈ E.erase a, cross a b := by
    unfold totalCrossings
    apply Finset.sum_bij (fun i _ => (e i).val)
    · exact fun i _ => (e i).property
    · exact fun i hi j hj h => einj hi hj h
    · intro a ha
      exact ⟨emb ⟨a, ha⟩, Finset.mem_map.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩,
        congrArg Subtype.val (left ⟨a, ha⟩)⟩
    · intro i hi
      apply Finset.sum_bij (fun j _ => (e j).val)
      · intro j hj
        obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
        exact Finset.mem_erase.mpr ⟨fun h => hne (einj hj hi h), (e j).property⟩
      · exact fun j hj k hk h => einj (Finset.mem_of_mem_erase hj) (Finset.mem_of_mem_erase hk) h
      · intro a ha
        obtain ⟨hne, ha⟩ := Finset.mem_erase.mp ha
        have eq := congrArg Subtype.val (left ⟨a, ha⟩)
        refine ⟨emb ⟨a, ha⟩, Finset.mem_erase.mpr ⟨?_,
          Finset.mem_map.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩⟩, eq⟩
        exact fun h => hne (eq.symm.trans (congrArg (fun j => (e j).val) h))
      · intro j _
        change ((Set.range (arc i) ∩ Set.range (arc j)) \ (Q : Set ℝ²)).ncard = _
        rw [meet_eq]
  have hJ : J.card = E.card := by simp [J]
  rcases crossing_lemma_of_planar_and_no_adj planar_curveDrawing_bound
      exists_no_adj_crossing Q J D with h | h
  · have hlin := linear_crossing_bound planar_curveDrawing_bound Q J D
    rw [hJ] at h hlin
    have hmany : E.card ≤ totalCrossings D := by omega
    rw [← hX]
    calc
      E.card ^ 3 = E.card ^ 2 * E.card := by ring
      _ ≤ (24 * Q.card) ^ 2 * totalCrossings D := Nat.mul_le_mul (Nat.pow_le_pow_left h _) hmany
      _ ≤ 1024 * Q.card ^ 2 * totalCrossings D := by
        rw [mul_pow]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
  · simpa only [hJ, hX] using h

end OMA.Erdos604CrossingLemma

open scoped EuclideanGeometry in
theorem OMA.solution : OMA.R_Erdos652_erdos_652_variants_order_sqrt_R1_H1_R1.H1 := by
  refine ⟨1024, by norm_num, ?_⟩
  intro Q E γ hQ dense good finite
  exact_mod_cast OMA.Erdos604CrossingLemma.oriented_crossing_bound Q E γ hQ dense good finite
