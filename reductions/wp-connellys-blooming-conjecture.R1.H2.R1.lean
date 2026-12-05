import OMAReductions.R_wp_connellys_blooming_conjecture_R1

-- Reduction wp-connellys-blooming-conjecture.R1.H2.R1 of step wp-connellys-blooming-conjecture.R1.H2
-- Credit: @pRizz

/-!
Rigid placements on a facet-aligned triangular cover preserve line
segments on each triangle. Therefore the supremum distance between
placements is exactly the maximum distance at their finitely many
vertices. Connectedness can be tested in the finite coordinate image.
-/

open Set Metric OMA.S_wp_connellys_blooming_conjecture

namespace OMA.R_wp_connellys_blooming_conjecture_R1_H2_R1

private theorem triangle_vertex (v : Fin 3 → Paper) (i : Fin 3) : v i ∈ triangle v :=
  subset_convexHull ℝ (Set.range v) (Set.mem_range_self i)

private theorem triangle_in_disk {D : Set Paper} {cells : Finset (Fin 3 → Paper)}
    (hD : D = ⋃ v ∈ cells, triangle v) {v : Fin 3 → Paper} (hv : v ∈ cells) :
    triangle v ⊆ D := by
  intro x hx
  rw [hD]
  exact Set.mem_iUnion₂.mpr ⟨v, hv, hx⟩

private theorem closed_triangle_from_interior (v : Fin 3 → Paper)
    (hI : (interior (triangle v)).Nonempty) :
    closure (interior (triangle v)) = triangle v := by
  have hc := (Set.finite_range v).isClosed_convexHull (𝕜 := ℝ)
  unfold triangle at hI ⊢
  rw [(convex_convexHull ℝ (Set.range v)).closure_interior_eq_closure_of_nonempty_interior hI]
  exact hc.closure_eq

/-- Continuity carries the interior plate rigidity to the closed triangle. -/
theorem distances_on_triangle {P : Set Space} {D : Set Paper} {folded pos : Paper → Space}
    {v : Fin 3 → Paper} (hD : triangle v ⊆ D)
    (hI : (interior (triangle v)).Nonempty) (hF : ContinuousOn folded D)
    (hP : ContinuousOn pos D) (hRig : RigidOnPlates P D folded pos)
    (hplate : ∃ F : Set Space, IsExposed ℝ P F ∧ Module.finrank ℝ (vectorSpan ℝ F) = 2 ∧
      MapsTo folded (interior (triangle v)) (intrinsicInterior ℝ F)) :
    ∀ x ∈ triangle v, ∀ y ∈ triangle v, dist (pos x) (pos y) = dist (folded x) (folded y) := by
  obtain ⟨F,hFface,hFdim,hMap⟩ := hplate
  have hConv := (convex_convexHull ℝ (Set.range v)).interior
  have hInterior : ∀ x ∈ interior (triangle v), ∀ y ∈ interior (triangle v),
      dist (pos x) (pos y) = dist (folded x) (folded y) :=
    hRig F hFface hFdim _ hConv.isPreconnected (interior_mono hD) hMap
  have hClosure : triangle v ⊆ closure (interior (triangle v)) := by
    rw [closed_triangle_from_interior v hI]
  have hFixedY (y : Paper) (hy : y ∈ interior (triangle v)) :
      EqOn (fun x => dist (pos x) (pos y)) (fun x => dist (folded x) (folded y)) (triangle v) :=
    (show EqOn (fun x => dist (pos x) (pos y)) (fun x => dist (folded x) (folded y))
      (interior (triangle v)) from fun x hx => hInterior x hx y hy).of_subset_closure
      (continuous_dist.comp_continuousOn ((hP.mono hD).prodMk continuousOn_const))
      (continuous_dist.comp_continuousOn ((hF.mono hD).prodMk continuousOn_const))
      interior_subset hClosure
  intro x hx y hy
  have hFixedX : EqOn (fun z => dist (pos x) (pos z)) (fun z => dist (folded x) (folded z))
      (triangle v) :=
    (show EqOn (fun z => dist (pos x) (pos z)) (fun z => dist (folded x) (folded z))
      (interior (triangle v)) from fun z hz => hFixedY z hz hx).of_subset_closure
      (continuous_dist.comp_continuousOn (continuousOn_const.prodMk (hP.mono hD)))
      (continuous_dist.comp_continuousOn (continuousOn_const.prodMk (hF.mono hD)))
      interior_subset hClosure
  exact hFixedX hy

private theorem preserves_combination {T : Set Paper} (hT : Convex ℝ T)
    {pos folded : Paper → Space} {A : Paper →ᵃ[ℝ] Space} (hA : EqOn folded A T)
    (hDist : ∀ x ∈ T, ∀ y ∈ T, dist (pos x) (pos y) = dist (folded x) (folded y))
    {x y : Paper} (hx : x ∈ T) (hy : y ∈ T) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    pos (a • x + b • y) = a • pos x + b • pos y := by
  let w := a • x + b • y
  have hw : w ∈ T := hT hx hy ha hb hab
  have ha' : a = 1-b := by linarith
  have hwLine : w = AffineMap.lineMap x y b := by
    rw [AffineMap.lineMap_apply_module, ← ha']
  have hAline : A w = AffineMap.lineMap (A x) (A y) b := by
    rw [hwLine, A.apply_lineMap]
  have hl : dist (pos x) (pos w) = b * dist (pos x) (pos y) := by
    rw [hDist x hx w hw, hDist x hx y hy, hA hx, hA hw, hA hy, hAline]
    simpa only [Real.norm_of_nonneg hb] using dist_left_lineMap (A x) (A y) b
  have hr : dist (pos w) (pos y) = (1-b) * dist (pos x) (pos y) := by
    rw [hDist w hw y hy, hDist x hx y hy, hA hx, hA hw, hA hy, hAline]
    simpa only [Real.norm_of_nonneg (sub_nonneg.mpr (by linarith : b ≤ 1))] using dist_lineMap_right (A x) (A y) b
  have he := eq_lineMap_of_dist_eq_mul_of_dist_eq_mul hl hr
  simpa only [AffineMap.lineMap_apply_module, ← ha'] using he

/-- The uniform displacement on a material triangle is bounded by the
largest of the displacements at its vertices. -/
theorem triangle_dist_bound (v : Fin 3 → Paper) (folded f g : Paper → Space)
    (A : Paper →ᵃ[ℝ] Space) (hA : EqOn folded A (triangle v))
    (hf : ∀ x ∈ triangle v, ∀ y ∈ triangle v, dist (f x) (f y) = dist (folded x) (folded y))
    (hg : ∀ x ∈ triangle v, ∀ y ∈ triangle v, dist (g x) (g y) = dist (folded x) (folded y))
    {R : ℝ} (hV : ∀ i, dist (f (v i)) (g (v i)) ≤ R) :
    ∀ x ∈ triangle v, dist (f x) (g x) ≤ R := by
  let good := {x ∈ triangle v | dist (f x) (g x) ≤ R}
  have hConv : Convex ℝ (triangle v) := convex_convexHull ℝ _
  have hGood : Convex ℝ good := by
    intro x hx y hy a b ha hb hab
    have hxT : x ∈ triangle v := hx.1
    have hyT : y ∈ triangle v := hy.1
    refine ⟨hConv hxT hyT ha hb hab, ?_⟩
    rw [preserves_combination hConv hA hf hxT hyT ha hb hab,
      preserves_combination hConv hA hg hxT hyT ha hb hab, dist_eq_norm]
    change ‖(a • f x + b • f y) - (a • g x + b • g y)‖ ≤ R
    have hEq : (a • f x + b • f y) - (a • g x + b • g y) =
        a • (f x - g x) + b • (f y - g y) := by simp only [smul_sub]; abel
    rw [hEq]
    calc
      ‖a • (f x - g x) + b • (f y - g y)‖ ≤ a * dist (f x) (g x) + b * dist (f y) (g y) := by
        simpa only [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, ← dist_eq_norm]
          using norm_add_le (a • (f x - g x)) (b • (f y - g y))
      _ ≤ a*R + b*R := add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
        (mul_le_mul_of_nonneg_left hy.2 hb)
      _ = R := by rw [← add_mul, hab, one_mul]
  have hRange : Set.range v ⊆ good := by
    rintro _ ⟨i,rfl⟩
    exact ⟨triangle_vertex v i, hV i⟩
  intro x hx
  exact (convexHull_min hRange hGood hx).2

/-- On a facet-aligned triangular cover, evaluation at its vertices is an
isometry for the compact-open metric on legal placements. -/
theorem anchors_isometry {D : Set Paper} [CompactSpace D] {P : Set Space}
    (folded : Paper → Space) (hfold : ContinuousOn folded D)
    (cells : Finset (Fin 3 → Paper)) (hD : D = ⋃ v ∈ cells, triangle v)
    (hcover : ∀ v ∈ cells, (interior (triangle v)).Nonempty ∧
      (∃ A : Paper →ᵃ[ℝ] Space, EqOn folded A (triangle v)) ∧
      (∃ F : Set Space, IsExposed ℝ P F ∧ Module.finrank ℝ (vectorSpan ℝ F) = 2 ∧
        MapsTo folded (interior (triangle v)) (intrinsicInterior ℝ F)))
    (anchor : ↥cells × Fin 3 → D)
    (hanchor : ∀ i, (anchor i).val = i.1.val i.2)
    (S : Set C(D,Space))
    (hLegal : ∀ f : S, ∃ pos : Paper → Space, (∀ x : D, pos x = f.val x) ∧
      RigidOnPlates P D folded pos) :
    Isometry (fun f : S => fun i => f.val (anchor i)) := by
  apply Isometry.of_dist_eq
  intro f g
  let valF := fun i => f.val (anchor i)
  let valG := fun i => g.val (anchor i)
  change dist valF valG = dist f.val g.val
  apply le_antisymm
  · exact (dist_pi_le_iff dist_nonneg).mpr (fun i =>
      ContinuousMap.dist_apply_le_dist (anchor i))
  · apply (ContinuousMap.dist_le dist_nonneg).mpr
    intro x
    have hxUnion : x.val ∈ ⋃ v ∈ cells, triangle v := by
      rw [← hD]
      exact x.property
    obtain ⟨v,hv,hx⟩ := Set.mem_iUnion₂.mp hxUnion
    obtain ⟨hI,⟨A,hA⟩,hFace⟩ := hcover v hv
    obtain ⟨posF,hposF,hRigF⟩ := hLegal f
    obtain ⟨posG,hposG,hRigG⟩ := hLegal g
    have hpF : ContinuousOn posF D := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact f.val.continuous.congr (fun z => (hposF z).symm)
    have hpG : ContinuousOn posG D := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact g.val.continuous.congr (fun z => (hposG z).symm)
    have hTD := triangle_in_disk hD hv
    have hdF := distances_on_triangle hTD hI hfold hpF hRigF hFace
    have hdG := distances_on_triangle hTD hI hfold hpG hRigG hFace
    have hVertex (i : Fin 3) : dist (posF (v i)) (posG (v i)) ≤ dist valF valG := by
      let b : ↥cells × Fin 3 := (⟨v,hv⟩,i)
      rw [show v i = (anchor b).val from (hanchor b).symm, hposF, hposG]
      exact (dist_pi_le_iff dist_nonneg).mp (le_rfl : dist valF valG ≤ dist valF valG) b
    rw [← hposF x, ← hposG x]
    exact triangle_dist_bound v folded posF posG A hA hdF hdG hVertex x hx

/-- An isometry preserves and reflects membership in a connected component
when the target is its own image. -/
theorem components_in_range_iff {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} (hf : Isometry f) (a b : X) :
    connectedComponent a = connectedComponent b ↔
      connectedComponent (⟨f a, ⟨a,rfl⟩⟩ : Set.range f) =
        connectedComponent (⟨f b, ⟨b,rfl⟩⟩ : Set.range f) := by
  let e := hf.isEmbedding.toHomeomorph
  change connectedComponent a = connectedComponent b ↔
    connectedComponent (e a) = connectedComponent (e b)
  simp only [connectedComponent_eq_iff_mem]
  constructor
  · intro h
    exact e.continuous.mapsTo_connectedComponent b h
  · intro h
    have h' := e.symm.continuous.mapsTo_connectedComponent (e b) h
    simpa only [Homeomorph.symm_apply_apply] using h'

/-- A finite triangular cover adapted to the interiors of the original facets. -/
def H1 : Prop :=
  ∀ (vertices : Finset Space), let P := convexHull ℝ (vertices : Set Space)
    (interior P).Nonempty → ∀ (D : Set Paper) (folded flat : Paper → Space),
      IsNet P D folded flat →
      ∃ cells : Finset (Fin 3 → Paper), D = ⋃ v ∈ cells, triangle v ∧
        ∀ v ∈ cells, (interior (triangle v)).Nonempty ∧
          (∃ A : Paper →ᵃ[ℝ] Space, EqOn folded A (triangle v)) ∧
          ∃ F : Set Space, IsExposed ℝ P F ∧ Module.finrank ℝ (vectorSpan ℝ F) = 2 ∧
            MapsTo folded (interior (triangle v)) (intrinsicInterior ℝ F)

/-- The prescribed endpoint coordinates are in one component of the finite image. -/
def H2 : Prop :=
  ∀ (vertices : Finset Space), let P := convexHull ℝ (vertices : Set Space)
    (interior P).Nonempty → ∀ (D : Set Paper) (folded flat : Paper → Space),
      IsNet P D folded flat →
      let S : Set C(D, Space) := {f | ∃ pos : Paper → Space,
        (∀ x : D, pos x = f x) ∧ RigidOnPlates P D folded pos ∧ WithoutOverlap D pos}
      ∀ (cells : Finset (Fin 3 → Paper)), D = ⋃ v ∈ cells, triangle v →
        (∀ v ∈ cells, (interior (triangle v)).Nonempty ∧
          (∃ A : Paper →ᵃ[ℝ] Space, EqOn folded A (triangle v)) ∧
          ∃ F : Set Space, IsExposed ℝ P F ∧ Module.finrank ℝ (vectorSpan ℝ F) = 2 ∧
            MapsTo folded (interior (triangle v)) (intrinsicInterior ℝ F)) →
        ∀ anchors : ↥cells × Fin 3 → D, (∀ i, (anchors i).val = i.1.val i.2) →
          let V : S → (↥cells × Fin 3 → Space) := fun f i => f.val (anchors i)
          ∀ a b : S, (∀ x : D, a.val x = folded x) → (∀ x : D, b.val x = flat x) →
            connectedComponent (⟨V a, ⟨a,rfl⟩⟩ : Set.range V) =
              connectedComponent (⟨V b, ⟨b,rfl⟩⟩ : Set.range V)

theorem main : H1 → H2 → OMA.R_wp_connellys_blooming_conjecture_R1.H2 := by
  intro hCover hFinite vertices P hInterior D folded flat hNet S a b ha hb
  obtain ⟨cells,hD,hplates⟩ := hCover vertices hInterior D folded flat hNet
  have hDisk := hNet.1
  obtain ⟨homeo⟩ := hDisk.1
  let : CompactSpace D := homeo.symm.compactSpace
  let anchor (i : ↥cells × Fin 3) : D :=
    ⟨i.1.val i.2, triangle_in_disk hD i.1.property (triangle_vertex _ _)⟩
  have hAnchor (i : ↥cells × Fin 3) : (anchor i).val = i.1.val i.2 := rfl
  have hLegal (f : S) : ∃ pos : Paper → Space, (∀ x : D, pos x = f.val x) ∧
      RigidOnPlates P D folded pos := by
    obtain ⟨pos,hagree,hRigid,_⟩ := f.property
    exact ⟨pos,hagree,hRigid⟩
  have hIso := anchors_isometry folded hDisk.2.1 cells hD hplates anchor hAnchor S hLegal
  exact (components_in_range_iff hIso a b).mpr
    (hFinite vertices hInterior D folded flat hNet cells hD hplates anchor hAnchor a b ha hb)

end OMA.R_wp_connellys_blooming_conjecture_R1_H2_R1
