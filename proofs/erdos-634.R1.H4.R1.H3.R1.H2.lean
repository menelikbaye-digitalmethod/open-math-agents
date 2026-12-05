import OMAReductions.R_erdos_634_R1_H4_R1_H3_R1

/-!
# Step H2 of the reduction erdos-634.R1.H4.R1.H3.R1 (Group 1 prime exclusion given H1)

Excludes the two Group 1 shapes (alpha, 2 alpha, 2 beta) and (2 alpha, beta, alpha + beta)
for a prime number p > 3 of congruent tiles with angles (alpha, beta, 2 alpha + beta),
3 alpha + 2 beta = pi, alpha not in Q * pi, given H1 (rationality of the tile and the j = 1
exclusion p != 2 k^2 - m^2).

Method:
* Reuses basic dissection geometry (`Dissection.side_walk_abc`, `CongruentArea`, `AreaDet`,
  `SssCongruent`) from the Bonfioli / Beeson-Rosu formalization (MIT / Apache-2.0, as in
  `proofs/erdos-634.R1.H2.R1.H2.R1.H3.lean`).
* From H1, the tile sides are commensurable; with s = 2 sin(alpha / 2) = m / k in lowest terms,
  the tile sides are tau * (m k, k^2 - m^2, k^2).
* By `side_walk_abc`, every target side length divided by tau is an integer.
* Combined with Law of Sines and area additivity (`|T.det| = p * |M.det|`):
  - For (alpha, 2 alpha, 2 beta), Bezout gives x = Lambda * m / k^3 in Z and
    p = x^2 * (2 k^2 - m^2) * (3 k^2 - m^2), contradicting primality of p.
  - For (2 alpha, beta, alpha + beta), Bezout gives j = Lambda / k in Z and
    p = j^2 * (2 k^2 - m^2); primality forces j = 1 and p = 2 k^2 - m^2,
    contradicting the second part of H1 after scaling by 1 / tau and relabeling T.
-/

section
namespace Erdos634.SupportFace
open Finset
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem mem_convexHull_max (f : E →ₗ[ℝ] ℝ) (c : ℝ) (s : Finset E)
    (hle : ∀ v ∈ s, f v ≤ c) {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) (hfx : f x = c) :
    x ∈ convexHull ℝ ((s.filter (fun v => f v = c) : Finset E) : Set E) := by
  classical
  rw [Finset.convexHull_eq] at hx
  obtain ⟨w, hw0, hw1, hcm⟩ := hx
  have hcomb : ∑ v ∈ s, w v • v = x := by
    rw [← hcm, Finset.centerMass_eq_of_sum_1 _ _ hw1]; rfl
  have hdef : ∑ v ∈ s, w v * (c - f v) = 0 := by
    have hfsum : ∑ v ∈ s, w v * f v = c := by
      have : f (∑ v ∈ s, w v • v) = ∑ v ∈ s, w v * f v := by
        rw [map_sum]; simp [map_smul, smul_eq_mul]
      rw [hcomb] at this; rw [← this, hfx]
    calc ∑ v ∈ s, w v * (c - f v)
        = (∑ v ∈ s, w v) * c - ∑ v ∈ s, w v * f v := by
          rw [Finset.sum_mul]; rw [← Finset.sum_sub_distrib]; ring_nf
          exact Finset.sum_congr rfl (fun v _ => by ring)
      _ = 0 := by rw [hw1, hfsum]; ring
  have hterm : ∀ v ∈ s, w v * (c - f v) = 0 := by
    refine (Finset.sum_eq_zero_iff_of_nonneg ?_).mp hdef
    intro v hv
    exact mul_nonneg (hw0 v hv) (by linarith [hle v hv])
  have hsupp : ∀ v ∈ s, w v ≠ 0 → f v = c := by
    intro v hv hne
    rcases mul_eq_zero.mp (hterm v hv) with h | h
    · exact absurd h hne
    · linarith
  have hzero : ∀ v ∈ s, v ∉ s.filter (fun v => f v = c) → w v = 0 := by
    intro v hv hnot
    by_contra hne
    exact hnot (Finset.mem_filter.mpr ⟨hv, hsupp v hv hne⟩)
  have hsub : s.filter (fun v => f v = c) ⊆ s := Finset.filter_subset _ _
  have hsum1 : ∑ v ∈ s.filter (fun v => f v = c), w v = 1 := by
    rw [Finset.sum_subset hsub hzero]; exact hw1
  rw [Finset.convexHull_eq]
  refine ⟨w, ?_, hsum1, ?_⟩
  · intro v hv; exact hw0 v (Finset.mem_filter.mp hv).1
  · rw [Finset.centerMass_eq_of_sum_1 _ _ hsum1]
    have : ∑ v ∈ s.filter (fun v => f v = c), w v • id v = ∑ v ∈ s, w v • v := by
      refine Finset.sum_subset hsub ?_
      intro v hv hnot; simp [hzero v hv hnot]
    rw [this]; exact hcomb
theorem contact_eq_face (f : E →ₗ[ℝ] ℝ) (c : ℝ) (s : Finset E)
    (hle : ∀ v ∈ s, f v ≤ c) :
    {x ∈ convexHull ℝ (s : Set E) | f x = c}
      = convexHull ℝ ((s.filter (fun v => f v = c) : Finset E) : Set E) := by
  classical
  ext x
  constructor
  · rintro ⟨hx, hfx⟩
    exact mem_convexHull_max f c s hle hx hfx
  · intro hx
    have hsub : ((s.filter (fun v => f v = c) : Finset E) : Set E) ⊆ (s : Set E) := by
      intro v hv; exact (Finset.mem_filter.mp hv).1
    refine ⟨convexHull_mono hsub hx, ?_⟩
    have : convexHull ℝ ((s.filter (fun v => f v = c) : Finset E) : Set E) ⊆ {y | f y = c} := by
      refine convexHull_min ?_ ?_
      · intro v hv; exact (Finset.mem_filter.mp hv).2
      · intro a ha b hb ta tb hta htb htab
        simp only [Set.mem_setOf_eq] at *
        rw [map_add, map_smul, map_smul, ha, hb, smul_eq_mul, smul_eq_mul]
        linear_combination c * htab
    exact this hx
end Erdos634.SupportFace
end

section
namespace Erdos634.SegmentDense
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private noncomputable def par (x b : E) (t : ℝ) : E := (1 - t) • x + t • b
private theorem par_mem_segment {x b : E} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    par x b t ∈ segment ℝ x b := by
  rw [segment_eq_image]
  exact ⟨t, ht, rfl⟩
private theorem par_dist {x b : E} (t : ℝ) : ‖par x b t - x‖ = |t| * ‖b - x‖ := by
  have : par x b t - x = t • (b - x) := by
    simp only [par, smul_sub, sub_smul, one_smul]; abel
  rw [this, norm_smul, Real.norm_eq_abs]
private theorem par_injOn {x b : E} (hxb : x ≠ b) : Function.Injective (par x b) := by
  intro s t hst
  have h : (s - t) • (b - x) = 0 := by
    have : par x b s - par x b t = (s - t) • (b - x) := by
      simp only [par, smul_sub, sub_smul, one_smul]; abel
    rw [← this, hst, sub_self]
  rcases smul_eq_zero.mp h with h1 | h2
  · linarith [sub_eq_zero.mp (by linarith [h1] : s - t = 0)]
  · exact absurd (sub_eq_zero.mp h2).symm hxb
theorem subset_closure_diff_finite {a b : E} (hab : a ≠ b) {F : Set E} (hF : F.Finite) :
    segment ℝ a b ⊆ closure (segment ℝ a b \ F) := by
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨p, hp, hxp⟩ : ∃ p, p ∈ ({a, b} : Set E) ∧ x ≠ p := by
    by_cases h : x = a
    · exact ⟨b, by simp, by rw [h]; exact hab⟩
    · exact ⟨a, by simp, h⟩
  have hpmem : p ∈ segment ℝ a b := by
    rcases hp with h | h
    · rw [h]; exact left_mem_segment ℝ a b
    · rw [h]; exact right_mem_segment ℝ a b
  have hseg : segment ℝ x p ⊆ segment ℝ a b :=
    (convex_segment a b).segment_subset hx hpmem
  have hnorm : 0 < ‖p - x‖ := by
    rw [norm_pos_iff]
    exact sub_ne_zero.mpr (Ne.symm hxp)
  set δ : ℝ := min 1 (ε / (2 * ‖p - x‖)) with hδdef
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hinf : (Set.Ioo (0:ℝ) δ).Infinite := Set.Ioo_infinite hδ
  have himg : ((par x p) '' Set.Ioo (0:ℝ) δ).Infinite :=
    hinf.image ((par_injOn hxp).injOn)
  obtain ⟨y, hy, hyF⟩ := (himg.diff hF).nonempty
  obtain ⟨t, ht, rfl⟩ := hy
  refine ⟨par x p t, ⟨hseg (par_mem_segment ⟨le_of_lt ht.1, le_trans (le_of_lt ht.2) (min_le_left _ _)⟩), hyF⟩, ?_⟩
  rw [dist_comm, dist_eq_norm, par_dist, abs_of_pos ht.1]
  have h1 : t < ε / (2 * ‖p - x‖) := lt_of_lt_of_le ht.2 (min_le_right _ _)
  calc t * ‖p - x‖ < (ε / (2 * ‖p - x‖)) * ‖p - x‖ := by
        exact mul_lt_mul_of_pos_right h1 hnorm
    _ = ε / 2 := by field_simp
    _ < ε := by linarith
end Erdos634.SegmentDense
end

section
open scoped ENNReal
namespace Erdos634.Geometry
open MeasureTheory Set
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)
structure Tri where
  pts : Fin 3 → Plane
  indep : AffineIndependent ℝ pts
namespace Tri
def carrier (T : Tri) : Set Plane := convexHull ℝ (Set.range T.pts)
theorem convex (T : Tri) : Convex ℝ T.carrier := convex_convexHull ℝ _
theorem isCompact (T : Tri) : IsCompact T.carrier :=
  (Set.finite_range _).isCompact_convexHull ℝ
theorem measurableSet (T : Tri) : MeasurableSet T.carrier := T.isCompact.measurableSet
theorem nullMeasurableSet (T : Tri) : NullMeasurableSet T.carrier volume :=
  T.measurableSet.nullMeasurableSet
theorem volume_frontier (T : Tri) : volume (frontier T.carrier) = 0 :=
  T.convex.addHaar_frontier volume
theorem affineSpan_eq_top (T : Tri) : affineSpan ℝ T.carrier = ⊤ := by
  have h : affineSpan ℝ T.carrier = affineSpan ℝ (Set.range T.pts) :=
    affineSpan_convexHull _
  rw [h]
  exact T.indep.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)
theorem interior_nonempty (T : Tri) : (interior T.carrier).Nonempty :=
  T.convex.interior_nonempty_iff_affineSpan_eq_top.mpr T.affineSpan_eq_top
theorem volume_pos (T : Tri) : 0 < volume T.carrier :=
  (isOpen_interior.measure_pos volume T.interior_nonempty).trans_le
    (measure_mono interior_subset)
theorem volume_ne_top (T : Tri) : volume T.carrier ≠ ⊤ := T.isCompact.measure_lt_top.ne
end Tri
structure Dissection (N : ℕ) where
  target : Tri
  tile : Fin N → Tri
  covers : (⋃ i, (tile i).carrier) = target.carrier
  interiors_disjoint :
    Pairwise fun i j => Disjoint (interior (tile i).carrier) (interior (tile j).carrier)
namespace Dissection
variable {N : ℕ}
theorem aedisjoint (D : Dissection N) {i j : Fin N} (hij : i ≠ j) :
    AEDisjoint volume (D.tile i).carrier (D.tile j).carrier := by
  have hsub : (D.tile i).carrier ∩ (D.tile j).carrier ⊆
      frontier (D.tile i).carrier ∪ frontier (D.tile j).carrier := by
    rintro x ⟨hxi, hxj⟩
    by_cases h1 : x ∈ interior (D.tile i).carrier
    · by_cases h2 : x ∈ interior (D.tile j).carrier
      · exfalso
        have hd : Disjoint (interior (D.tile i).carrier) (interior (D.tile j).carrier) :=
          D.interiors_disjoint hij
        exact Set.disjoint_left.mp hd h1 h2
      · exact Or.inr ⟨subset_closure hxj, h2⟩
    · exact Or.inl ⟨subset_closure hxi, h1⟩
  refine measure_mono_null hsub ?_
  exact measure_union_null (D.tile i).volume_frontier (D.tile j).volume_frontier
theorem volume_target (D : Dissection N) :
    volume D.target.carrier = ∑ i, volume (D.tile i).carrier := by
  have h := measure_biUnion_finset₀ (μ := volume)
    (s := (Finset.univ : Finset (Fin N))) (f := fun i => (D.tile i).carrier)
    (fun _ _ _ _ hij => D.aedisjoint hij)
    (fun i _ => (D.tile i).nullMeasurableSet)
  have hU : (⋃ i ∈ (Finset.univ : Finset (Fin N)), (D.tile i).carrier) = D.target.carrier := by
    rw [← D.covers]; simp
  rw [hU] at h
  exact h
theorem volume_target_of_congruent (D : Dissection N) (v : ℝ≥0∞)
    (hv : ∀ i, volume (D.tile i).carrier = v) :
    volume D.target.carrier = (N : ℝ≥0∞) * v := by
  rw [D.volume_target]
  simp [hv]
end Dissection
noncomputable def cornerAngle (p q r : Plane) : ℝ :=
  EuclideanGeometry.angle (V := Plane) p q r
def HasEdgeChains {N : ℕ} (D : Dissection N) (edgeOf : Fin N → Fin 3 → Set Plane) : Prop :=
  ∀ i : Fin 3, ∃ (part : Finset (Fin N × Fin 3)),
    (⋃ e ∈ part, edgeOf e.1 e.2) = segment ℝ (D.target.pts i) (D.target.pts (i + 1))
def Tri.edge (T : Tri) (i : Fin 3) : Set Plane := segment ℝ (T.pts i) (T.pts (i + 1))
theorem tile_contact_face (T : Tri) (f : Plane →ₗ[ℝ] ℝ) (c : ℝ)
    (hle : ∀ x ∈ T.carrier, f x ≤ c) :
    {x ∈ T.carrier | f x = c}
      = convexHull ℝ (((Finset.univ.image T.pts).filter (fun v => f v = c) : Finset Plane) :
          Set Plane) := by
  classical
  have hmem : ∀ v ∈ (Finset.univ.image T.pts), f v ≤ c := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact hle _ (subset_convexHull ℝ _ ⟨i, rfl⟩)
  have hcar : T.carrier = convexHull ℝ ((Finset.univ.image T.pts : Finset Plane) : Set Plane) := by
    rw [Tri.carrier]; congr 1
    ext x; constructor
    · rintro ⟨i, rfl⟩; exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    · intro hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact ⟨i, rfl⟩
  rw [hcar]
  exact Erdos634.SupportFace.contact_eq_face f c _ hmem
theorem two_vertices_on_line (T : Tri) (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0)
    (hall : ∀ i, f (T.pts i) = c) : False := by
  have hsub : T.carrier ⊆ {x | f x = c} := by
    rw [Tri.carrier]
    refine convexHull_min ?_ ?_
    · rintro x ⟨i, rfl⟩; exact hall i
    · intro a ha b hb ta tb hta htb htab
      simp only [Set.mem_setOf_eq] at *
      rw [map_add, map_smul, map_smul, ha, hb, smul_eq_mul, smul_eq_mul]
      linear_combination c * htab
  obtain ⟨x, hx⟩ := T.interior_nonempty
  have hxc : f x = c := hsub (interior_subset hx)
  obtain ⟨y, hy⟩ : ∃ y, f y ≠ 0 := by
    by_contra h
    push_neg at h
    exact hf (LinearMap.ext fun z => by simp [h z])
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  set t : ℝ := ε / (2 * ‖y‖) with ht
  have hynorm : 0 < ‖y‖ := by
    rcases eq_or_ne y 0 with rfl | hy0
    · simp at hy
    · exact norm_pos_iff.mpr hy0
  have htpos : 0 < t := by positivity
  have hdist : dist (x + t • y) x = t * ‖y‖ := by
    rw [dist_eq_norm]
    have hxy : x + t • y - x = t • y := by abel
    rw [hxy, norm_smul, Real.norm_eq_abs, abs_of_pos htpos]
  have hmemball : x + t • y ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, hdist]
    have hhalf : t * ‖y‖ = ε / 2 := by rw [ht]; field_simp
    rw [hhalf]; linarith
  have : f (x + t • y) = c := hsub (interior_subset (hball hmemball))
  rw [map_add, map_smul, hxc, smul_eq_mul] at this
  have : t * f y = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h (ne_of_gt htpos)
  · exact hy h
theorem tile_subset_target (D : Dissection N) (j : Fin N) :
    (D.tile j).carrier ⊆ D.target.carrier := by
  rw [← D.covers]; exact Set.subset_iUnion (fun i => (D.tile i).carrier) j
theorem Tri.isClosed_edge (T : Tri) (k : Fin 3) : IsClosed (T.edge k) := by
  have hc : IsCompact (T.edge k) := by
    rw [Tri.edge, segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  exact hc.isClosed
theorem Tri.pair_eq_edge (T : Tri) {p q : Fin 3} (hpq : p ≠ q) :
    ∃ k, segment ℝ (T.pts p) (T.pts q) = T.edge k := by
  simp only [Tri.edge]
  fin_cases p <;> fin_cases q <;> simp_all <;>
    [ exact ⟨0, rfl⟩;
      exact ⟨2, segment_symm ℝ _ _⟩;
      exact ⟨0, segment_symm ℝ _ _⟩;
      exact ⟨1, rfl⟩;
      exact ⟨2, rfl⟩;
      exact ⟨1, segment_symm ℝ _ _⟩ ]
noncomputable def Tri.basis (T : Tri) : AffineBasis (Fin 3) ℝ Plane :=
  AffineBasis.mk T.pts T.indep (by
    have := T.affineSpan_eq_top
    rwa [Tri.carrier, affineSpan_convexHull] at this)
theorem exists_supporting (T : Tri) (i : Fin 3) :
    ∃ (f : Plane →ₗ[ℝ] ℝ) (c : ℝ), f ≠ 0 ∧ (∀ x ∈ T.carrier, f x ≤ c) ∧
      f (T.pts i) = c ∧ f (T.pts (i + 1)) = c ∧ f (T.pts (i + 2)) < c := by
  classical
  set g : Plane →ᵃ[ℝ] ℝ := T.basis.coord (i + 2) with hg
  have hdecomp : ∀ x, g x = g.linear x + g 0 := by
    intro x; simpa using congrFun (AffineMap.decomp g) x
  have hb : ∀ j, g (T.pts j) = if i + 2 = j then 1 else 0 := by
    intro j; exact AffineBasis.coord_apply T.basis (i + 2) j
  have hne1 : i + 2 ≠ i := by fin_cases i <;> decide
  have hne2 : i + 2 ≠ i + 1 := by fin_cases i <;> decide
  have h0 : g (T.pts i) = 0 := by rw [hb]; simp [hne1]
  have h1 : g (T.pts (i + 1)) = 0 := by rw [hb]; simp [hne2]
  have h2 : g (T.pts (i + 2)) = 1 := by rw [hb]; simp
  have hnonneg : ∀ j, (0:ℝ) ≤ g (T.pts j) := by
    intro j; rw [hb]; split <;> norm_num
  refine ⟨-g.linear, g 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro hzero
    have hlin0 : g.linear = 0 := by
      have := congrArg Neg.neg hzero; simpa using this
    have ha := hdecomp (T.pts i)
    have hc := hdecomp (T.pts (i + 2))
    rw [hlin0] at ha hc
    simp only [LinearMap.zero_apply, zero_add] at ha hc
    rw [h0] at ha; rw [h2] at hc
    linarith
  · intro x hx
    rw [Tri.carrier] at hx
    show x ∈ {y : Plane | (-g.linear) y ≤ g 0}
    refine convexHull_min ?_ ?_ hx
    · rintro y ⟨j, rfl⟩
      simp only [Set.mem_setOf_eq, LinearMap.neg_apply]
      linarith [hdecomp (T.pts j), hnonneg j]
    · intro a ha b hb ta tb hta htb htab
      simp only [Set.mem_setOf_eq, LinearMap.neg_apply] at ha hb ⊢
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have key : -(ta * g.linear a + tb * g.linear b)
               = ta * (-g.linear a) + tb * (-g.linear b) := by ring
      rw [key]
      calc ta * (-g.linear a) + tb * (-g.linear b)
          ≤ ta * g 0 + tb * g 0 :=
            add_le_add (mul_le_mul_of_nonneg_left ha hta) (mul_le_mul_of_nonneg_left hb htb)
        _ = g 0 := by rw [← add_mul, htab, one_mul]
  · simp only [LinearMap.neg_apply]; linarith [hdecomp (T.pts i), h0]
  · simp only [LinearMap.neg_apply]; linarith [hdecomp (T.pts (i + 1)), h1]
  · simp only [LinearMap.neg_apply]; linarith [hdecomp (T.pts (i + 2)), h2]
theorem contact_is_edge (T : Tri) (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0)
    (hle : ∀ x ∈ T.carrier, f x ≤ c) {x : Plane} (hx : x ∈ T.carrier) (hfx : f x = c)
    (hxv : ∀ k, x ≠ T.pts k) :
    ∃ k, {y ∈ T.carrier | f y = c} = T.edge k := by
  classical
  set V : Finset (Fin 3) := Finset.univ.filter (fun k => f (T.pts k) = c) with hV
  have himg : (((Finset.univ.image T.pts).filter (fun v => f v = c) : Finset Plane) : Set Plane)
            = T.pts '' (V : Set (Fin 3)) := by
    ext v
    constructor
    · intro hv
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_image] at hv
      obtain ⟨⟨k, _, hk⟩, hfv⟩ := hv
      refine ⟨k, ?_, hk⟩
      rw [Finset.mem_coe, hV, Finset.mem_filter]
      exact ⟨Finset.mem_univ k, by rw [hk]; exact hfv⟩
    · rintro ⟨k, hkV, rfl⟩
      rw [Finset.mem_coe, hV, Finset.mem_filter] at hkV
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_image]
      exact ⟨⟨k, Finset.mem_univ k, rfl⟩, hkV.2⟩
  have hcontact : {y ∈ T.carrier | f y = c} = convexHull ℝ (T.pts '' (V : Set (Fin 3))) := by
    rw [tile_contact_face T f c hle, himg]
  have hxc : x ∈ convexHull ℝ (T.pts '' (V : Set (Fin 3))) := by
    rw [← hcontact]; exact ⟨hx, hfx⟩
  have hcard3 : V.card ≤ 3 := by
    have := Finset.card_le_card (Finset.subset_univ V)
    simpa using this
  interval_cases h : V.card
  · 
    rw [Finset.card_eq_zero] at h
    rw [h] at hxc; simp at hxc
  · 
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h
    rw [hk] at hxc
    simp only [Finset.coe_singleton, Set.image_singleton, convexHull_singleton,
      Set.mem_singleton_iff] at hxc
    exact absurd hxc (hxv k)
  · 
    obtain ⟨p, q, hpq, hV2⟩ := Finset.card_eq_two.mp h
    obtain ⟨k, hk⟩ := T.pair_eq_edge hpq
    refine ⟨k, ?_⟩
    rw [hcontact, hV2]
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
    rw [convexHull_pair, hk]
  · 
    exfalso
    have hall : ∀ k, f (T.pts k) = c := by
      intro k
      have hmem : k ∈ V := by
        have : V = Finset.univ := Finset.eq_univ_of_card V (by simpa using h)
        rw [this]; exact Finset.mem_univ k
      simpa [hV, Finset.mem_filter] using hmem
    exact two_vertices_on_line T f c hf hall
theorem target_contact_side (T : Tri) (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) {i : Fin 3}
    (hle : ∀ x ∈ T.carrier, f x ≤ c) (hi : f (T.pts i) = c) (hi1 : f (T.pts (i + 1)) = c)
    (hi2 : f (T.pts (i + 2)) < c) :
    {x ∈ T.carrier | f x = c} = segment ℝ (T.pts i) (T.pts (i + 1)) := by
  classical
  set V : Finset (Fin 3) := Finset.univ.filter (fun k => f (T.pts k) = c) with hV
  have hexh : ∀ k : Fin 3, k = i ∨ k = i + 1 ∨ k = i + 2 := by
    intro k; fin_cases i <;> fin_cases k <;> decide
  have hVeq : V = {i, i + 1} := by
    apply Finset.Subset.antisymm
    · intro k hk
      rw [hV, Finset.mem_filter] at hk
      rcases hexh k with rfl | rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · exact absurd hk.2 (by linarith)
    · intro k hk
      rw [hV, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · exact hi
      · rw [Finset.mem_singleton.mp hk']; exact hi1
  have himg : (((Finset.univ.image T.pts).filter (fun v => f v = c) : Finset Plane) : Set Plane)
            = T.pts '' (V : Set (Fin 3)) := by
    ext v
    constructor
    · intro hv
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_image] at hv
      obtain ⟨⟨k, _, hk⟩, hfv⟩ := hv
      refine ⟨k, ?_, hk⟩
      rw [Finset.mem_coe, hV, Finset.mem_filter]
      exact ⟨Finset.mem_univ k, by rw [hk]; exact hfv⟩
    · rintro ⟨k, hkV, rfl⟩
      rw [Finset.mem_coe, hV, Finset.mem_filter] at hkV
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_image]
      exact ⟨⟨k, Finset.mem_univ k, rfl⟩, hkV.2⟩
  rw [tile_contact_face T f c hle, himg, hVeq]
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
  rw [convexHull_pair]
theorem hasEdgeChains_edge (D : Dissection N) :
    HasEdgeChains D (fun j k => (D.tile j).edge k) := by
  classical
  intro i
  obtain ⟨f, c, hf, hle, hi, hi1, hi2⟩ := exists_supporting D.target i
  set S : Set Plane := segment ℝ (D.target.pts i) (D.target.pts (i + 1)) with hSdef
  have hS : {x ∈ D.target.carrier | f x = c} = S :=
    target_contact_side D.target f c hle hi hi1 hi2
  set part : Finset (Fin N × Fin 3) :=
    Finset.univ.filter (fun e : Fin N × Fin 3 => (D.tile e.1).edge e.2 ⊆ S) with hpart
  refine ⟨part, ?_⟩
  apply Set.Subset.antisymm
  · 
    intro x hx
    obtain ⟨e, he, hxe⟩ := Set.mem_iUnion₂.mp hx
    have : (D.tile e.1).edge e.2 ⊆ S := by
      rw [hpart, Finset.mem_filter] at he; exact he.2
    exact this hxe
  · 
    have hFfin : (Set.range fun (jk : Fin N × Fin 3) => (D.tile jk.1).pts jk.2).Finite :=
      Set.finite_range _
    have hUclosed : IsClosed (⋃ e ∈ part, (D.tile e.1).edge e.2) :=
      Set.Finite.isClosed_biUnion (Finset.finite_toSet part)
        (fun e _ => (D.tile e.1).isClosed_edge e.2)
    have hnd : D.target.pts i ≠ D.target.pts (i + 1) := by
      intro h
      have hij : i = i + 1 := D.target.indep.injective h
      fin_cases i <;> exact absurd hij (by decide)
    have hkey : S \ (Set.range fun (jk : Fin N × Fin 3) => (D.tile jk.1).pts jk.2)
              ⊆ ⋃ e ∈ part, (D.tile e.1).edge e.2 := by
      rintro x ⟨hxS, hxF⟩
      have hxt : x ∈ D.target.carrier ∧ f x = c := by rw [← hS] at hxS; exact hxS
      obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp (by rw [D.covers]; exact hxt.1)
      have hlej : ∀ y ∈ (D.tile j).carrier, f y ≤ c :=
        fun y hy => hle y (tile_subset_target D j hy)
      have hxv : ∀ k, x ≠ (D.tile j).pts k := by
        intro k hk; exact hxF ⟨(j, k), hk.symm⟩
      obtain ⟨k, hk⟩ := contact_is_edge (D.tile j) f c hf hlej hxj hxt.2 hxv
      have hsub : (D.tile j).edge k ⊆ S := by
        rw [← hk, ← hS]
        rintro y ⟨hy1, hy2⟩
        exact ⟨tile_subset_target D j hy1, hy2⟩
      refine Set.mem_iUnion₂.mpr ⟨(j, k), ?_, ?_⟩
      · rw [hpart, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hsub⟩
      · rw [← hk]; exact ⟨hxj, hxt.2⟩
    calc S ⊆ closure (S \ (Set.range fun (jk : Fin N × Fin 3) => (D.tile jk.1).pts jk.2)) :=
          Erdos634.SegmentDense.subset_closure_diff_finite hnd hFfin
      _ ⊆ closure (⋃ e ∈ part, (D.tile e.1).edge e.2) := closure_mono hkey
      _ = _ := hUclosed.closure_eq
theorem Tri.hausdorff_edge (T : Tri) (k : Fin 3) :
    (MeasureTheory.Measure.hausdorffMeasure 1) (T.edge k) = edist (T.pts k) (T.pts (k + 1)) := by
  rw [Tri.edge]
  exact MeasureTheory.hausdorffMeasure_segment _ _
theorem Tri.carrier_eq_nonneg_coord (T : Tri) :
    T.carrier = {y | ∀ i, 0 ≤ T.basis.coord i y} := by
  have h : Set.range T.pts = Set.range (T.basis : Fin 3 → Plane) := rfl
  rw [Tri.carrier, h]
  exact T.basis.convexHull_eq_nonneg_coord
theorem Tri.ball_subset_of_pos (T : Tri) {x : Plane}
    (hpos : ∀ i, 0 < T.basis.coord i x) :
    ∃ r > 0, Metric.ball x r ⊆ T.carrier := by
  have hopen : IsOpen {y : Plane | ∀ i, 0 < T.basis.coord i y} := by
    have : {y : Plane | ∀ i, 0 < T.basis.coord i y} = ⋂ i, {y | 0 < T.basis.coord i y} := by
      ext y; simp [Set.mem_iInter]
    rw [this]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (AffineMap.continuous_of_finiteDimensional _)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x hpos
  refine ⟨r, hr, fun y hy => ?_⟩
  rw [T.carrier_eq_nonneg_coord]
  exact fun i => (hball hy i).le
theorem Tri.coord_linear_ne_zero (T : Tri) (k : Fin 3) : (T.basis.coord k).linear ≠ 0 := by
  intro h
  have hne : ∀ j : Fin 3, j ≠ j + 1 := by decide
  have e1 : T.basis.coord k (T.pts k) = 1 := T.basis.coord_apply_eq k
  have e2 : T.basis.coord k (T.pts (k + 1)) = 0 := T.basis.coord_apply_ne (hne k)
  have hdiff : T.basis.coord k (T.pts k) - T.basis.coord k (T.pts (k + 1)) = 0 := by
    have hv := (T.basis.coord k).linearMap_vsub (T.pts k) (T.pts (k + 1))
    rw [h] at hv
    simpa using hv.symm
  rw [e1, e2] at hdiff
  norm_num at hdiff
noncomputable def Tri.det (T : Tri) : ℝ :=
  (T.pts 1 - T.pts 0) 0 * (T.pts 2 - T.pts 0) 1 - (T.pts 1 - T.pts 0) 1 * (T.pts 2 - T.pts 0) 0
noncomputable def Tri.leftDir (T : Tri) (k : Fin 3) : Plane :=
  if 0 < T.det then T.pts (k + 1) - T.pts k else T.pts k - T.pts (k + 1)
def cross (u v : Plane) : ℝ := u 0 * v 1 - u 1 * v 0
@[simp] theorem cross_neg_left (u v : Plane) : cross (-u) v = - cross u v := by
  simp only [cross]; simp; ring
@[simp] theorem cross_self (u : Plane) : cross u u = 0 := by simp only [cross]; ring
@[simp] theorem cross_zero_right (u : Plane) : cross u 0 = 0 := by simp only [cross]; simp
theorem cross_add_right (u v w : Plane) : cross u (v + w) = cross u v + cross u w := by
  simp only [cross]; simp; ring
theorem cross_smul_right (t : ℝ) (u v : Plane) : cross u (t • v) = t * cross u v := by
  simp only [cross]; simp; ring
theorem cross_sum_right {n : ℕ} (u : Plane) (g : Fin n → Plane) :
    cross u (∑ i, g i) = ∑ i, cross u (g i) := by
  classical
  induction n with
  | zero => simp
  | succ m ih =>
      rw [Fin.sum_univ_castSucc, cross_add_right, ih, Fin.sum_univ_castSucc]
theorem Tri.det_cyclic (T : Tri) (k : Fin 3) :
    cross (T.pts (k + 1) - T.pts k) (T.pts (k + 2) - T.pts k) = T.det := by
  fin_cases k <;> simp [cross, Tri.det] <;> ring
theorem Tri.coord_mul_det (T : Tri) (k : Fin 3) (y : Plane) :
    T.basis.coord (k + 2) y * T.det = cross (T.pts (k + 1) - T.pts k) (y - T.pts k) := by
  have hsum : ∑ i, T.basis.coord i y = 1 := T.basis.sum_coord_apply_eq_one y
  have hy : ∑ i, T.basis.coord i y • T.pts i = y := T.basis.linear_combination_coord_eq_self y
  have hdec : y - T.pts k = ∑ i, T.basis.coord i y • (T.pts i - T.pts k) := by
    simp only [smul_sub, Finset.sum_sub_distrib, hy, ← Finset.sum_smul, hsum, one_smul]
  rw [hdec, cross_sum_right]
  have hk   : cross (T.pts (k + 1) - T.pts k) (T.pts k - T.pts k) = 0 := by simp
  have hk1  : cross (T.pts (k + 1) - T.pts k) (T.pts (k + 1) - T.pts k) = 0 := cross_self _
  have hk2  := T.det_cyclic k
  have hfin : ∀ j : Fin 3, j = k ∨ j = k + 1 ∨ j = k + 2 := by
    have : ∀ u v : Fin 3, v = u ∨ v = u + 1 ∨ v = u + 2 := by decide
    exact fun j => this k j
  rw [Finset.sum_eq_single (k + 2)]
  · rw [cross_smul_right, hk2]
  · intro j _ hj
    rcases hfin j with rfl | rfl | rfl
    · rw [cross_smul_right, hk, mul_zero]
    · rw [cross_smul_right, hk1, mul_zero]
    · exact absurd rfl hj
  · intro h; exact absurd (Finset.mem_univ _) h
theorem Tri.leftDir_eq_or (T : Tri) (k : Fin 3) :
    T.leftDir k = T.pts (k + 1) - T.pts k ∨ T.leftDir k = -(T.pts (k + 1) - T.pts k) := by
  unfold Tri.leftDir; split
  · exact Or.inl rfl
  · right; abel
theorem Tri.det_ne_zero (T : Tri) : T.det ≠ 0 := by
  intro h
  have hall : ∀ w : Plane, cross (T.pts 1 - T.pts 0) w = 0 := by
    intro w
    have hid := T.coord_mul_det 0 (T.pts 0 + w)
    simp only [h, mul_zero, add_sub_cancel_left] at hid
    exact hid.symm
  have h0 : (T.pts 1 - T.pts 0) 0 = 0 := by
    have hw := hall (EuclideanSpace.single 1 (1 : ℝ))
    simpa [cross] using hw
  have h1 : (T.pts 1 - T.pts 0) 1 = 0 := by
    have hw := hall (EuclideanSpace.single 0 (1 : ℝ))
    simp [cross] at hw
    simp only [PiLp.sub_apply]
    linarith
  have hzero : T.pts 1 - T.pts 0 = 0 := by
    ext i; fin_cases i
    · simpa using h0
    · simpa using h1
  have hne : (0 : Fin 3) ≠ 1 := by decide
  exact hne (T.indep.injective (sub_eq_zero.mp hzero).symm)
theorem Tri.interior_left_of_leftDir (T : Tri) (k : Fin 3) {y : Plane}
    (hy : ∀ i, 0 < T.basis.coord i y) :
    0 < cross (T.leftDir k) (y - T.pts k) := by
  have hdet : T.det ≠ 0 := T.det_ne_zero
  have hid := T.coord_mul_det k y
  have hc : 0 < T.basis.coord (k + 2) y := hy _
  unfold Tri.leftDir
  split
  · rename_i hpos
    rw [← hid]; exact mul_pos hc hpos
  · rename_i hnpos
    have hneg : T.det < 0 := lt_of_le_of_ne (not_lt.mp hnpos) hdet
    have hflip : T.pts k - T.pts (k + 1) = -(T.pts (k + 1) - T.pts k) := (neg_sub _ _).symm
    rw [hflip, cross_neg_left, ← hid]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg hc hneg)
def Dir : Type := {v : Plane // ‖v‖ = 1}
def Dir.neg (d : Dir) : Dir := ⟨-d.1, by rw [norm_neg]; exact d.2⟩
theorem proportional_of_ker_le (f g : Plane →ₗ[ℝ] ℝ) (hf : f ≠ 0)
    (h : ∀ v, f v = 0 → g v = 0) : ∃ c : ℝ, ∀ w, g w = c * f w := by
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hf (LinearMap.ext fun w => by simpa using hcon w)
  refine ⟨g v / f v, fun w => ?_⟩
  have hker : f (w - (f w / f v) • v) = 0 := by
    simp [map_sub, map_smul, smul_eq_mul]
    field_simp
    ring
  have := h _ hker
  simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at this
  rw [this]
  field_simp
theorem Tri.mem_interior_of_cross_pos (T : Tri) {x : Plane} {m : Fin 3}
    (hm : T.basis.coord m x = 0) (hother : ∀ j, j ≠ m → 0 < T.basis.coord j x)
    {v : Plane} (hv : 0 < cross (T.leftDir (m + 1)) v) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → x + ε • v ∈ interior T.carrier := by
  have hidx : (m + 1) + 2 = m := by fin_cases m <;> rfl
  set w : Plane := T.pts ((m + 1) + 1) - T.pts (m + 1) with hw
  have hcoord : ∀ ε : ℝ, T.basis.coord m (x + ε • v) * T.det = ε * cross w v := by
    intro ε
    have h1 := T.coord_mul_det (m + 1) (x + ε • v)
    have h2 := T.coord_mul_det (m + 1) x
    rw [hidx] at h1 h2
    rw [hm, zero_mul] at h2
    have hsplit : x + ε • v - T.pts (m + 1) = (x - T.pts (m + 1)) + ε • v := by abel
    rw [hsplit, cross_add_right, cross_smul_right, ← hw, ← h2, zero_add] at h1
    exact h1
  have hvne : v ≠ 0 := by rintro rfl; simp at hv
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hvne
  have hmpos : ∀ ε : ℝ, 0 < ε → 0 < T.basis.coord m (x + ε • v) := by
    intro ε hε
    have hdet := T.det_ne_zero
    rcases lt_or_gt_of_ne hdet with hneg | hpos
    · have hlv : T.leftDir (m + 1) = -w := by
        unfold Tri.leftDir; rw [if_neg (not_lt.mpr hneg.le), hw]; abel
      rw [hlv, cross_neg_left] at hv
      have hcw : cross w v < 0 := by linarith
      have := hcoord ε
      nlinarith [mul_pos hε (neg_pos.mpr hcw)]
    · have hlv : T.leftDir (m + 1) = w := by
        unfold Tri.leftDir; rw [if_pos hpos, hw]
      rw [hlv] at hv
      have := hcoord ε
      nlinarith [mul_pos hε hv]
  have hopen : IsOpen {y : Plane | ∀ j, j ≠ m → 0 < T.basis.coord j y} := by
    have heq : {y : Plane | ∀ j, j ≠ m → 0 < T.basis.coord j y}
        = ⋂ j : Fin 3, {y : Plane | j ≠ m → 0 < T.basis.coord j y} := by
      ext y; simp [Set.mem_iInter]
    rw [heq]
    refine isOpen_iInter_of_finite fun j => ?_
    by_cases hj : j = m
    · have : {y : Plane | j ≠ m → 0 < T.basis.coord j y} = Set.univ := by ext y; simp [hj]
      rw [this]; exact isOpen_univ
    · have : {y : Plane | j ≠ m → 0 < T.basis.coord j y} = {y | 0 < T.basis.coord j y} := by
        ext y; simp [hj]
      rw [this]
      exact isOpen_lt continuous_const (AffineMap.continuous_of_finiteDimensional _)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x hother
  refine ⟨r / ‖v‖, div_pos hr hvpos, fun ε hε hlt => ?_⟩
  have hin : x + ε • v ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : x + ε • v - x = ε • v := by abel
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    calc ε * ‖v‖ < (r / ‖v‖) * ‖v‖ := by
          exact mul_lt_mul_of_pos_right hlt hvpos
      _ = r := div_mul_cancel₀ r (ne_of_gt hvpos)
  have hallpos : ∀ j, 0 < T.basis.coord j (x + ε • v) := by
    intro j
    by_cases hj : j = m
    · rw [hj]; exact hmpos ε hε
    · exact hball hin j hj
  obtain ⟨ρ, hρ, hρsub⟩ := T.ball_subset_of_pos hallpos
  exact mem_interior.mpr ⟨Metric.ball (x + ε • v) ρ, hρsub, Metric.isOpen_ball,
    Metric.mem_ball_self hρ⟩
theorem Dissection.cross_disjoint_of_onEdge {N : ℕ} (D : Dissection N)
    {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂) {x : Plane} {m₁ m₂ : Fin 3}
    (hm₁ : (D.tile i₁).basis.coord m₁ x = 0)
    (ho₁ : ∀ j, j ≠ m₁ → 0 < (D.tile i₁).basis.coord j x)
    (hm₂ : (D.tile i₂).basis.coord m₂ x = 0)
    (ho₂ : ∀ j, j ≠ m₂ → 0 < (D.tile i₂).basis.coord j x)
    (v : Plane) :
    ¬(0 < cross ((D.tile i₁).leftDir (m₁ + 1)) v
      ∧ 0 < cross ((D.tile i₂).leftDir (m₂ + 1)) v) := by
  rintro ⟨hv₁, hv₂⟩
  obtain ⟨ε₁, hε₁, h₁⟩ := (D.tile i₁).mem_interior_of_cross_pos hm₁ ho₁ hv₁
  obtain ⟨ε₂, hε₂, h₂⟩ := (D.tile i₂).mem_interior_of_cross_pos hm₂ ho₂ hv₂
  set ε := min ε₁ ε₂ / 2 with hεdef
  have hεpos : 0 < ε := by
    rw [hεdef]; exact half_pos (lt_min hε₁ hε₂)
  have hlt₁ : ε < ε₁ := by
    rw [hεdef]; have := min_le_left ε₁ ε₂; linarith
  have hlt₂ : ε < ε₂ := by
    rw [hεdef]; have := min_le_right ε₁ ε₂; linarith
  exact Set.disjoint_left.mp (D.interiors_disjoint hne)
    (h₁ ε hεpos hlt₁) (h₂ ε hεpos hlt₂)
noncomputable def crossL (u : Plane) : Plane →ₗ[ℝ] ℝ where
  toFun := cross u
  map_add' := cross_add_right u
  map_smul' := fun t v => cross_smul_right t u v
@[simp] theorem crossL_apply (u v : Plane) : crossL u v = cross u v := rfl
theorem Tri.coord_eq_zero_of_mem_edge (T : Tri) (k : Fin 3) {x : Plane} (hx : x ∈ T.edge k) :
    T.basis.coord (k + 2) x = 0 := by
  have hne1 : (k + 2) ≠ k := by fin_cases k <;> decide
  have hne2 : (k + 2) ≠ (k + 1) := by fin_cases k <;> decide
  have hconv : Convex ℝ ((T.basis.coord (k + 2)) ⁻¹' {(0 : ℝ)}) :=
    (convex_singleton (0 : ℝ)).affine_preimage _
  have hb : ∀ i : Fin 3, T.pts i = (T.basis : Fin 3 → Plane) i := fun _ => rfl
  refine hconv.segment_subset ?_ ?_ hx
  · simp only [Set.mem_preimage, Set.mem_singleton_iff, hb, AffineBasis.coord_apply]
    simp [hne1]
  · simp only [Set.mem_preimage, Set.mem_singleton_iff, hb, AffineBasis.coord_apply]
    simp [hne2]
theorem Tri.mem_edge_of_coord_zero (T : Tri) {m : Fin 3} {x : Plane}
    (hm : T.basis.coord m x = 0) (ho : ∀ j, j ≠ m → 0 < T.basis.coord j x) :
    x ∈ T.edge (m + 1) := by
  have hsum := T.basis.sum_coord_apply_eq_one x
  have hcomb := T.basis.linear_combination_coord_eq_self x
  have h1 : (m + 1) ≠ m := by fin_cases m <;> decide
  have h2 : (m + 2) ≠ m := by fin_cases m <;> decide
  refine ⟨T.basis.coord (m + 1) x, T.basis.coord (m + 1 + 1) x,
    (ho _ h1).le, ?_, ?_, ?_⟩
  · have : (m + 1 + 1) = m + 2 := by fin_cases m <;> rfl
    rw [this]; exact (ho _ h2).le
  · have hthree : ∀ c : Fin 3 → ℝ, ∑ i, c i = c m + c (m + 1) + c (m + 1 + 1) := by
      intro c; fin_cases m <;> simp [Fin.sum_univ_three] <;> ring
    rw [hthree] at hsum; rw [hm, zero_add] at hsum; exact hsum
  · have hthree : ∀ c : Fin 3 → Plane, ∑ i, c i = c m + c (m + 1) + c (m + 1 + 1) := by
      intro c; fin_cases m <;> simp [Fin.sum_univ_three] <;> abel
    rw [hthree] at hcomb
    have hb : ∀ i, T.basis i = T.pts i := fun _ => rfl
    simpa [hm, zero_smul, hb] using hcomb
end Erdos634.Geometry
end

section
namespace Erdos634.Geometry
open MeasureTheory Set
theorem cross_eq_zero_of_common_ker {n u v : Plane} (hn : n ≠ 0)
    (hu : cross n u = 0) (hv : cross n v = 0) : cross u v = 0 := by
  have hcomp : n 0 ≠ 0 ∨ n 1 ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hn (by ext i; fin_cases i <;> simp [hc.1, hc.2])
  simp only [cross] at hu hv ⊢
  rcases hcomp with h | h
  · have key : n 0 * (u 0 * v 1 - u 1 * v 0) = 0 := by
      linear_combination u 0 * hv - v 0 * hu
    rcases mul_eq_zero.mp key with h' | h'
    · exact absurd h' h
    · exact h'
  · have key : n 1 * (u 0 * v 1 - u 1 * v 0) = 0 := by
      linear_combination u 1 * hv - v 1 * hu
    rcases mul_eq_zero.mp key with h' | h'
    · exact absurd h' h
    · exact h'
theorem plane_decomp (y : Plane) :
    y = EuclideanSpace.single (0 : Fin 2) (y 0) + EuclideanSpace.single (1 : Fin 2) (y 1) := by
  ext i
  fin_cases i <;> simp
theorem single_eq_smul (i : Fin 2) (a : ℝ) :
    EuclideanSpace.single i a = a • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  by_cases h : j = i <;> simp [h]
noncomputable def rotVec (f : Plane →ₗ[ℝ] ℝ) : Plane :=
  EuclideanSpace.single (0 : Fin 2) (f (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
    + EuclideanSpace.single (1 : Fin 2) (-(f (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))))
theorem rotVec_spec (f : Plane →ₗ[ℝ] ℝ) (y : Plane) : f y = cross (rotVec f) y := by
  have h0 : EuclideanSpace.single (0 : Fin 2) (y 0)
      = y 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := single_eq_smul 0 (y 0)
  have h1 : EuclideanSpace.single (1 : Fin 2) (y 1)
      = y 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := single_eq_smul 1 (y 1)
  have hf : f y = y 0 * f (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      + y 1 * f (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
    conv_lhs => rw [plane_decomp y, h0, h1]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hcross : cross (rotVec f) y
      = f (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) * y 1
        + f (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) * y 0 := by
    simp only [cross, rotVec, PiLp.add_apply]
    simp
  rw [hf, hcross]; ring
theorem rotVec_ne_zero {f : Plane →ₗ[ℝ] ℝ} (hf : f ≠ 0) : rotVec f ≠ 0 := by
  intro h
  apply hf
  apply LinearMap.ext
  intro y
  rw [rotVec_spec f y, h]
  simp [cross]
theorem move_in_ball {x v : Plane} (hv : v ≠ 0) {r : ℝ} (hr : 0 < r) :
    x + (r / (2 * ‖v‖)) • v ∈ Metric.ball x r ∧ 0 < r / (2 * ‖v‖) := by
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have htpos : 0 < r / (2 * ‖v‖) := by positivity
  refine ⟨?_, htpos⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hxy : x + (r / (2 * ‖v‖)) • v - x = (r / (2 * ‖v‖)) • v := by abel
  rw [hxy, norm_smul, Real.norm_eq_abs, abs_of_pos htpos]
  have hval : r / (2 * ‖v‖) * ‖v‖ = r / 2 := by field_simp
  rw [hval]; linarith
theorem Tri.interior_coord_pos (T : Tri) {y : Plane} (hy : y ∈ interior T.carrier) :
    ∀ j, 0 < T.basis.coord j y := by
  intro j
  have hnn : 0 ≤ T.basis.coord j y := by
    have hmem := interior_subset hy
    rw [T.carrier_eq_nonneg_coord] at hmem
    exact hmem j
  rcases hnn.lt_or_eq with h | h
  · exact h
  · exfalso
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
    obtain ⟨w, hw⟩ : ∃ w, (T.basis.coord j).linear w ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact T.coord_linear_ne_zero j (LinearMap.ext fun w => by simpa using hc w)
    obtain ⟨v, hv⟩ : ∃ v, (T.basis.coord j).linear v < 0 := by
      rcases lt_or_gt_of_ne hw with h' | h'
      · exact ⟨w, h'⟩
      · exact ⟨-w, by rw [map_neg]; linarith⟩
    have hvne : v ≠ 0 := by
      rintro rfl
      rw [map_zero] at hv
      exact absurd hv (lt_irrefl 0)
    obtain ⟨hmem, htpos⟩ := move_in_ball (x := y) hvne hr
    have hin : y + (r / (2 * ‖v‖)) • v ∈ T.carrier := interior_subset (hball hmem)
    rw [T.carrier_eq_nonneg_coord] at hin
    have hcoord : T.basis.coord j (y + (r / (2 * ‖v‖)) • v)
        = (T.basis.coord j).linear ((r / (2 * ‖v‖)) • v) + T.basis.coord j y := by
      have h1 := (T.basis.coord j).map_vadd y ((r / (2 * ‖v‖)) • v)
      simp only [vadd_eq_add] at h1
      rw [add_comm ((r / (2 * ‖v‖)) • v) y] at h1
      exact h1
    have hneg : T.basis.coord j (y + (r / (2 * ‖v‖)) • v) < 0 := by
      rw [hcoord, map_smul, smul_eq_mul, h.symm, add_zero]
      exact mul_neg_of_pos_of_neg htpos hv
    exact absurd (hin j) (not_le.mpr hneg)
theorem Tri.interior_lt_of_le (T : Tri) (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0)
    (hle : ∀ y ∈ T.carrier, f y ≤ c) {y : Plane} (hy : y ∈ interior T.carrier) : f y < c := by
  rcases (hle y (interior_subset hy)).lt_or_eq with h | h
  · exact h
  · exfalso
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
    obtain ⟨w, hw⟩ : ∃ w, f w ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hf (LinearMap.ext fun z => by simpa using hc z)
    obtain ⟨v, hv⟩ : ∃ v, 0 < f v := by
      rcases lt_or_gt_of_ne hw with h' | h'
      · exact ⟨-w, by rw [map_neg]; linarith⟩
      · exact ⟨w, h'⟩
    have hvne : v ≠ 0 := by
      rintro rfl
      rw [map_zero] at hv
      exact absurd hv (lt_irrefl 0)
    obtain ⟨hmem, htpos⟩ := move_in_ball (x := y) hvne hr
    have hin : f (y + (r / (2 * ‖v‖)) • v) ≤ c := hle _ (interior_subset (hball hmem))
    rw [map_add, map_smul, smul_eq_mul, h] at hin
    nlinarith [mul_pos htpos hv]
theorem Tri.onEdge_param (T : Tri) {k : Fin 3} {x : Plane} (hx : x ∈ T.edge k)
    (h1 : x ≠ T.pts k) (h2 : x ≠ T.pts (k + 1)) :
    T.basis.coord (k + 2) x = 0 ∧ ∀ j, j ≠ k + 2 → 0 < T.basis.coord j x := by
  have hz := T.coord_eq_zero_of_mem_edge k hx
  rw [Tri.edge] at hx
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hx
  have hca : T.basis.coord k x = a := by
    rw [← hcomb, Convex.combo_affine_apply hab, smul_eq_mul, smul_eq_mul]
    have e1 : T.basis.coord k (T.pts k) = 1 := T.basis.coord_apply_eq k
    have e2 : T.basis.coord k (T.pts (k + 1)) = 0 :=
      T.basis.coord_apply_ne (by fin_cases k <;> decide)
    rw [e1, e2]; ring
  have hcb : T.basis.coord (k + 1) x = b := by
    rw [← hcomb, Convex.combo_affine_apply hab, smul_eq_mul, smul_eq_mul]
    have e1 : T.basis.coord (k + 1) (T.pts k) = 0 :=
      T.basis.coord_apply_ne (by fin_cases k <;> decide)
    have e2 : T.basis.coord (k + 1) (T.pts (k + 1)) = 1 := T.basis.coord_apply_eq (k + 1)
    rw [e1, e2]; ring
  have hapos : 0 < a := by
    rcases ha.lt_or_eq with h | h
    · exact h
    · exfalso
      apply h2
      have hb1 : b = 1 := by linarith
      rw [← hcomb, ← h, hb1]
      simp
  have hbpos : 0 < b := by
    rcases hb.lt_or_eq with h | h
    · exact h
    · exfalso
      apply h1
      have ha1 : a = 1 := by linarith
      rw [← hcomb, ← h, ha1]
      simp
  refine ⟨hz, fun j hj => ?_⟩
  have hcases : j = k ∨ j = k + 1 := by
    have hall : ∀ j k : Fin 3, j ≠ k + 2 → j = k ∨ j = k + 1 := by decide
    exact hall j k hj
  rcases hcases with rfl | rfl
  · rw [hca]; exact hapos
  · rw [hcb]; exact hbpos
theorem mem_ne_ends_of_avg {A B p q : Plane} (hpq : p ≠ q)
    (hp : p ∈ segment ℝ A B) (hq : q ∈ segment ℝ A B) :
    ((1:ℝ)/2) • p + ((1:ℝ)/2) • q ∈ segment ℝ A B
      ∧ ((1:ℝ)/2) • p + ((1:ℝ)/2) • q ≠ A ∧ ((1:ℝ)/2) • p + ((1:ℝ)/2) • q ≠ B := by
  have hmem : ((1:ℝ)/2) • p + ((1:ℝ)/2) • q ∈ segment ℝ A B :=
    (convex_segment A B) hp hq (by norm_num) (by norm_num) (by norm_num)
  have hAB : A ≠ B := by
    rintro rfl
    rw [segment_same] at hp hq
    rw [Set.mem_singleton_iff] at hp hq
    exact hpq (hp.trans hq.symm)
  rw [segment_eq_image' ℝ A B] at hp hq
  obtain ⟨s, hs, rfl⟩ := hp
  obtain ⟨t, ht, rfl⟩ := hq
  have hmid : ((1:ℝ)/2) • (A + s • (B - A)) + ((1:ℝ)/2) • (A + t • (B - A))
      = A + ((s + t)/2) • (B - A) := by module
  refine ⟨hmem, ?_, ?_⟩
  · intro hcon
    rw [hmid] at hcon
    have hkey : ((s + t)/2) • (B - A) = 0 := by
      have h1 := congrArg (fun y => y - A) hcon
      simpa using h1
    rcases smul_eq_zero.mp hkey with h | h
    · have hs0 : s = 0 := by
        have := hs.1; have := ht.1
        have h2 : s + t = 0 := by linarith
        linarith
      have ht0 : t = 0 := by
        have := hs.1
        have h2 : s + t = 0 := by linarith
        linarith
      exact hpq (by rw [hs0, ht0])
    · exact hAB (sub_eq_zero.mp h).symm
  · intro hcon
    rw [hmid] at hcon
    have hB : A + (1:ℝ) • (B - A) = B := by module
    rw [← hB] at hcon
    have h2 : ((s + t)/2) • (B - A) = (1:ℝ) • (B - A) := by
      have h1 := congrArg (fun y => y - A) hcon
      simpa using h1
    have h3 : ((s + t)/2 - 1) • (B - A) = 0 := by
      rw [sub_smul, h2, sub_self]
    rcases smul_eq_zero.mp h3 with h | h
    · have hs1 : s = 1 := by
        have := hs.2; have := ht.2
        have h4 : s + t = 2 := by linarith
        linarith
      have ht1 : t = 1 := by
        have := hs.2
        have h4 : s + t = 2 := by linarith
        linarith
      exact hpq (by rw [hs1, ht1])
    · exact hAB (sub_eq_zero.mp h).symm
theorem Tri.edge_endpoints_on_line (T : Tri) (f : Plane →ₗ[ℝ] ℝ) (c : ℝ)
    {x : Plane} {m : Fin 3}
    (hm : T.basis.coord m x = 0) (ho : ∀ j, j ≠ m → 0 < T.basis.coord j x)
    (hfx : f x = c) (hle1 : f (T.pts (m + 1)) ≤ c) (hle2 : f (T.pts (m + 2)) ≤ c) :
    f (T.pts (m + 1)) = c ∧ f (T.pts (m + 2)) = c := by
  have hxe := T.mem_edge_of_coord_zero hm ho
  have hidx : (m + 1) + 1 = m + 2 := by fin_cases m <;> rfl
  rw [Tri.edge, hidx] at hxe
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hxe
  have hfxc : a * f (T.pts (m + 1)) + b * f (T.pts (m + 2)) = c := by
    rw [← hfx, ← hcomb, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hca : T.basis.coord (m + 1) x = a := by
    rw [← hcomb, Convex.combo_affine_apply hab, smul_eq_mul, smul_eq_mul]
    have e1 : T.basis.coord (m + 1) (T.pts (m + 1)) = 1 := T.basis.coord_apply_eq (m + 1)
    have e2 : T.basis.coord (m + 1) (T.pts (m + 2)) = 0 :=
      T.basis.coord_apply_ne (by fin_cases m <;> decide)
    rw [e1, e2]; ring
  have hcb : T.basis.coord (m + 2) x = b := by
    rw [← hcomb, Convex.combo_affine_apply hab, smul_eq_mul, smul_eq_mul]
    have e1 : T.basis.coord (m + 2) (T.pts (m + 1)) = 0 :=
      T.basis.coord_apply_ne (by fin_cases m <;> decide)
    have e2 : T.basis.coord (m + 2) (T.pts (m + 2)) = 1 := T.basis.coord_apply_eq (m + 2)
    rw [e1, e2]; ring
  have hapos : 0 < a := by
    rw [← hca]; exact ho _ (by fin_cases m <;> decide)
  have hbpos : 0 < b := by
    rw [← hcb]; exact ho _ (by fin_cases m <;> decide)
  have habc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  constructor
  · by_contra hne
    have hlt : f (T.pts (m + 1)) < c := lt_of_le_of_ne hle1 hne
    have h1 : a * f (T.pts (m + 1)) < a * c := mul_lt_mul_of_pos_left hlt hapos
    have h2 : b * f (T.pts (m + 2)) ≤ b * c := mul_le_mul_of_nonneg_left hle2 hb
    linarith
  · by_contra hne
    have hlt : f (T.pts (m + 2)) < c := lt_of_le_of_ne hle2 hne
    have h1 : a * f (T.pts (m + 1)) ≤ a * c := mul_le_mul_of_nonneg_left hle1 ha
    have h2 : b * f (T.pts (m + 2)) < b * c := mul_lt_mul_of_pos_left hlt hbpos
    linarith
theorem Tri.edge_inward (T : Tri) (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0)
    (hle : ∀ y ∈ T.carrier, f y ≤ c) {x : Plane} {m : Fin 3}
    (hm : T.basis.coord m x = 0) (ho : ∀ j, j ≠ m → 0 < T.basis.coord j x)
    (hfx : f x = c) {v : Plane} (hv : f v < 0) :
    0 < cross (T.leftDir (m + 1)) v := by
  have hmem : ∀ i, T.pts i ∈ T.carrier := fun i => subset_convexHull ℝ _ ⟨i, rfl⟩
  obtain ⟨hP, hQ⟩ := T.edge_endpoints_on_line f c hm ho hfx
    (hle _ (hmem _)) (hle _ (hmem _))
  have hidx : (m + 1) + 1 = m + 2 := by fin_cases m <;> rfl
  have hfdir : f (T.leftDir (m + 1)) = 0 := by
    rcases T.leftDir_eq_or (m + 1) with h | h
    · rw [h, hidx, map_sub, hP, hQ, sub_self]
    · rw [h, hidx, map_neg, map_sub, hP, hQ, sub_self, neg_zero]
  have hker : ∀ w, f w = 0 → crossL (T.leftDir (m + 1)) w = 0 := by
    intro w hw
    have hn := rotVec_ne_zero hf
    have h1 : cross (rotVec f) (T.leftDir (m + 1)) = 0 := by
      rw [← rotVec_spec]; exact hfdir
    have h2 : cross (rotVec f) w = 0 := by rw [← rotVec_spec]; exact hw
    rw [crossL_apply]
    exact cross_eq_zero_of_common_ker hn h1 h2
  obtain ⟨c₀, hc₀⟩ := proportional_of_ker_le f (crossL (T.leftDir (m + 1))) hf hker
  obtain ⟨y₀, hy₀⟩ := T.interior_nonempty
  have hy₀pos := T.interior_coord_pos hy₀
  have hcpos : 0 < cross (T.leftDir (m + 1)) (y₀ - T.pts (m + 1)) :=
    T.interior_left_of_leftDir (m + 1) hy₀pos
  have hylt : f y₀ < c := T.interior_lt_of_le f c hf hle hy₀
  have hval : cross (T.leftDir (m + 1)) (y₀ - T.pts (m + 1)) = c₀ * (f y₀ - c) := by
    have h1 := hc₀ (y₀ - T.pts (m + 1))
    rw [crossL_apply] at h1
    rw [h1, map_sub, hP]
  have hc₀neg : c₀ < 0 := by
    by_contra hcon
    push_neg at hcon
    have h1 : 0 < c₀ * (f y₀ - c) := hval ▸ hcpos
    nlinarith
  have h2 := hc₀ v
  rw [crossL_apply] at h2
  rw [h2]
  exact mul_pos_of_neg_of_neg hc₀neg hv
theorem Dissection.no_second_tile_same_side {N : ℕ} (D : Dissection N)
    {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂) (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0)
    (hle₁ : ∀ y ∈ (D.tile i₁).carrier, f y ≤ c) (hle₂ : ∀ y ∈ (D.tile i₂).carrier, f y ≤ c)
    {x : Plane} (hfx : f x = c) {m₁ m₂ : Fin 3}
    (hm₁ : (D.tile i₁).basis.coord m₁ x = 0)
    (ho₁ : ∀ j, j ≠ m₁ → 0 < (D.tile i₁).basis.coord j x)
    (hm₂ : (D.tile i₂).basis.coord m₂ x = 0)
    (ho₂ : ∀ j, j ≠ m₂ → 0 < (D.tile i₂).basis.coord j x) : False := by
  obtain ⟨w, hw⟩ : ∃ w, f w ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hf (LinearMap.ext fun z => by simpa using hc z)
  obtain ⟨v, hv⟩ : ∃ v, f v < 0 := by
    rcases lt_or_gt_of_ne hw with h' | h'
    · exact ⟨w, h'⟩
    · exact ⟨-w, by rw [map_neg]; linarith⟩
  exact D.cross_disjoint_of_onEdge hne hm₁ ho₁ hm₂ ho₂ v
    ⟨(D.tile i₁).edge_inward f c hf hle₁ hm₁ ho₁ hfx hv,
     (D.tile i₂).edge_inward f c hf hle₂ hm₂ ho₂ hfx hv⟩
theorem Dissection.two_edge_data_clash {N : ℕ} (D : Dissection N)
    (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0) {j₁ j₂ : Fin N} {k₁ k₂ : Fin 3}
    (hne : (j₁, k₁) ≠ (j₂, k₂))
    (hle₁ : ∀ y ∈ (D.tile j₁).carrier, f y ≤ c) (hle₂ : ∀ y ∈ (D.tile j₂).carrier, f y ≤ c)
    {x : Plane} (hfx : f x = c)
    (hz₁ : (D.tile j₁).basis.coord (k₁ + 2) x = 0)
    (hp₁ : ∀ j, j ≠ k₁ + 2 → 0 < (D.tile j₁).basis.coord j x)
    (hz₂ : (D.tile j₂).basis.coord (k₂ + 2) x = 0)
    (hp₂ : ∀ j, j ≠ k₂ + 2 → 0 < (D.tile j₂).basis.coord j x) : False := by
  by_cases hsame : j₁ = j₂
  · subst hsame
    have hk : k₁ ≠ k₂ := fun h => hne (by rw [h])
    have hk2 : k₁ + 2 ≠ k₂ + 2 := fun h => hk (add_right_cancel h)
    exact absurd hz₁ (ne_of_gt (hp₂ _ hk2))
  · exact D.no_second_tile_same_side hsame f c hf hle₁ hle₂ hfx hz₁ hp₁ hz₂ hp₂
theorem Dissection.sameside_edges_subsingleton {N : ℕ} (D : Dissection N)
    (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0)
    {e₁ e₂ : Fin N × Fin 3} (hne : e₁ ≠ e₂)
    (hle₁ : ∀ y ∈ (D.tile e₁.1).carrier, f y ≤ c)
    (hle₂ : ∀ y ∈ (D.tile e₂.1).carrier, f y ≤ c)
    (hE₁ : ∀ y ∈ (D.tile e₁.1).edge e₁.2, f y = c)
    (hE₂ : ∀ y ∈ (D.tile e₂.1).edge e₂.2, f y = c) :
    ((D.tile e₁.1).edge e₁.2 ∩ (D.tile e₂.1).edge e₂.2).Subsingleton := by
  intro p hp q hq
  by_contra hpq
  obtain ⟨hm1, hn1A, hn1B⟩ := mem_ne_ends_of_avg hpq hp.1 hq.1
  obtain ⟨hm2, hn2A, hn2B⟩ := mem_ne_ends_of_avg hpq hp.2 hq.2
  obtain ⟨hz₁, hp₁⟩ := (D.tile e₁.1).onEdge_param hm1 hn1A hn1B
  obtain ⟨hz₂, hp₂⟩ := (D.tile e₂.1).onEdge_param hm2 hn2A hn2B
  have hne' : (e₁.1, e₁.2) ≠ (e₂.1, e₂.2) := by simpa using hne
  exact D.two_edge_data_clash f c hf hne' hle₁ hle₂ (hE₁ _ hm1) hz₁ hp₁ hz₂ hp₂
theorem sum_hausdorff_of_partition {ι : Type*} (part : Finset ι)
    (E : ι → Set Plane) (S : Set Plane) (F : Set Plane) (hF : F.Finite)
    (hmeas : ∀ e ∈ part, MeasurableSet (E e))
    (hdisj : ∀ e₁ ∈ part, ∀ e₂ ∈ part, e₁ ≠ e₂ → (E e₁ ∩ E e₂).Subsingleton)
    (hsub : ∀ e ∈ part, E e ⊆ S)
    (hcov : S \ F ⊆ ⋃ e ∈ part, E e) :
    ∑ e ∈ part, (MeasureTheory.Measure.hausdorffMeasure 1 : Measure Plane) (E e)
      = (MeasureTheory.Measure.hausdorffMeasure 1 : Measure Plane) S := by
  classical
  haveI : MeasureTheory.NullSingletonClass
      (MeasureTheory.Measure.hausdorffMeasure 1 : Measure Plane) :=
    MeasureTheory.Measure.nullSingletonClass_hausdorff Plane (by norm_num)
  set μ := (MeasureTheory.Measure.hausdorffMeasure 1 : Measure Plane) with hμ
  have hadd := MeasureTheory.measure_biUnion_finset₀ (μ := μ) (s := part) (f := E)
    (fun e₁ h₁ e₂ h₂ hne => ((hdisj e₁ h₁ e₂ h₂ hne).finite.measure_zero μ))
    (fun e he => (hmeas e he).nullMeasurableSet)
  have hle1 : μ (⋃ e ∈ part, E e) ≤ μ S := measure_mono (Set.iUnion₂_subset hsub)
  have hFnull : μ F = 0 := hF.measure_zero μ
  have hle2 : μ S ≤ μ (⋃ e ∈ part, E e) := by
    calc μ S ≤ μ ((⋃ e ∈ part, E e) ∪ F) := by
          refine measure_mono fun x hx => ?_
          by_cases hxF : x ∈ F
          · exact Or.inr hxF
          · exact Or.inl (hcov ⟨hx, hxF⟩)
      _ ≤ μ (⋃ e ∈ part, E e) + μ F := measure_union_le _ _
      _ = μ (⋃ e ∈ part, E e) := by rw [hFnull, add_zero]
  rw [← hadd]
  exact le_antisymm hle1 hle2
theorem Dissection.side_partition {N : ℕ} (D : Dissection N) (i : Fin 3) :
    ∃ part : Finset (Fin N × Fin 3),
      ((⋃ e ∈ part, (D.tile e.1).edge e.2)
          = segment ℝ (D.target.pts i) (D.target.pts (i + 1)))
      ∧ (∀ e₁ ∈ part, ∀ e₂ ∈ part, e₁ ≠ e₂ →
          ((D.tile e₁.1).edge e₁.2 ∩ (D.tile e₂.1).edge e₂.2).Subsingleton)
      ∧ ∑ e ∈ part, edist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1))
          = edist (D.target.pts i) (D.target.pts (i + 1)) := by
  classical
  obtain ⟨f, c, hf, hle, hi, hi1, hi2⟩ := exists_supporting D.target i
  obtain ⟨part, hpart⟩ := hasEdgeChains_edge D i
  have hS : {x ∈ D.target.carrier | f x = c}
      = segment ℝ (D.target.pts i) (D.target.pts (i + 1)) :=
    target_contact_side D.target f c hle hi hi1 hi2
  have hsub : ∀ e ∈ part, (D.tile e.1).edge e.2
      ⊆ segment ℝ (D.target.pts i) (D.target.pts (i + 1)) := by
    intro e he y hy
    rw [← hpart]
    exact Set.mem_iUnion₂.mpr ⟨e, he, hy⟩
  have hlineE : ∀ e ∈ part, ∀ y ∈ (D.tile e.1).edge e.2, f y = c := by
    intro e he y hy
    have h1 : y ∈ {x ∈ D.target.carrier | f x = c} := by
      rw [hS]; exact hsub e he hy
    exact h1.2
  have hleT : ∀ e : Fin N × Fin 3, ∀ y ∈ (D.tile e.1).carrier, f y ≤ c :=
    fun e y hy => hle y (tile_subset_target D e.1 hy)
  have hdisj : ∀ e₁ ∈ part, ∀ e₂ ∈ part, e₁ ≠ e₂ →
      ((D.tile e₁.1).edge e₁.2 ∩ (D.tile e₂.1).edge e₂.2).Subsingleton :=
    fun e₁ h₁ e₂ h₂ hne => D.sameside_edges_subsingleton f c hf hne
      (hleT e₁) (hleT e₂) (hlineE e₁ h₁) (hlineE e₂ h₂)
  refine ⟨part, hpart, hdisj, ?_⟩
  have hsum := sum_hausdorff_of_partition part (fun e => (D.tile e.1).edge e.2)
    (segment ℝ (D.target.pts i) (D.target.pts (i + 1))) ∅ Set.finite_empty
    (fun e _ => ((D.tile e.1).isClosed_edge e.2).measurableSet)
    hdisj hsub
    (by
      intro x hx
      rw [← hpart] at hx
      exact hx.1)
  calc ∑ e ∈ part, edist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1))
      = ∑ e ∈ part,
          (MeasureTheory.Measure.hausdorffMeasure 1 : Measure Plane)
            ((D.tile e.1).edge e.2) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        exact ((D.tile e.1).hausdorff_edge e.2).symm
    _ = (MeasureTheory.Measure.hausdorffMeasure 1 : Measure Plane)
          (segment ℝ (D.target.pts i) (D.target.pts (i + 1))) := hsum
    _ = edist (D.target.pts i) (D.target.pts (i + 1)) :=
        MeasureTheory.hausdorffMeasure_segment _ _
theorem Dissection.side_walk {N : ℕ} (D : Dissection N) (i : Fin 3) :
    ∃ part : Finset (Fin N × Fin 3),
      ((⋃ e ∈ part, (D.tile e.1).edge e.2)
          = segment ℝ (D.target.pts i) (D.target.pts (i + 1)))
      ∧ (∀ e₁ ∈ part, ∀ e₂ ∈ part, e₁ ≠ e₂ →
          ((D.tile e₁.1).edge e₁.2 ∩ (D.tile e₂.1).edge e₂.2).Subsingleton)
      ∧ ∑ e ∈ part, dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1))
          = dist (D.target.pts i) (D.target.pts (i + 1)) := by
  obtain ⟨part, hcov, hdisj, hsum⟩ := D.side_partition i
  refine ⟨part, hcov, hdisj, ?_⟩
  have h1 : ENNReal.ofReal
        (∑ e ∈ part, dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)))
      = ENNReal.ofReal (dist (D.target.pts i) (D.target.pts (i + 1))) := by
    calc ENNReal.ofReal
          (∑ e ∈ part, dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)))
        = ∑ e ∈ part,
            ENNReal.ofReal (dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1))) :=
          ENNReal.ofReal_sum_of_nonneg (fun e _ => dist_nonneg)
      _ = ∑ e ∈ part, edist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) :=
          Finset.sum_congr rfl fun e _ => (edist_dist _ _).symm
      _ = edist (D.target.pts i) (D.target.pts (i + 1)) := hsum
      _ = ENNReal.ofReal (dist (D.target.pts i) (D.target.pts (i + 1))) := edist_dist _ _
  exact (ENNReal.ofReal_eq_ofReal_iff
    (Finset.sum_nonneg fun e _ => dist_nonneg) dist_nonneg).mp h1
theorem sum_three_values {ι : Type*} (s : Finset ι) (len : ι → ℝ) (a b c : ℝ)
    (h : ∀ e ∈ s, len e = a ∨ len e = b ∨ len e = c) :
    ∃ P Q R : ℕ, ((P : ℝ) * a + (Q : ℝ) * b + (R : ℝ) * c = ∑ e ∈ s, len e)
      ∧ P + Q + R = s.card := by
  classical
  refine ⟨(s.filter fun e => len e = a).card,
          (s.filter fun e => ¬ len e = a ∧ len e = b).card,
          (s.filter fun e => ¬ len e = a ∧ ¬ len e = b).card, ?_, ?_⟩
  · have hsplit1 := Finset.sum_filter_add_sum_filter_not s (fun e => len e = a) len
    have hsplit2 := Finset.sum_filter_add_sum_filter_not
      (s.filter fun e => ¬ len e = a) (fun e => len e = b) len
    rw [Finset.filter_filter, Finset.filter_filter] at hsplit2
    have hA : ∑ e ∈ s.filter (fun e => len e = a), len e
        = ((s.filter fun e => len e = a).card : ℝ) * a := by
      rw [Finset.sum_congr rfl (fun e he => (Finset.mem_filter.mp he).2),
        Finset.sum_const, nsmul_eq_mul]
    have hB : ∑ e ∈ s.filter (fun e => ¬ len e = a ∧ len e = b), len e
        = ((s.filter fun e => ¬ len e = a ∧ len e = b).card : ℝ) * b := by
      rw [Finset.sum_congr rfl (fun e he => (Finset.mem_filter.mp he).2.2),
        Finset.sum_const, nsmul_eq_mul]
    have hC : ∑ e ∈ s.filter (fun e => ¬ len e = a ∧ ¬ len e = b), len e
        = ((s.filter fun e => ¬ len e = a ∧ ¬ len e = b).card : ℝ) * c := by
      rw [Finset.sum_congr rfl (fun e he => ?_), Finset.sum_const, nsmul_eq_mul]
      have hmem := Finset.mem_filter.mp he
      rcases h e hmem.1 with h' | h' | h'
      · exact absurd h' hmem.2.1
      · exact absurd h' hmem.2.2
      · exact h'
    rw [hA] at hsplit1
    rw [hB, hC] at hsplit2
    linarith [hsplit1, hsplit2]
  · have h1 := Finset.card_filter_add_card_filter_not
      (s := s) (p := fun e => len e = a)
    have h2 := Finset.card_filter_add_card_filter_not
      (s := s.filter fun e => ¬ len e = a) (p := fun e => len e = b)
    rw [Finset.filter_filter, Finset.filter_filter] at h2
    omega
theorem Dissection.side_walk_abc {N : ℕ} (D : Dissection N) (i : Fin 3) (a b c : ℝ)
    (habc : ∀ (j : Fin N) (k : Fin 3),
      dist ((D.tile j).pts k) ((D.tile j).pts (k + 1)) = a
      ∨ dist ((D.tile j).pts k) ((D.tile j).pts (k + 1)) = b
      ∨ dist ((D.tile j).pts k) ((D.tile j).pts (k + 1)) = c) :
    ∃ P Q R : ℕ, (P : ℝ) * a + (Q : ℝ) * b + (R : ℝ) * c
      = dist (D.target.pts i) (D.target.pts (i + 1)) ∧ P + Q + R ≤ 3 * N := by
  classical
  obtain ⟨part, -, -, hsum⟩ := D.side_walk i
  obtain ⟨P, Q, R, hPQR, hcard⟩ := sum_three_values part
    (fun e => dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1))) a b c
    (fun e _ => habc e.1 e.2)
  refine ⟨P, Q, R, by rw [hPQR, hsum], ?_⟩
  have hle : part.card ≤ Fintype.card (Fin N × Fin 3) := Finset.card_le_univ part
  simp only [Fintype.card_prod, Fintype.card_fin] at hle
  omega
end Erdos634.Geometry
end

section
namespace Erdos634.Geometry
def Tri.Congruent (T U : Tri) : Prop :=
  ∃ (f : Plane ≃ᵢ Plane) (σ : Equiv.Perm (Fin 3)), ∀ k, f (T.pts k) = U.pts (σ k)
theorem Tri.Congruent.symm {T U : Tri} (h : T.Congruent U) : U.Congruent T := by
  obtain ⟨f, σ, hf⟩ := h
  refine ⟨f.symm, σ.symm, fun k => ?_⟩
  have hk := hf (σ.symm k)
  rw [Equiv.apply_symm_apply] at hk
  rw [← hk, IsometryEquiv.symm_apply_apply]
theorem Tri.Congruent.dist_eq {T U : Tri} (h : T.Congruent U) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ i j, dist (T.pts i) (T.pts j) = dist (U.pts (σ i)) (U.pts (σ j)) := by
  obtain ⟨f, σ, hf⟩ := h
  exact ⟨σ, fun i j => by rw [← hf i, ← hf j, f.dist_eq]⟩
structure CongruentDissection (N : ℕ) extends Dissection N where
  model : Tri
  tiles_congruent : ∀ i, (tile i).Congruent model
end Erdos634.Geometry
end

section
namespace Erdos634.CongruentArea
open Erdos634.Geometry MeasureTheory
open scoped ENNReal
theorem measurePreserving_isometryEquiv (f : Plane ≃ᵢ Plane) :
    MeasurePreserving f volume volume := by
  have hdecomp : (f : Plane → Plane) = (fun y => y + f 0) ∘ (f.toRealLinearIsometryEquiv) := by
    funext x
    simp
  have hlin : MeasurePreserving (f.toRealLinearIsometryEquiv) volume volume :=
    LinearIsometryEquiv.measurePreserving _
  have htr : MeasurePreserving (fun y : Plane => y + f 0) volume volume :=
    measurePreserving_add_right volume (f 0)
  rw [show (f : Plane → Plane) = (fun y => y + f 0) ∘ (f.toRealLinearIsometryEquiv) from hdecomp]
  exact htr.comp hlin
theorem volume_image_isometryEquiv (f : Plane ≃ᵢ Plane) (s : Set Plane)
    (hs : NullMeasurableSet s volume) :
    volume (f '' s) = volume s := by
  have himg : f '' s = (f.symm) ⁻¹' s := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hy; exact ⟨f.symm y, hy, by simp⟩
  rw [himg]
  exact (measurePreserving_isometryEquiv f.symm).measure_preimage hs
theorem image_carrier_of_congruent {T U : Tri} {f : Plane ≃ᵢ Plane} {σ : Equiv.Perm (Fin 3)}
    (hf : ∀ k, f (T.pts k) = U.pts (σ k)) :
    f '' T.carrier = U.carrier := by
  have hpts : f '' (Set.range T.pts) = Set.range U.pts := by
    ext y
    constructor
    · rintro ⟨x, ⟨k, rfl⟩, rfl⟩
      exact ⟨σ k, (hf k).symm⟩
    · rintro ⟨j, rfl⟩
      refine ⟨T.pts (σ.symm j), ⟨σ.symm j, rfl⟩, ?_⟩
      rw [hf (σ.symm j), Equiv.apply_symm_apply]
  have haff : ⇑f.toRealAffineIsometryEquiv.toAffineMap = ⇑f := rfl
  rw [Erdos634.Geometry.Tri.carrier, Erdos634.Geometry.Tri.carrier, ← hpts, ← haff,
    AffineMap.image_convexHull]
theorem volume_congruent {T U : Tri} (h : T.Congruent U) :
    volume T.carrier = volume U.carrier := by
  obtain ⟨f, σ, hf⟩ := h
  rw [← image_carrier_of_congruent hf, volume_image_isometryEquiv f _ T.nullMeasurableSet]
theorem congruentDissection_volume_target {N : ℕ} (D : CongruentDissection N) :
    volume D.target.carrier = (N : ℝ≥0∞) * volume D.model.carrier :=
  D.toDissection.volume_target_of_congruent (volume D.model.carrier)
    (fun i => volume_congruent (D.tiles_congruent i))
end Erdos634.CongruentArea
end

section
namespace Erdos634.AreaDet
open Erdos634.Geometry MeasureTheory
noncomputable def pb : Module.Basis (Fin 2) ℝ Plane := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
noncomputable def edgeMap (T : Tri) : Plane →ₗ[ℝ] Plane :=
  pb.constr ℝ (fun i : Fin 2 => T.pts i.succ - T.pts 0)
noncomputable def detTri (T : Tri) : ℝ := LinearMap.det (edgeMap T)
noncomputable def stdCarrier : Set Plane :=
  convexHull ℝ (Set.range ![(0 : Plane), pb 0, pb 1])
noncomputable def placeMap (T : Tri) : Plane →ᵃ[ℝ] Plane :=
  (AffineEquiv.constVAdd ℝ Plane (T.pts 0)).toAffineMap.comp (edgeMap T).toAffineMap
theorem placeMap_apply (T : Tri) (x : Plane) : placeMap T x = T.pts 0 + edgeMap T x := by
  rfl
theorem edgeMap_basis (T : Tri) (i : Fin 2) : edgeMap T (pb i) = T.pts i.succ - T.pts 0 := by
  simp [edgeMap, Module.Basis.constr_basis]
theorem placeMap_range (T : Tri) :
    (placeMap T) '' (Set.range ![(0 : Plane), pb 0, pb 1]) = Set.range T.pts := by
  have htri : ∀ y : Fin 3, y = 0 ∨ y = 1 ∨ y = 2 := by decide
  have hv : ∀ i : Fin 3, placeMap T (![(0 : Plane), pb 0, pb 1] i) = T.pts i := by
    intro i
    rcases htri i with rfl | rfl | rfl
    · show placeMap T 0 = T.pts 0
      simp [placeMap_apply]
    · show placeMap T (pb 0) = T.pts 1
      rw [placeMap_apply, edgeMap_basis]
      show T.pts 0 + (T.pts 1 - T.pts 0) = T.pts 1
      abel
    · show placeMap T (pb 1) = T.pts 2
      rw [placeMap_apply, edgeMap_basis]
      show T.pts 0 + (T.pts 2 - T.pts 0) = T.pts 2
      abel
  rw [← Set.range_comp]
  exact congrArg Set.range (funext hv)
theorem placeMap_stdCarrier (T : Tri) : (placeMap T) '' stdCarrier = T.carrier := by
  rw [stdCarrier, AffineMap.image_convexHull, placeMap_range, Erdos634.Geometry.Tri.carrier]
theorem volume_eq_det_mul (T : Tri) :
    volume T.carrier = ENNReal.ofReal |detTri T| * volume stdCarrier := by
  rw [← placeMap_stdCarrier T]
  have hcomp : (placeMap T) '' stdCarrier
      = (fun h => T.pts 0 + h) '' (edgeMap T '' stdCarrier) := by
    rw [← Set.image_comp]
    exact congrArg (· '' stdCarrier) (funext fun x => placeMap_apply T x)
  have hpre : (fun h : Plane => T.pts 0 + h) '' (edgeMap T '' stdCarrier)
      = (fun h : Plane => (-T.pts 0) + h) ⁻¹' (edgeMap T '' stdCarrier) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hy; exact ⟨(-T.pts 0) + y, hy, by abel⟩
  rw [hcomp, hpre, measure_preimage_add, Measure.addHaar_image_linearMap]
  rfl
theorem pb_repr (v : Plane) (i : Fin 2) : pb.repr v i = v i := by
  simp [pb]
theorem detTri_eq (T : Tri) :
    detTri T = (T.pts 1 - T.pts 0) 0 * (T.pts 2 - T.pts 0) 1
             - (T.pts 2 - T.pts 0) 0 * (T.pts 1 - T.pts 0) 1 := by
  rw [detTri, ← LinearMap.det_toMatrix pb, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, edgeMap_basis, pb_repr]
end Erdos634.AreaDet
end

section
namespace Erdos634.SssCongruent
open Erdos634.Geometry RealInnerProductSpace
noncomputable def ev (T : Tri) : Fin 2 → Plane := ![T.pts 1 - T.pts 0, T.pts 2 - T.pts 0]
theorem ev_indep (T : Tri) : LinearIndependent ℝ (ev T) := by
  rw [ev, LinearIndependent.pair_iff]
  intro s t hst
  have haff := affineIndependent_iff.mp T.indep Finset.univ ![-s - t, s, t]
  have hw : ∑ i, (![-s - t, s, t] : Fin 3 → ℝ) i = 0 := by
    simp [Fin.sum_univ_three]; ring
  have hp : ∑ i, (![-s - t, s, t] : Fin 3 → ℝ) i • T.pts i = 0 := by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
    have h : s • (T.pts 1 - T.pts 0) + t • (T.pts 2 - T.pts 0) = 0 := hst
    rw [smul_sub, smul_sub] at h
    rw [sub_smul, neg_smul]
    linear_combination (norm := module) h
  have hz := haff hw hp
  have h1 := hz 1 (Finset.mem_univ _)
  have h2 := hz 2 (Finset.mem_univ _)
  simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons] at h1 h2
  exact ⟨h1, h2⟩
noncomputable def evBasis (T : Tri) : Module.Basis (Fin 2) ℝ Plane :=
  basisOfLinearIndependentOfCardEqFinrank (ev_indep T) (by simp)
@[simp] theorem evBasis_apply (T : Tri) (i : Fin 2) : evBasis T i = ev T i := by
  simp [evBasis, coe_basisOfLinearIndependentOfCardEqFinrank]
theorem inner_ev_eq {T U : Tri} (hd : ∀ i j, dist (T.pts i) (T.pts j) = dist (U.pts i) (U.pts j))
    (i j : Fin 2) : ⟪ev T i, ev T j⟫ = ⟪ev U i, ev U j⟫ := by
  have hnorm : ∀ (V : Tri) (a b : Fin 3), ‖V.pts a - V.pts b‖ = dist (V.pts a) (V.pts b) :=
    fun V a b => (dist_eq_norm _ _).symm
  have key : ∀ (V : Tri) (a b : Fin 2),
      ⟪ev V a, ev V b⟫
        = (dist (V.pts a.succ) (V.pts 0) ^ 2 + dist (V.pts b.succ) (V.pts 0) ^ 2
            - dist (V.pts a.succ) (V.pts b.succ) ^ 2) / 2 := by
    intro V a b
    have hsub : ev V a - ev V b = V.pts a.succ - V.pts b.succ := by
      fin_cases a <;> fin_cases b <;> simp [ev] <;> abel
    have hpol : ⟪ev V a, ev V b⟫ = (‖ev V a‖ ^ 2 + ‖ev V b‖ ^ 2 - ‖ev V a - ev V b‖ ^ 2) / 2 := by
      rw [@norm_sub_sq_real]; ring
    rw [hpol, hsub]
    have hea : ev V a = V.pts a.succ - V.pts 0 := by fin_cases a <;> simp [ev]
    have heb : ev V b = V.pts b.succ - V.pts 0 := by fin_cases b <;> simp [ev]
    rw [hea, heb, hnorm, hnorm, hnorm]
  rw [key T, key U, hd, hd, hd]
noncomputable def evMap (T U : Tri) : Plane →ₗ[ℝ] Plane := (evBasis T).constr ℝ (ev U)
theorem evMap_basis (T U : Tri) (i : Fin 2) : evMap T U (ev T i) = ev U i := by
  rw [evMap, ← evBasis_apply T i, Module.Basis.constr_basis]
theorem expand (T : Tri) (x : Plane) :
    x = (evBasis T).repr x 0 • ev T 0 + (evBasis T).repr x 1 • ev T 1 := by
  conv_lhs => rw [← (evBasis T).sum_repr x]
  rw [Fin.sum_univ_two, evBasis_apply, evBasis_apply]
theorem evMap_expand (T U : Tri) (x : Plane) :
    evMap T U x = (evBasis T).repr x 0 • ev U 0 + (evBasis T).repr x 1 • ev U 1 := by
  conv_lhs => rw [expand T x]
  rw [map_add, map_smul, map_smul, evMap_basis, evMap_basis]
theorem evMap_inner {T U : Tri} (hd : ∀ i j, dist (T.pts i) (T.pts j) = dist (U.pts i) (U.pts j))
    (x y : Plane) : ⟪evMap T U x, evMap T U y⟫ = ⟪x, y⟫ := by
  conv_lhs => rw [evMap_expand, evMap_expand]
  conv_rhs => rw [expand T x, expand T y]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    ← inner_ev_eq hd]
noncomputable def evEquiv (T U : Tri) : Plane ≃ₗ[ℝ] Plane :=
  (evBasis T).equiv (evBasis U) (Equiv.refl (Fin 2))
theorem evEquiv_eq (T U : Tri) (x : Plane) : evEquiv T U x = evMap T U x := by
  have hb : ∀ i, (evEquiv T U).toLinearMap (evBasis T i) = evMap T U (evBasis T i) := by
    intro i
    show evEquiv T U (evBasis T i) = evMap T U (evBasis T i)
    rw [evEquiv, Module.Basis.equiv_apply]
    simp only [Equiv.refl_apply, evBasis_apply, evMap_basis]
  exact congrFun (congrArg DFunLike.coe ((evBasis T).ext hb)) x
noncomputable def evIso {T U : Tri}
    (hd : ∀ i j, dist (T.pts i) (T.pts j) = dist (U.pts i) (U.pts j)) : Plane ≃ₗᵢ[ℝ] Plane :=
  (evEquiv T U).isometryOfInner (by
    intro x y
    rw [evEquiv_eq, evEquiv_eq]
    exact evMap_inner hd x y)
@[simp] theorem evIso_apply {T U : Tri}
    (hd : ∀ i j, dist (T.pts i) (T.pts j) = dist (U.pts i) (U.pts j)) (x : Plane) :
    evIso hd x = evMap T U x := by
  rw [evIso, LinearEquiv.coe_isometryOfInner, evEquiv_eq]
noncomputable def sssIso {T U : Tri}
    (hd : ∀ i j, dist (T.pts i) (T.pts j) = dist (U.pts i) (U.pts j)) : Plane ≃ᵢ Plane :=
  ((IsometryEquiv.addRight (-T.pts 0)).trans (evIso hd).toIsometryEquiv).trans
    (IsometryEquiv.addRight (U.pts 0))
theorem sssIso_apply {T U : Tri}
    (hd : ∀ i j, dist (T.pts i) (T.pts j) = dist (U.pts i) (U.pts j)) (x : Plane) :
    sssIso hd x = evMap T U (x + -T.pts 0) + U.pts 0 := by
  show evIso hd (x + -T.pts 0) + U.pts 0 = _
  rw [evIso_apply]
theorem congruent_of_dist {T U : Tri}
    (hd : ∀ i j, dist (T.pts i) (T.pts j) = dist (U.pts i) (U.pts j)) : T.Congruent U := by
  refine ⟨sssIso hd, Equiv.refl _, ?_⟩
  have htri : ∀ y : Fin 3, y = 0 ∨ y = 1 ∨ y = 2 := by decide
  intro k
  show sssIso hd (T.pts k) = U.pts k
  rcases htri k with rfl | rfl | rfl
  · rw [sssIso_apply]
    have h0 : T.pts 0 + -T.pts 0 = (0 : Plane) := by abel
    rw [h0, map_zero, zero_add]
  · rw [sssIso_apply]
    have h1 : T.pts 1 + -T.pts 0 = ev T 0 := by simp [ev]; abel
    rw [h1, evMap_basis]
    show U.pts 1 - U.pts 0 + U.pts 0 = U.pts 1
    abel
  · rw [sssIso_apply]
    have h2 : T.pts 2 + -T.pts 0 = ev T 1 := by simp [ev]; abel
    rw [h2, evMap_basis]
    show U.pts 2 - U.pts 0 + U.pts 0 = U.pts 2
    abel
end Erdos634.SssCongruent
end


section
namespace Erdos634.Geometry
noncomputable def Tri.angleAt (T : Tri) (k : Fin 3) : ℝ :=
  cornerAngle (T.pts (k + 1)) (T.pts k) (T.pts (k + 2))
noncomputable def Tri.oppLen (T : Tri) (k : Fin 3) : ℝ :=
  dist (T.pts (k + 1)) (T.pts (k + 2))
theorem Tri.oppLen_pos (T : Tri) (k : Fin 3) : 0 < T.oppLen k := by
  unfold Tri.oppLen
  apply dist_pos.mpr
  intro h
  have := T.indep.injective h
  revert this; fin_cases k <;> decide
end Erdos634.Geometry
end

/-! ## Bridge: cut data (Mathlib triangles) to a Bonfioli congruent dissection -/

namespace OMA.E634S

open Erdos634.Geometry

abbrev Tr := Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))

/-- The Bonfioli triangle with the same vertices as a Mathlib triangle. -/
def ofS (s : Tr) : Tri := ⟨s.points, s.independent⟩

theorem carrier_ofS (s : Tr) : (ofS s).carrier = s.closedInterior := by
  simp [Tri.carrier, ofS]

/-- The vertices of a triangle in the plane, as an affine basis. -/
noncomputable def basisOf (s : Tr) : AffineBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨s.points, s.independent,
    s.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)⟩

theorem basisOf_coe (s : Tr) : ⇑(basisOf s) = s.points := rfl

theorem interior_carrier_subset (s : Tr) : interior (ofS s).carrier ⊆ s.interior := by
  intro x hx
  have hx' : x ∈ interior (convexHull ℝ (Set.range (basisOf s))) := by
    rw [basisOf_coe]; exact hx
  rw [AffineBasis.interior_convexHull] at hx'
  have hpos : ∀ i, 0 < (basisOf s).coord i x := hx'
  have hsum : ∑ i, (basisOf s).coord i x = 1 := (basisOf s).sum_coord_apply_eq_one x
  have hx_eq : Finset.univ.affineCombination ℝ s.points (fun i => (basisOf s).coord i x) = x := by
    have := (basisOf s).affineCombination_coord_eq_self x
    rwa [basisOf_coe] at this
  rw [← hx_eq, Affine.Simplex.affineCombination_mem_interior_iff hsum]
  intro i
  refine ⟨hpos i, ?_⟩
  have h0 := hpos 0
  have h1 := hpos 1
  have h2 := hpos 2
  rw [Fin.sum_univ_three] at hsum
  fin_cases i <;> simp <;> linarith

theorem congruent_of_cong {s t : Tr} (h : Congruent s.points t.points) : (ofS s).Congruent (ofS t) := by
  apply Erdos634.SssCongruent.congruent_of_dist
  intro i j
  have := h i j
  simp only [edist_dist] at this
  exact (ENNReal.ofReal_eq_ofReal_iff dist_nonneg dist_nonneg).mp this

/-- The congruent dissection built from cut data, with model the tile t. -/
noncomputable def mk {p : ℕ} (T : Tr) (Ts : Fin p → Tr)
    (hc : ∀ i j, Congruent (Ts i).points (Ts j).points)
    (hd : Pairwise (fun i j => Disjoint (Ts i).interior (Ts j).interior))
    (hu : ⋃ i, (Ts i).closedInterior = T.closedInterior) (t : Fin p) : CongruentDissection p :=
  { target := ofS T
    tile := fun i => ofS (Ts i)
    covers := by simp only [carrier_ofS]; exact hu
    interiors_disjoint := fun i j hij =>
      (hd hij).mono (interior_carrier_subset _) (interior_carrier_subset _)
    model := ofS (Ts t)
    tiles_congruent := fun i => congruent_of_cong (hc i t) }

theorem target_angleAt {p : ℕ} (T : Tr) (Ts : Fin p → Tr)
    (hc : ∀ i j, Congruent (Ts i).points (Ts j).points)
    (hd : Pairwise (fun i j => Disjoint (Ts i).interior (Ts j).interior))
    (hu : ⋃ i, (Ts i).closedInterior = T.closedInterior) (t : Fin p) (k : Fin 3) :
    (mk T Ts hc hd hu t).target.angleAt k =
      EuclideanGeometry.angle (T.points (k + 1)) (T.points k) (T.points (k + 2)) := rfl

theorem model_angleAt {p : ℕ} (T : Tr) (Ts : Fin p → Tr)
    (hc : ∀ i j, Congruent (Ts i).points (Ts j).points)
    (hd : Pairwise (fun i j => Disjoint (Ts i).interior (Ts j).interior))
    (hu : ⋃ i, (Ts i).closedInterior = T.closedInterior) (t : Fin p) (k : Fin 3) :
    (mk T Ts hc hd hu t).model.angleAt k =
      EuclideanGeometry.angle ((Ts t).points (k + 1)) ((Ts t).points k) ((Ts t).points (k + 2)) := rfl

end OMA.E634S


namespace OMA.E634Group1H2

open Erdos634.Geometry

private lemma abs_det_eq_k (T : Tri) (k : Fin 3) :
    |T.det| = T.oppLen (k + 1) * T.oppLen (k + 2) * Real.sin (T.angleAt k) := by
  have hang : T.angleAt k =
      InnerProductGeometry.angle (T.pts (k + 1) - T.pts k) (T.pts (k + 2) - T.pts k) := rfl
  have hk1 : k + 1 + 1 = k + 2 := by fin_cases k <;> rfl
  have hk2 : k + 1 + 2 = k := by fin_cases k <;> rfl
  have hk3 : k + 2 + 1 = k := by fin_cases k <;> rfl
  have hk4 : k + 2 + 2 = k + 1 := by fin_cases k <;> rfl
  have h1 : T.oppLen (k + 1) = ‖T.pts (k + 2) - T.pts k‖ := by
    unfold Tri.oppLen; rw [hk1, hk2, dist_eq_norm]
  have h2 : T.oppLen (k + 2) = ‖T.pts (k + 1) - T.pts k‖ := by
    unfold Tri.oppLen; rw [hk3, hk4, dist_comm, dist_eq_norm]
  have hsin := InnerProductGeometry.sin_angle_mul_norm_mul_norm
    (T.pts (k + 1) - T.pts k) (T.pts (k + 2) - T.pts k)
  have hdet : T.det = cross (T.pts (k + 1) - T.pts k) (T.pts (k + 2) - T.pts k) := (T.det_cyclic k).symm
  have hid : inner ℝ (T.pts (k + 1) - T.pts k) (T.pts (k + 1) - T.pts k)
        * inner ℝ (T.pts (k + 2) - T.pts k) (T.pts (k + 2) - T.pts k)
      - inner ℝ (T.pts (k + 1) - T.pts k) (T.pts (k + 2) - T.pts k)
        * inner ℝ (T.pts (k + 1) - T.pts k) (T.pts (k + 2) - T.pts k) = T.det ^ 2 := by
    rw [hdet]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, cross]
    ring
  rw [← Real.sqrt_sq_eq_abs, ← hid, ← hsin, hang, h1, h2]
  ring

private lemma sin_angleAt_pos (T : Tri) (k : Fin 3) : 0 < Real.sin (T.angleAt k) := by
  have hd : 0 < |T.det| := abs_pos.mpr T.det_ne_zero
  rw [abs_det_eq_k T k] at hd
  have h1 := T.oppLen_pos (k + 1)
  have h2 := T.oppLen_pos (k + 2)
  nlinarith [mul_pos h1 h2]

private lemma angleAt_pos (T : Tri) (k : Fin 3) : 0 < T.angleAt k := by
  have hnn : 0 ≤ T.angleAt k := InnerProductGeometry.angle_nonneg _ _
  have hsp := sin_angleAt_pos T k
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · rw [← h0, Real.sin_zero] at hsp; linarith
  · exact hpos

private lemma lawSin (T : Tri) (i j : Fin 3) :
    Real.sin (T.angleAt i) * T.oppLen j = Real.sin (T.angleAt j) * T.oppLen i := by
  have hprod : ∀ k : Fin 3,
      T.oppLen k * |T.det| = (T.oppLen 0 * T.oppLen 1 * T.oppLen 2) * Real.sin (T.angleAt k) := by
    intro k
    rw [abs_det_eq_k T k]
    fin_cases k <;> simp [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
      show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] <;> ring
  have hP : 0 < T.oppLen 0 * T.oppLen 1 * T.oppLen 2 :=
    mul_pos (mul_pos (T.oppLen_pos 0) (T.oppLen_pos 1)) (T.oppLen_pos 2)
  have hd : 0 < |T.det| := abs_pos.mpr T.det_ne_zero
  have hi := hprod i
  have hj := hprod j
  have h1 : (T.oppLen 0 * T.oppLen 1 * T.oppLen 2) *
      (Real.sin (T.angleAt i) * T.oppLen j - Real.sin (T.angleAt j) * T.oppLen i) = 0 := by
    calc _ = ((T.oppLen 0 * T.oppLen 1 * T.oppLen 2) * Real.sin (T.angleAt i)) * T.oppLen j -
             ((T.oppLen 0 * T.oppLen 1 * T.oppLen 2) * Real.sin (T.angleAt j)) * T.oppLen i := by ring
      _ = (T.oppLen i * |T.det|) * T.oppLen j - (T.oppLen j * |T.det|) * T.oppLen i := by rw [← hi, ← hj]
      _ = 0 := by ring
  linarith [(mul_eq_zero.mp h1).resolve_left hP.ne']

private lemma abs_det_target {N : ℕ} (D : CongruentDissection N) :
    |D.target.det| = (N : ℝ) * |D.model.det| := by
  have hdt : ∀ T : Tri, Erdos634.AreaDet.detTri T = T.det := fun T => by
    rw [Erdos634.AreaDet.detTri_eq]; unfold Tri.det; ring
  have hv := Erdos634.CongruentArea.congruentDissection_volume_target D
  rw [Erdos634.AreaDet.volume_eq_det_mul, Erdos634.AreaDet.volume_eq_det_mul, hdt, hdt] at hv
  set S := MeasureTheory.volume Erdos634.AreaDet.stdCarrier
  have hB : ENNReal.ofReal |D.model.det| ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact abs_pos.mpr D.model.det_ne_zero
  have hS0 : S ≠ 0 := by
    have hp := D.model.volume_pos
    rw [Erdos634.AreaDet.volume_eq_det_mul, hdt] at hp
    change 0 < ENNReal.ofReal |D.model.det| * S at hp
    intro h; rw [h, mul_zero] at hp; exact lt_irrefl _ hp
  have hST : S ≠ ⊤ := by
    have hf := D.model.volume_ne_top
    rw [Erdos634.AreaDet.volume_eq_det_mul, hdt] at hf
    change ENNReal.ofReal |D.model.det| * S ≠ ⊤ at hf
    intro h; apply hf; rw [h]; exact ENNReal.mul_top hB
  have hpos : 0 < S.toReal := ENNReal.toReal_pos hS0 hST
  have hr := congrArg ENNReal.toReal hv
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_natCast] at hr
  have : (|D.target.det| - (N : ℝ) * |D.model.det|) * S.toReal = 0 := by linear_combination hr
  have := (mul_eq_zero.mp this).resolve_right hpos.ne'
  linarith

private lemma trig_3a2b {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (h32 : 3 * α + 2 * β = Real.pi) :
    let s := 2 * Real.sin (α / 2)
    let c0 := Real.cos (α / 2)
    0 < s ∧ s < 1 ∧ 0 < c0 ∧
    Real.sin (2 * α + β) = c0 ∧
    Real.sin (α + β) = c0 ∧
    Real.sin α = s * c0 ∧
    Real.sin β = (1 - s ^ 2) * c0 ∧
    Real.sin (2 * α) = s * (2 - s ^ 2) * c0 ∧
    Real.sin (2 * β) = s * (1 - s ^ 2) * (3 - s ^ 2) * c0 := by
  intro s c0
  have hpi := Real.pi_pos
  have ha_lt : α / 2 < Real.pi / 6 := by linarith
  have hs_pos : 0 < s := by
    dsimp [s]
    have : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    linarith
  have hs_lt : s < 1 := by
    dsimp [s]
    have hlt : Real.sin (α / 2) < Real.sin (Real.pi / 6) :=
      Real.strictMonoOn_sin
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ha_lt
    rw [Real.sin_pi_div_six] at hlt
    linarith
  have hc0_pos : 0 < c0 := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin_ab : Real.sin (α + β) = c0 := by
    rw [show α + β = Real.pi / 2 - α / 2 by linarith, Real.sin_pi_div_two_sub]
  have hsin_2ab : Real.sin (2 * α + β) = c0 := by
    rw [show 2 * α + β = Real.pi - (α + β) by linarith, Real.sin_pi_sub, hsin_ab]
  have hsin_a : Real.sin α = s * c0 := by
    rw [show α = 2 * (α / 2) by ring, Real.sin_two_mul]
  have hsc : Real.sin (α / 2) ^ 2 + Real.cos (α / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (α / 2)
  have hsin_b : Real.sin β = (1 - s ^ 2) * c0 := by
    rw [show β = Real.pi / 2 - 3 * (α / 2) by linarith, Real.sin_pi_div_two_sub, Real.cos_three_mul]
    dsimp [s, c0]
    linear_combination 4 * Real.cos (α / 2) * hsc
  have hcos_a : Real.cos α = 1 - s ^ 2 / 2 := by
    rw [show α = 2 * (α / 2) by ring, Real.cos_two_mul']
    dsimp [s]
    linear_combination hsc
  have hsin_2a : Real.sin (2 * α) = s * (2 - s ^ 2) * c0 := by
    rw [Real.sin_two_mul, hsin_a, hcos_a]; ring
  have hcos_b : Real.cos β = (s / 2) * (3 - s ^ 2) := by
    rw [show β = Real.pi / 2 - 3 * (α / 2) by linarith, Real.cos_pi_div_two_sub, Real.sin_three_mul]
    dsimp [s]; ring
  have hsin_2b : Real.sin (2 * β) = s * (1 - s ^ 2) * (3 - s ^ 2) * c0 := by
    rw [Real.sin_two_mul, hsin_b, hcos_b]; ring
  exact ⟨hs_pos, hs_lt, hc0_pos, hsin_2ab, hsin_ab, hsin_a, hsin_b, hsin_2a, hsin_2b⟩

private lemma isCoprime_k_sub_sq {m k : ℕ} (hcop : Nat.Coprime m k) (c : ℤ) :
    IsCoprime (k : ℤ) (c * (k : ℤ) ^ 2 - (m : ℤ) ^ 2) := by
  have hkm : IsCoprime (k : ℤ) (m : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop.symm
  obtain ⟨u, v, huv⟩ := (hkm.pow_right (n := 2)).neg_right
  exact ⟨u - v * c * k, v, by linear_combination huv⟩

private lemma fin3_others (σ : Equiv.Perm (Fin 3)) (k : Fin 3) :
    (σ (k + 1) = σ k + 1 ∧ σ (k + 2) = σ k + 2) ∨
    (σ (k + 1) = σ k + 2 ∧ σ (k + 2) = σ k + 1) := by
  have h1 : σ (k + 1) ≠ σ k := σ.injective.ne (by fin_cases k <;> decide)
  have h2 : σ (k + 2) ≠ σ k := σ.injective.ne (by fin_cases k <;> decide)
  have h3 : σ (k + 1) ≠ σ (k + 2) := σ.injective.ne (by fin_cases k <;> decide)
  generalize σ k = x at h1 h2
  generalize σ (k + 1) = y at h1 h3
  generalize σ (k + 2) = z at h2 h3
  fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all

private def relabelTr (T : OMA.E634S.Tr) (σ : Equiv.Perm (Fin 3)) : OMA.E634S.Tr :=
  ⟨T.points ∘ σ, T.independent.comp_embedding σ.toEmbedding⟩

private lemma relabelTr_closedInterior (T : OMA.E634S.Tr) (σ : Equiv.Perm (Fin 3)) :
    (relabelTr T σ).closedInterior = T.closedInterior := by
  rw [← OMA.E634S.carrier_ofS, ← OMA.E634S.carrier_ofS]
  show convexHull ℝ (Set.range (T.points ∘ σ)) = convexHull ℝ (Set.range T.points)
  rw [σ.surjective.range_comp]

private lemma relabelTr_angle (T : OMA.E634S.Tr) (σ : Equiv.Perm (Fin 3)) (k : Fin 3) :
    EuclideanGeometry.angle ((relabelTr T σ).points (k + 1)) ((relabelTr T σ).points k)
      ((relabelTr T σ).points (k + 2)) =
    EuclideanGeometry.angle (T.points (σ k + 1)) (T.points (σ k)) (T.points (σ k + 2)) := by
  show EuclideanGeometry.angle (T.points (σ (k + 1))) (T.points (σ k)) (T.points (σ (k + 2))) = _
  rcases fin3_others σ k with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, EuclideanGeometry.angle_comm]

private lemma relabelTr_oppLen (T : OMA.E634S.Tr) (σ : Equiv.Perm (Fin 3)) (k : Fin 3) :
    (OMA.E634S.ofS (relabelTr T σ)).oppLen k = (OMA.E634S.ofS T).oppLen (σ k) := by
  show dist (T.points (σ (k + 1))) (T.points (σ (k + 2))) =
    dist (T.points (σ k + 1)) (T.points (σ k + 2))
  rcases fin3_others σ k with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, dist_comm]

private lemma relabelTr_abs_det (T : OMA.E634S.Tr) (σ : Equiv.Perm (Fin 3)) :
    |(OMA.E634S.ofS (relabelTr T σ)).det| = |(OMA.E634S.ofS T).det| := by
  rw [abs_det_eq_k _ 0, abs_det_eq_k (OMA.E634S.ofS T) (σ 0)]
  have ha : (OMA.E634S.ofS (relabelTr T σ)).angleAt 0 = (OMA.E634S.ofS T).angleAt (σ 0) :=
    relabelTr_angle T σ 0
  have h1 := relabelTr_oppLen T σ 1
  have h2 := relabelTr_oppLen T σ 2
  rw [ha, show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl, h1, h2]
  rcases fin3_others σ 0 with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [show (0 : Fin 3) + 1 = 1 from rfl] at e1
    rw [show (0 : Fin 3) + 2 = 2 from rfl] at e2
    rw [e1, e2]
  · rw [show (0 : Fin 3) + 1 = 1 from rfl] at e1
    rw [show (0 : Fin 3) + 2 = 2 from rfl] at e2
    rw [e1, e2]; ring

private noncomputable def scaleAff {κ : ℝ} (hκ : 0 < κ) : Plane ≃ᵃ[ℝ] Plane :=
  (LinearEquiv.ofLinear
    (κ • (LinearMap.id : Plane →ₗ[ℝ] Plane))
    (κ⁻¹ • (LinearMap.id : Plane →ₗ[ℝ] Plane))
    (by ext x; simp [smul_smul, hκ.ne'])
    (by ext x; simp [smul_smul, hκ.ne'])).toAffineEquiv

private noncomputable def scaleTr (T : OMA.E634S.Tr) {κ : ℝ} (hκ : 0 < κ) : OMA.E634S.Tr :=
  ⟨fun i => κ • T.points i, by
    exact T.independent.map' (scaleAff hκ).toAffineMap (scaleAff hκ).injective⟩

private lemma scaleTr_closedInterior (T : OMA.E634S.Tr) {κ : ℝ} (hκ : 0 < κ) :
    (scaleTr T hκ).closedInterior = (fun x : Plane => κ • x) '' T.closedInterior := by
  rw [← OMA.E634S.carrier_ofS, ← OMA.E634S.carrier_ofS]
  show convexHull ℝ (Set.range (fun i => (scaleAff hκ).toAffineMap (T.points i))) =
    (⇑(scaleAff hκ).toAffineMap) '' convexHull ℝ (Set.range T.points)
  rw [AffineMap.image_convexHull, ← Set.range_comp]
  rfl

private lemma scaleTr_angle (T : OMA.E634S.Tr) {κ : ℝ} (hκ : 0 < κ) (k : Fin 3) :
    EuclideanGeometry.angle ((scaleTr T hκ).points (k + 1)) ((scaleTr T hκ).points k)
      ((scaleTr T hκ).points (k + 2)) =
    EuclideanGeometry.angle (T.points (k + 1)) (T.points k) (T.points (k + 2)) := by
  show InnerProductGeometry.angle (κ • T.points (k + 1) - κ • T.points k)
    (κ • T.points (k + 2) - κ • T.points k) =
    InnerProductGeometry.angle (T.points (k + 1) - T.points k) (T.points (k + 2) - T.points k)
  rw [← smul_sub, ← smul_sub,
    InnerProductGeometry.angle_smul_left_of_pos _ _ hκ,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hκ]

private lemma scaleTr_dist (T : OMA.E634S.Tr) {κ : ℝ} (hκ : 0 < κ) (k : Fin 3) :
    dist ((scaleTr T hκ).points (k + 1)) ((scaleTr T hκ).points (k + 2)) =
    κ * dist (T.points (k + 1)) (T.points (k + 2)) := by
  show dist (κ • T.points (k + 1)) (κ • T.points (k + 2)) = _
  rw [dist_smul₀, Real.norm_of_nonneg hκ.le]

private noncomputable def scaleIso (f : Plane ≃ᵢ Plane) {κ : ℝ} (hκ : 0 < κ) : Plane ≃ᵢ Plane where
  toFun x := κ • f (κ⁻¹ • x)
  invFun y := κ • f.symm (κ⁻¹ • y)
  left_inv x := by simp [smul_smul, hκ.ne']
  right_inv y := by simp [smul_smul, hκ.ne']
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    simp only [dist_smul₀, Real.norm_of_nonneg hκ.le, f.dist_eq,
      Real.norm_of_nonneg (inv_nonneg.mpr hκ.le)]
    field_simp [hκ.ne']

private lemma side_opp_integrality {p : ℕ} (D : CongruentDissection p) {a b c τ : ℝ}
    {m k : ℕ} (ha : a = τ * ((m : ℝ) * k)) (hb : b = τ * ((k : ℝ) ^ 2 - (m : ℝ) ^ 2))
    (hc : c = τ * (k : ℝ) ^ 2)
    (hmodel : ∀ j : Fin 3, D.model.oppLen j = a ∨ D.model.oppLen j = b ∨ D.model.oppLen j = c)
    (j : Fin 3) :
    ∃ z : ℤ, D.target.oppLen j = τ * (z : ℝ) := by
  have habc : ∀ (i : Fin p) (u : Fin 3),
      dist ((D.tile i).pts u) ((D.tile i).pts (u + 1)) = a ∨
      dist ((D.tile i).pts u) ((D.tile i).pts (u + 1)) = b ∨
      dist ((D.tile i).pts u) ((D.tile i).pts (u + 1)) = c := by
    intro i u
    obtain ⟨σ, hdist⟩ := (D.tiles_congruent i).dist_eq
    have hne : σ u ≠ σ (u + 1) := σ.injective.ne (by fin_cases u <;> decide)
    have hpair : ∃ r : Fin 3, dist (D.model.pts (σ u)) (D.model.pts (σ (u + 1))) = D.model.oppLen r := by
      generalize σ u = x at hne
      generalize σ (u + 1) = y at hne
      fin_cases x <;> fin_cases y <;> simp_all
      · exact ⟨2, rfl⟩
      · exact ⟨1, dist_comm _ _⟩
      · exact ⟨2, dist_comm _ _⟩
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨0, dist_comm _ _⟩
    obtain ⟨r, hr⟩ := hpair
    rw [hdist u (u + 1), hr]
    exact hmodel r
  obtain ⟨P, Q, R, hPQR, _⟩ := D.toDissection.side_walk_abc (j + 1) a b c habc
  have hopp : D.target.oppLen j = dist (D.target.pts (j + 1)) (D.target.pts ((j + 1) + 1)) := by
    unfold Tri.oppLen
    rw [show (j + 1) + 1 = j + 2 by fin_cases j <;> rfl]
  refine ⟨(P : ℤ) * (m : ℤ) * (k : ℤ) + (Q : ℤ) * ((k : ℤ) ^ 2 - (m : ℤ) ^ 2) + (R : ℤ) * (k : ℤ) ^ 2, ?_⟩
  rw [hopp, ← hPQR, ha, hb, hc]
  push_cast; ring

end OMA.E634Group1H2

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_erdos_634_R1_H4_R1_H3_R1.H2 := by
  intro hH1 p hp hp3 T Ts hc hd hu t A B hA hB hns α β hirr h32 hBσ hAσ
  let D := OMA.E634S.mk T Ts hc hd hu t
  have hAD : ∀ k, D.target.angleAt k = A k := fun k =>
    (OMA.E634S.target_angleAt T Ts hc hd hu t k).trans (hA k).symm
  have hBD : ∀ k, D.model.angleAt k = B k := fun k =>
    (OMA.E634S.model_angleAt T Ts hc hd hu t k).trans (hB k).symm
  obtain ⟨σB, hBvec⟩ := hBσ
  have hB0 : B (σB 0) = α := by simpa using congrFun hBvec 0
  have hB1 : B (σB 1) = β := by simpa using congrFun hBvec 1
  have hB2 : B (σB 2) = 2 * α + β := by simpa using congrFun hBvec 2
  let L : Fin 3 → ℝ := fun k => dist ((Ts t).points (k + 1)) ((Ts t).points (k + 2))
  set a : ℝ := L (σB 0)
  set b : ℝ := L (σB 1)
  set c : ℝ := L (σB 2)
  have hLvec : L ∘ σB = ![a, b, c] := by
    funext k; fin_cases k <;> rfl
  have hD_tiles : ∀ i, ∃ (f : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))
      (σ : Equiv.Perm (Fin 3)), ∀ k, f ((Ts i).points k) = (Ts t).points (σ k) :=
    fun i => D.tiles_congruent i
  have hD_disj : Pairwise (fun i j => Disjoint (interior (Ts i).closedInterior) (interior (Ts j).closedInterior)) := by
    simpa only [D, OMA.E634S.mk, OMA.E634S.carrier_ofS] using D.interiors_disjoint
  have hα_pos : 0 < α := by rw [← hB0, ← hBD]; exact OMA.E634Group1H2.angleAt_pos D.model (σB 0)
  have hβ_pos : 0 < β := by rw [← hB1, ← hBD]; exact OMA.E634Group1H2.angleAt_pos D.model (σB 1)
  have ha_pos : 0 < a := D.model.oppLen_pos (σB 0)
  have hb_pos : 0 < b := D.model.oppLen_pos (σB 1)
  have hc_pos : 0 < c := D.model.oppLen_pos (σB 2)
  -- First part of H1: tile is rational.
  have hH1_orig := hH1 p T (Ts t) Ts hD_tiles hD_disj hu A B L hA hB (fun _ => rfl)
    α β (2 * α + β) a b c hirr h32 ⟨σB, hBvec, hLvec⟩
  obtain ⟨⟨qa, hqa⟩, -, -⟩ := hH1_orig.1 hns
  -- Trigonometric formulas for the tile.
  set s : ℝ := 2 * Real.sin (α / 2)
  set c0 : ℝ := Real.cos (α / 2)
  obtain ⟨hs_pos, hs_lt, hc0_pos, hsin_2ab, hsin_ab, hsin_a, hsin_b, hsin_2a, hsin_2b⟩ :=
    OMA.E634Group1H2.trig_3a2b hα_pos hβ_pos h32
  have ha_eq : a = s * c := by
    have hl := OMA.E634Group1H2.lawSin D.model (σB 0) (σB 2)
    rw [hBD, hBD, hB0, hB2, hsin_a, hsin_2ab] at hl
    change s * c0 * c = c0 * a at hl
    have : c0 * (a - s * c) = 0 := by linarith
    linarith [(mul_eq_zero.mp this).resolve_left hc0_pos.ne']
  have hb_eq : b = (1 - s ^ 2) * c := by
    have hl := OMA.E634Group1H2.lawSin D.model (σB 1) (σB 2)
    rw [hBD, hBD, hB1, hB2, hsin_b, hsin_2ab] at hl
    change (1 - s ^ 2) * c0 * c = c0 * b at hl
    have : c0 * (b - (1 - s ^ 2) * c) = 0 := by linarith
    linarith [(mul_eq_zero.mp this).resolve_left hc0_pos.ne']
  -- Rational parameters m, k with s = m / k in lowest terms, 0 < m < k.
  have hqa_s : (qa : ℝ) = s := by
    rw [← hqa, ha_eq]; field_simp [hc_pos.ne']
  have hqa_r : (0 : ℝ) < (qa : ℝ) := by rw [hqa_s]; exact hs_pos
  have hqa_pos : (0 : ℚ) < qa := by exact_mod_cast hqa_r
  have hnum_pos : 0 < qa.num := Rat.num_pos.mpr hqa_pos
  set m : ℕ := qa.num.toNat
  set k : ℕ := qa.den
  have hm_num : (m : ℤ) = qa.num := Int.toNat_of_nonneg hnum_pos.le
  have hk_pos : 0 < k := qa.den_pos
  have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hs_mk : s = (m : ℝ) / (k : ℝ) := by
    rw [← hqa_s, Rat.cast_def]
    congr 1
    rw [← hm_num]; push_cast; rfl
  have hm_pos : 0 < m := by omega
  have hm_lt_k : m < k := by
    have : (m : ℝ) / (k : ℝ) < 1 := hs_mk ▸ hs_lt
    rw [div_lt_one hk_r] at this
    exact_mod_cast this
  have hcop : Nat.Coprime m k := by
    have hr := qa.reduced
    have : qa.num.natAbs = m := by omega
    rwa [this] at hr
  set τ : ℝ := c / (k : ℝ) ^ 2
  have hτ_pos : 0 < τ := div_pos hc_pos (sq_pos_of_pos hk_r)
  have ha_τ : a = τ * ((m : ℝ) * (k : ℝ)) := by
    rw [ha_eq, hs_mk]; dsimp [τ]; field_simp [hk_r.ne']
  have hb_τ : b = τ * ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) := by
    rw [hb_eq, hs_mk]; dsimp [τ]; field_simp [hk_r.ne']
  have hc_τ : c = τ * (k : ℝ) ^ 2 := by
    dsimp [τ]; field_simp [hk_r.ne']
  have hmodel_opp : ∀ j : Fin 3, D.model.oppLen j = a ∨ D.model.oppLen j = b ∨ D.model.oppLen j = c := by
    intro j
    obtain ⟨u, hu⟩ := σB.surjective j
    rw [← hu]
    fin_cases u
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  -- Compute |D.model.det| in terms of s, c, c0.
  have hMdet : |D.model.det| = (1 - s ^ 2) * c ^ 2 * s * c0 := by
    have hdM := OMA.E634Group1H2.abs_det_eq_k D.model (σB 0)
    rw [hBD, hB0, hsin_a] at hdM
    have h12 : D.model.oppLen (σB 0 + 1) * D.model.oppLen (σB 0 + 2) = b * c := by
      rcases OMA.E634Group1H2.fin3_others σB 0 with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [show (0 : Fin 3) + 1 = 1 from rfl] at e1
        rw [show (0 : Fin 3) + 2 = 2 from rfl] at e2
        rw [← e1, ← e2]; rfl
      · rw [show (0 : Fin 3) + 1 = 1 from rfl] at e1
        rw [show (0 : Fin 3) + 2 = 2 from rfl] at e2
        rw [← e1, ← e2]; show c * b = b * c; ring
    rw [h12, hb_eq] at hdM
    linarith
  -- Relabel T according to hAσ.
  obtain ⟨σA, hAcase⟩ := hAσ
  let T' : OMA.E634S.Tr := OMA.E634Group1H2.relabelTr T σA
  let T'tri : Erdos634.Geometry.Tri := OMA.E634S.ofS T'
  have hT'_ang : ∀ j : Fin 3, T'tri.angleAt j = A (σA j) := fun j => by
    show EuclideanGeometry.angle (T'.points (j + 1)) (T'.points j) (T'.points (j + 2)) = A (σA j)
    rw [OMA.E634Group1H2.relabelTr_angle T σA j, ← hA (σA j)]
  have hT'_det : |T'tri.det| = (p : ℝ) * |D.model.det| := by
    rw [OMA.E634Group1H2.relabelTr_abs_det T σA]
    exact OMA.E634Group1H2.abs_det_target D
  have hT'_int : ∀ j : Fin 3, ∃ z : ℤ, T'tri.oppLen j = τ * (z : ℝ) := fun j => by
    rw [OMA.E634Group1H2.relabelTr_oppLen T σA j]
    exact OMA.E634Group1H2.side_opp_integrality D ha_τ hb_τ hc_τ hmodel_opp (σA j)
  have h1ms2 : 0 < 1 - s ^ 2 := by nlinarith only [hs_pos, hs_lt]
  have h2ms2 : 0 < 2 - s ^ 2 := by nlinarith only [hs_pos, hs_lt]
  have h3ms2 : 0 < 3 - s ^ 2 := by nlinarith only [hs_pos, hs_lt]
  rcases hAcase with hC1 | hC2
  · -- Case 1: T' has angles (α, 2α, 2β).
    have h0 : T'tri.angleAt 0 = α := (hT'_ang 0).trans (by simpa using congrFun hC1 0)
    have h1 : T'tri.angleAt 1 = 2 * α := (hT'_ang 1).trans (by simpa using congrFun hC1 1)
    have h2 : T'tri.angleAt 2 = 2 * β := (hT'_ang 2).trans (by simpa using congrFun hC1 2)
    set Λ : ℝ := T'tri.oppLen 0 / (s * c)
    have hΛ_pos : 0 < Λ := div_pos (T'tri.oppLen_pos 0) (mul_pos hs_pos hc_pos)
    have hs_ne : s ≠ 0 := hs_pos.ne'
    have hL0 : T'tri.oppLen 0 = Λ * s * c := by
      dsimp [Λ]; field_simp [hs_ne, hc_pos.ne']
    have hL1 : T'tri.oppLen 1 = Λ * s * (2 - s ^ 2) * c := by
      have hl := OMA.E634Group1H2.lawSin T'tri 1 0
      rw [h1, h0, hsin_2a, hsin_a, hL0] at hl
      have : s * c0 * (T'tri.oppLen 1 - Λ * s * (2 - s ^ 2) * c) = 0 := by linarith
      linarith [(mul_eq_zero.mp this).resolve_left (mul_pos hs_pos hc0_pos).ne']
    have hL2 : T'tri.oppLen 2 = Λ * s * (1 - s ^ 2) * (3 - s ^ 2) * c := by
      have hl := OMA.E634Group1H2.lawSin T'tri 2 0
      rw [h2, h0, hsin_2b, hsin_a, hL0] at hl
      have : s * c0 * (T'tri.oppLen 2 - Λ * s * (1 - s ^ 2) * (3 - s ^ 2) * c) = 0 := by linarith
      linarith [(mul_eq_zero.mp this).resolve_left (mul_pos hs_pos hc0_pos).ne']
    -- Area equation: p = (Λ m / k^3)^2 * (2 k^2 - m^2) * (3 k^2 - m^2).
    have hp_eq : (p : ℝ) = (Λ * (m : ℝ) / (k : ℝ) ^ 3) ^ 2 *
        (2 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2) * (3 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2) := by
      have hdet0 := OMA.E634Group1H2.abs_det_eq_k T'tri 0
      rw [hT'_det, hMdet, h0, hsin_a,
        show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl, hL1, hL2] at hdet0
      have hfac_pos : 0 < (1 - s ^ 2) * c ^ 2 * s * c0 := by positivity
      have hp_s : (p : ℝ) = Λ ^ 2 * s ^ 2 * (2 - s ^ 2) * (3 - s ^ 2) := by
        have : ((1 - s ^ 2) * c ^ 2 * s * c0) *
            ((p : ℝ) - Λ ^ 2 * s ^ 2 * (2 - s ^ 2) * (3 - s ^ 2)) = 0 := by linarith
        linarith [(mul_eq_zero.mp this).resolve_left hfac_pos.ne']
      rw [hp_s, hs_mk]
      field_simp [hk_r.ne']
    -- Bezout integrality of x = Λ * m / k^3.
    obtain ⟨z0, hz0⟩ := hT'_int 0
    obtain ⟨z2, hz2⟩ := hT'_int 2
    set X : ℝ := Λ * (m : ℝ) / (k : ℝ) ^ 3
    have hX0 : X * ((k : ℝ) ^ 4) = (z0 : ℝ) := by
      have h1 : τ * (X * (k : ℝ) ^ 4) = τ * (z0 : ℝ) := by
        rw [← hz0, hL0, hc_τ, hs_mk]; dsimp [X]; field_simp [hk_r.ne']
      exact mul_left_cancel₀ hτ_pos.ne' h1
    have hX2 : X * (((k : ℝ) ^ 2 - (m : ℝ) ^ 2) * (3 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2)) = (z2 : ℝ) := by
      have h1 : τ * (X * (((k : ℝ) ^ 2 - (m : ℝ) ^ 2) * (3 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2))) =
          τ * (z2 : ℝ) := by
        rw [← hz2, hL2, hc_τ, hs_mk]; dsimp [X]; field_simp [hk_r.ne']
      exact mul_left_cancel₀ hτ_pos.ne' h1
    have hcop1 := OMA.E634Group1H2.isCoprime_k_sub_sq hcop 1
    have hcop3 := OMA.E634Group1H2.isCoprime_k_sub_sq hcop 3
    simp only [one_mul] at hcop1
    have hcop_all : IsCoprime ((k : ℤ) ^ 4)
        (((k : ℤ) ^ 2 - (m : ℤ) ^ 2) * (3 * (k : ℤ) ^ 2 - (m : ℤ) ^ 2)) :=
      (hcop1.mul_right hcop3).pow_left
    obtain ⟨u, v, huv⟩ := hcop_all
    set x : ℤ := u * z0 + v * z2
    have hX_int : X = (x : ℝ) := by
      have huv_r : (u : ℝ) * (k : ℝ) ^ 4 +
          (v : ℝ) * (((k : ℝ) ^ 2 - (m : ℝ) ^ 2) * (3 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2)) = 1 := by
        exact_mod_cast huv
      calc X = X * ((u : ℝ) * (k : ℝ) ^ 4 +
              (v : ℝ) * (((k : ℝ) ^ 2 - (m : ℝ) ^ 2) * (3 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2))) := by
            rw [huv_r, mul_one]
        _ = (u : ℝ) * (X * (k : ℝ) ^ 4) +
            (v : ℝ) * (X * (((k : ℝ) ^ 2 - (m : ℝ) ^ 2) * (3 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2))) := by ring
        _ = (u : ℝ) * (z0 : ℝ) + (v : ℝ) * (z2 : ℝ) := by rw [hX0, hX2]
        _ = (x : ℝ) := by push_cast [x]; ring
    rw [hX_int] at hp_eq
    have hp_int : (p : ℤ) = x ^ 2 * (2 * (k : ℤ) ^ 2 - (m : ℤ) ^ 2) *
        (3 * (k : ℤ) ^ 2 - (m : ℤ) ^ 2) := by
      exact_mod_cast hp_eq
    set A1 : ℕ := 2 * k ^ 2 - m ^ 2
    set B1 : ℕ := 3 * k ^ 2 - m ^ 2
    have hm2_lt_k2 : m ^ 2 < k ^ 2 := Nat.pow_lt_pow_left hm_lt_k (by decide)
    have hA1_gt1 : 1 < A1 := by
      have hk2 : 2 ≤ k := by omega
      have : 4 ≤ k ^ 2 := by nlinarith
      dsimp [A1]; omega
    have hB1_gt1 : 1 < B1 := by
      have hk2 : 2 ≤ k := by omega
      have : 4 ≤ k ^ 2 := by nlinarith
      dsimp [B1]; omega
    have hp_nat : p = x.natAbs ^ 2 * A1 * B1 := by
      have hcast : ((p : ℕ) : ℤ) = ((x.natAbs ^ 2 * A1 * B1 : ℕ) : ℤ) := by
        rw [hp_int]
        simp only [Nat.cast_mul, Nat.cast_pow, Int.natCast_natAbs, sq_abs, A1, B1,
          Int.natCast_sub (by omega : m ^ 2 ≤ 2 * k ^ 2),
          Int.natCast_sub (by omega : m ^ 2 ≤ 3 * k ^ 2)]
        push_cast; ring
      exact_mod_cast hcast
    have hx_pos : 1 ≤ x.natAbs ^ 2 := by
      rcases Nat.eq_zero_or_pos (x.natAbs ^ 2) with h0' | hpos'
      · rw [h0', zero_mul, zero_mul] at hp_nat; omega
      · exact hpos'
    have hA1_dvd : A1 ∣ p := ⟨x.natAbs ^ 2 * B1, by rw [hp_nat]; ring⟩
    rcases hp.eq_one_or_self_of_dvd A1 hA1_dvd with h1' | hself
    · omega
    · have : 2 * A1 ≤ p := by
        rw [hp_nat]
        have : A1 * 2 ≤ A1 * (x.natAbs ^ 2 * B1) :=
          Nat.mul_le_mul_left A1 (by nlinarith)
        linarith
      omega
  · -- Case 2: T' has angles (2α, β, α + β).
    have h0 : T'tri.angleAt 0 = 2 * α := (hT'_ang 0).trans (by simpa using congrFun hC2 0)
    have h1 : T'tri.angleAt 1 = β := (hT'_ang 1).trans (by simpa using congrFun hC2 1)
    have h2 : T'tri.angleAt 2 = α + β := (hT'_ang 2).trans (by simpa using congrFun hC2 2)
    set Λ : ℝ := T'tri.oppLen 2 / c
    have hΛ_pos : 0 < Λ := div_pos (T'tri.oppLen_pos 2) hc_pos
    have hL2 : T'tri.oppLen 2 = Λ * c := by
      dsimp [Λ]; field_simp [hc_pos.ne']
    have hL0 : T'tri.oppLen 0 = Λ * s * (2 - s ^ 2) * c := by
      have hl := OMA.E634Group1H2.lawSin T'tri 0 2
      rw [h0, h2, hsin_2a, hsin_ab, hL2] at hl
      have : c0 * (T'tri.oppLen 0 - Λ * s * (2 - s ^ 2) * c) = 0 := by linarith
      linarith [(mul_eq_zero.mp this).resolve_left hc0_pos.ne']
    have hL1 : T'tri.oppLen 1 = Λ * (1 - s ^ 2) * c := by
      have hl := OMA.E634Group1H2.lawSin T'tri 1 2
      rw [h1, h2, hsin_b, hsin_ab, hL2] at hl
      have : c0 * (T'tri.oppLen 1 - Λ * (1 - s ^ 2) * c) = 0 := by linarith
      linarith [(mul_eq_zero.mp this).resolve_left hc0_pos.ne']
    -- Area equation: p = (Λ / k)^2 * (2 k^2 - m^2).
    have hp_eq : (p : ℝ) = (Λ / (k : ℝ)) ^ 2 * (2 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2) := by
      have hdet2 := OMA.E634Group1H2.abs_det_eq_k T'tri 2
      rw [hT'_det, hMdet, h2, hsin_ab,
        show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl, hL0, hL1] at hdet2
      have hfac_pos : 0 < (1 - s ^ 2) * c ^ 2 * s * c0 := by positivity
      have hp_s : (p : ℝ) = Λ ^ 2 * (2 - s ^ 2) := by
        have : ((1 - s ^ 2) * c ^ 2 * s * c0) * ((p : ℝ) - Λ ^ 2 * (2 - s ^ 2)) = 0 := by linarith
        linarith [(mul_eq_zero.mp this).resolve_left hfac_pos.ne']
      rw [hp_s, hs_mk]
      field_simp [hk_r.ne']
    -- Bezout integrality of j = Λ / k.
    obtain ⟨z0, hz0⟩ := hT'_int 0
    obtain ⟨z2, hz2⟩ := hT'_int 2
    set J : ℝ := Λ / (k : ℝ)
    have hJ2 : J * (k : ℝ) ^ 3 = (z2 : ℝ) := by
      have h1 : τ * (J * (k : ℝ) ^ 3) = τ * (z2 : ℝ) := by
        rw [← hz2, hL2, hc_τ]; dsimp [J]; field_simp [hk_r.ne']
      exact mul_left_cancel₀ hτ_pos.ne' h1
    have hJ0 : J * ((m : ℝ) * (2 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2)) = (z0 : ℝ) := by
      have h1 : τ * (J * ((m : ℝ) * (2 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2))) = τ * (z0 : ℝ) := by
        rw [← hz0, hL0, hc_τ, hs_mk]; dsimp [J]; field_simp [hk_r.ne']
      exact mul_left_cancel₀ hτ_pos.ne' h1
    have hkm : IsCoprime (k : ℤ) (m : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop.symm
    have hcop2 := OMA.E634Group1H2.isCoprime_k_sub_sq hcop 2
    have hcop_all : IsCoprime ((k : ℤ) ^ 3) ((m : ℤ) * (2 * (k : ℤ) ^ 2 - (m : ℤ) ^ 2)) :=
      (hkm.mul_right hcop2).pow_left
    obtain ⟨u, v, huv⟩ := hcop_all
    set j : ℤ := u * z2 + v * z0
    have hJ_int : J = (j : ℝ) := by
      have huv_r : (u : ℝ) * (k : ℝ) ^ 3 +
          (v : ℝ) * ((m : ℝ) * (2 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2)) = 1 := by
        exact_mod_cast huv
      calc J = J * ((u : ℝ) * (k : ℝ) ^ 3 +
              (v : ℝ) * ((m : ℝ) * (2 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2))) := by rw [huv_r, mul_one]
        _ = (u : ℝ) * (J * (k : ℝ) ^ 3) +
            (v : ℝ) * (J * ((m : ℝ) * (2 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2))) := by ring
        _ = (u : ℝ) * (z2 : ℝ) + (v : ℝ) * (z0 : ℝ) := by rw [hJ2, hJ0]
        _ = (j : ℝ) := by push_cast [j]; ring
    rw [hJ_int] at hp_eq
    have hp_int : (p : ℤ) = j ^ 2 * (2 * (k : ℤ) ^ 2 - (m : ℤ) ^ 2) := by exact_mod_cast hp_eq
    set A1 : ℕ := 2 * k ^ 2 - m ^ 2
    have hm2_lt_k2 : m ^ 2 < k ^ 2 := Nat.pow_lt_pow_left hm_lt_k (by decide)
    have hA1_gt1 : 1 < A1 := by
      have hk2 : 2 ≤ k := by omega
      have : 4 ≤ k ^ 2 := by nlinarith
      dsimp [A1]; omega
    have hp_nat : p = j.natAbs ^ 2 * A1 := by
      have hcast : ((p : ℕ) : ℤ) = ((j.natAbs ^ 2 * A1 : ℕ) : ℤ) := by
        rw [hp_int]
        simp only [Nat.cast_mul, Nat.cast_pow, Int.natCast_natAbs, sq_abs, A1,
          Int.natCast_sub (by omega : m ^ 2 ≤ 2 * k ^ 2)]
        push_cast; ring
      exact_mod_cast hcast
    have hj_sq1 : j.natAbs ^ 2 = 1 := by
      have hjd : j.natAbs ^ 2 ∣ p := ⟨A1, hp_nat⟩
      rcases hp.eq_one_or_self_of_dvd _ hjd with h1' | hself
      · exact h1'
      · exfalso
        have : 2 * j.natAbs ^ 2 ≤ p := by
          rw [hp_nat]
          have : j.natAbs ^ 2 * 2 ≤ j.natAbs ^ 2 * A1 := Nat.mul_le_mul_left _ (by omega)
          linarith
        omega
    have hp_2km : (p : ℝ) = 2 * ((k : ℤ) : ℝ) ^ 2 - ((m : ℤ) : ℝ) ^ 2 := by
      have : p = A1 := by rw [hp_nat, hj_sq1, one_mul]
      have hz : (p : ℤ) = 2 * (k : ℤ) ^ 2 - (m : ℤ) ^ 2 := by
        rw [this]; dsimp [A1]
        rw [Int.natCast_sub (by omega : m ^ 2 ≤ 2 * k ^ 2)]; push_cast; ring
      exact_mod_cast hz
    -- Scale the relabeled dissection by κ = τ⁻¹ and apply the second part of H1!
    set κ : ℝ := τ⁻¹
    have hκ_pos : 0 < κ := inv_pos.mpr hτ_pos
    let Ts' : Fin p → OMA.E634S.Tr := fun i => OMA.E634Group1H2.scaleTr (Ts i) hκ_pos
    let T_sc : OMA.E634S.Tr := OMA.E634Group1H2.scaleTr T' hκ_pos
    let M_sc : OMA.E634S.Tr := OMA.E634Group1H2.scaleTr (Ts t) hκ_pos
    have hTs'_cong : ∀ i, ∃ (f : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))
        (σ : Equiv.Perm (Fin 3)), ∀ r, f ((Ts' i).points r) = M_sc.points (σ r) := by
      intro i
      obtain ⟨f, σ, hf⟩ := hD_tiles i
      refine ⟨OMA.E634Group1H2.scaleIso f hκ_pos, σ, fun r => ?_⟩
      show κ • f (κ⁻¹ • (κ • (Ts i).points r)) = κ • (Ts t).points (σ r)
      rw [smul_smul, inv_mul_cancel₀ hκ_pos.ne', one_smul, hf r]
    have hTs'_disj : Pairwise (fun i₁ i₂ =>
        Disjoint (interior (Ts' i₁).closedInterior) (interior (Ts' i₂).closedInterior)) := by
      intro i₁ i₂ hne
      let hsmul : Erdos634.Geometry.Plane ≃ₜ Erdos634.Geometry.Plane :=
        { toFun := fun x => κ • x
          invFun := fun x => κ⁻¹ • x
          left_inv := fun x => by simp [smul_smul, hκ_pos.ne']
          right_inv := fun x => by simp [smul_smul, hκ_pos.ne']
          continuous_toFun := continuous_const_smul κ
          continuous_invFun := continuous_const_smul κ⁻¹ }
      have h1' : interior (Ts' i₁).closedInterior = hsmul '' interior (Ts i₁).closedInterior := by
        rw [OMA.E634Group1H2.scaleTr_closedInterior]
        exact (hsmul.image_interior (Ts i₁).closedInterior).symm
      have h2' : interior (Ts' i₂).closedInterior = hsmul '' interior (Ts i₂).closedInterior := by
        rw [OMA.E634Group1H2.scaleTr_closedInterior]
        exact (hsmul.image_interior (Ts i₂).closedInterior).symm
      rw [h1', h2']
      exact Set.disjoint_image_of_injective hsmul.injective (hD_disj hne)
    have hTs'_cov : (⋃ i, (Ts' i).closedInterior) = T_sc.closedInterior := by
      simp only [Ts', T_sc, T', OMA.E634Group1H2.scaleTr_closedInterior, ← Set.image_iUnion, hu,
        OMA.E634Group1H2.relabelTr_closedInterior]
    let A_sc : Fin 3 → ℝ := ![2 * α, β, α + β]
    have hA_sc : ∀ r, A_sc r = EuclideanGeometry.angle (T_sc.points (r + 1)) (T_sc.points r)
        (T_sc.points (r + 2)) := by
      intro r
      rw [OMA.E634Group1H2.scaleTr_angle T' hκ_pos r, OMA.E634Group1H2.relabelTr_angle T σA r,
        ← hA (σA r)]
      exact (congrFun hC2 r).symm
    have hB_sc : ∀ r, B r = EuclideanGeometry.angle (M_sc.points (r + 1)) (M_sc.points r)
        (M_sc.points (r + 2)) := fun r => by
      rw [OMA.E634Group1H2.scaleTr_angle (Ts t) hκ_pos r, ← hB r]
    let L_sc : Fin 3 → ℝ := fun r => dist (M_sc.points (r + 1)) (M_sc.points (r + 2))
    have hL_sc_vec : L_sc ∘ σB = ![((m : ℤ) : ℝ) * ((k : ℤ) : ℝ),
        ((k : ℤ) : ℝ) ^ 2 - ((m : ℤ) : ℝ) ^ 2, ((k : ℤ) : ℝ) ^ 2] := by
      funext r
      have hdist : L_sc (σB r) = κ * L (σB r) := OMA.E634Group1H2.scaleTr_dist (Ts t) hκ_pos (σB r)
      change L_sc (σB r) = _
      rw [hdist]
      fin_cases r
      · change κ * a = _; rw [ha_τ]; dsimp [κ]; push_cast; field_simp [hτ_pos.ne']
      · change κ * b = _; rw [hb_τ]; dsimp [κ]; push_cast; field_simp [hτ_pos.ne']
      · change κ * c = _; rw [hc_τ]; dsimp [κ]; push_cast; field_simp [hτ_pos.ne']
    have hH1_sc := hH1 p T_sc M_sc Ts' hTs'_cong hTs'_disj hTs'_cov A_sc B L_sc hA_sc hB_sc
      (fun _ => rfl) α β (2 * α + β)
      (((m : ℤ) : ℝ) * ((k : ℤ) : ℝ))
      (((k : ℤ) : ℝ) ^ 2 - ((m : ℤ) : ℝ) ^ 2)
      (((k : ℤ) : ℝ) ^ 2)
      hirr h32 ⟨σB, hBvec, hL_sc_vec⟩
    have hne := hH1_sc.2 (m : ℤ) (k : ℤ) (by exact_mod_cast hm_pos) (by exact_mod_cast hm_lt_k)
      (Nat.isCoprime_iff_coprime.mpr hcop) rfl rfl rfl rfl
    exact hne hp_2km
