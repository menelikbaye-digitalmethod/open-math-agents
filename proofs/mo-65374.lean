import OMAStatements.S_mo_65374

open OMA.S_mo_65374 Set Submodule
open scoped BigOperators InnerProductSpace

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem extend_simplex {s t : Set E} (hst : t ⊆ s) (hspan : affineSpan ℝ s = ⊤)
    (hi : AffineIndependent ℝ ((↑) : t → E)) {p : E} (hp : p ∈ t) :
    ∃ B : Set E, t ⊆ B ∧ B ⊆ s ∧
      AffineIndependent ℝ ((↑) : B → E) ∧ affineSpan ℝ B = ⊤ := by
  let d : E → E := fun y => y -ᵥ p
  let v : E → E := fun z => z +ᵥ p
  let A := d '' (t \ {p})
  let C := d '' s
  have ha : LinearIndepOn ℝ id A :=
    (affineIndependent_set_iff_linearIndependent_vsub ℝ hp).mp hi
  have hAC : A ⊆ C := image_mono ((sdiff_subset (t := {p})).trans hst)
  let D := ha.extend hAC
  have h₀ (z : E) (hz : z ∈ D) : z ≠ 0 :=
    (ha.linearIndepOn_extend hAC).linearIndependent.ne_zero (⟨z,hz⟩ : D)
  have hlin : LinearIndependent ℝ ((↑) : D → E) :=
    (ha.linearIndepOn_extend hAC).linearIndependent
  have htop : span ℝ D = ⊤ := by
    rw [ha.span_extend_eq_span hAC, ← vectorSpan_eq_span_vsub_set_right ℝ (hst hp),
      ← direction_affineSpan, hspan, AffineSubspace.direction_top]
  refine ⟨{p} ∪ v '' D, ?_, ?_,
    (linearIndependent_set_iff_affineIndependent_vadd_union_singleton ℝ h₀ p).mp hlin,
    affineSpan_singleton_union_vadd_eq_top_of_span_eq_top (s := D) p (by simpa using htop)⟩
  · intro y hy
    by_cases h : y = p
    · exact Or.inl (mem_singleton_iff.mpr h)
    · apply Or.inr
      exact ⟨d y, ha.subset_extend hAC ⟨y, ⟨hy, h⟩, rfl⟩, vsub_vadd y p⟩
  · rintro y (hy | ⟨z,hz,rfl⟩)
    · exact (mem_singleton_iff.mp hy).symm ▸ hst hp
    · obtain ⟨y, hy, rfl⟩ := ha.extend_subset hAC hz
      simpa only [d, v, vsub_vadd] using hy

private theorem local_simplex (s : Set E) (x : E) (r : ℝ) :
    (affineSpan ℝ (localPoints s x r) = ⊤ ∧ x ∈ convexHull ℝ (localPoints s x r)) ↔
    ∃ t : Set E, t ⊆ s ∧ AffineIndependent ℝ ((↑) : t → E) ∧
      affineSpan ℝ t = ⊤ ∧ x ∈ convexHull ℝ t ∧ ∀ y ∈ t, dist y x ≤ r := by
  constructor
  · rintro ⟨hspan, hx⟩
    obtain ⟨p,hp⟩ := Caratheodory.minCardFinsetOfMemConvexHull_nonempty hx
    obtain ⟨B,hTB,hBV,hI,hsp⟩ := extend_simplex
      (Caratheodory.minCardFinsetOfMemConvexHull_subseteq hx) hspan
      (Caratheodory.affineIndependent_minCardFinsetOfMemConvexHull hx) (Finset.mem_coe.mpr hp)
    exact ⟨B, fun _ hy => (hBV hy).1, hI, hsp,
      convexHull_mono hTB (Caratheodory.mem_minCardFinsetOfMemConvexHull hx),
      fun _ hy => (hBV hy).2⟩
  · rintro ⟨t, hts, _, hspan, hx, hr⟩
    have h : t ⊆ localPoints s x r := fun y hy => ⟨hts hy,hr y hy⟩
    exact ⟨top_le_iff.mp (hspan ▸ affineSpan_mono ℝ h), convexHull_mono h hx⟩

private theorem smallest_radius (s : Finset E) (x : E) (hspan : affineSpan ℝ (s : Set E) = ⊤)
    (hx : x ∈ convexHull ℝ (s : Set E)) :
    ∃ r ∈ s.image (fun p => dist p x),
      (affineSpan ℝ (localPoints (s : Set E) x r) = ⊤ ∧
        x ∈ convexHull ℝ (localPoints (s : Set E) x r)) ∧
      ∀ q : ℝ, affineSpan ℝ (localPoints (s : Set E) x q) = ⊤ →
        x ∈ convexHull ℝ (localPoints (s : Set E) x q) → r ≤ q := by
  classical
  let good (r : ℝ) : Prop := affineSpan ℝ (localPoints (s : Set E) x r) = ⊤ ∧
    x ∈ convexHull ℝ (localPoints (s : Set E) x r)
  let candidates := (s.image (fun p => dist p x)).filter good
  have obtain_candidate (q : ℝ) (hq : good q) : ∃ r ∈ candidates, r ≤ q := by
    let t := s.filter (fun y => dist y x ≤ q)
    have ht : (t : Set E) = localPoints (s : Set E) x q := by
      ext y
      simp [t, localPoints]
    have htn : t.Nonempty := by
      by_contra hn
      have hempty := Finset.not_nonempty_iff_eq_empty.mp hn
      have h := hq.2
      rw [← ht, hempty] at h
      simp at h
    obtain ⟨p, hp, hmax⟩ := t.exists_max_image (fun y => dist y x) htn
    have hp' := Finset.mem_filter.mp hp
    have he : localPoints (s : Set E) x (dist p x) = localPoints (s : Set E) x q := by
      ext y
      constructor
      · intro hy
        exact ⟨hy.1, hy.2.trans hp'.2⟩
      · intro hy
        exact ⟨hy.1, hmax y (Finset.mem_filter.mpr hy)⟩
    refine ⟨dist p x, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp'.1, ?_⟩, hp'.2⟩
    unfold good
    simpa only [he] using hq
  have hs : s.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn] at hx
    simp at hx
  obtain ⟨p,_,hmax⟩ := s.exists_max_image (fun y => dist y x) hs
  have hfull : localPoints (s : Set E) x (dist p x) = s := by
    ext y
    exact ⟨fun hy => hy.1, fun hy => ⟨hy, hmax y hy⟩⟩
  have hg : good (dist p x) := by
    unfold good
    rw [hfull]
    exact ⟨hspan,hx⟩
  obtain ⟨q,hq,_⟩ := obtain_candidate (dist p x) hg
  obtain ⟨r, hr, hmin⟩ := candidates.exists_min_image id ⟨q,hq⟩
  obtain ⟨hr₁, hr₂⟩ := Finset.mem_filter.mp hr
  refine ⟨r, hr₁, hr₂, fun q' hq₁ hq₂ => ?_⟩
  obtain ⟨r', hr', hle⟩ := obtain_candidate q' ⟨hq₁,hq₂⟩
  exact (hmin r' hr').trans hle

private theorem empty_sphere_certificate (s : Finset E) (x c : E) (R : ℝ) (w : E → ℝ)
    (hR : ∀ y ∈ s, R ≤ ‖y - c‖^2) (hw : ∀ y ∈ s, 0 ≤ w y)
    (hs : (∑ y ∈ s, w y) = 1) (hx : (∑ y ∈ s, w y • y) = x) :
    let L := 2 * ⟪c,x⟫_ℝ + R - ‖c‖^2;
    L ≤ (∑ y ∈ s, w y * ‖y‖^2) ∧
    (L = (∑ y ∈ s, w y * ‖y‖^2) ↔ ∀ y ∈ s, w y ≠ 0 → ‖y - c‖^2 = R) := by
  dsimp only
  let L := 2 * ⟪c,x⟫_ℝ + R - ‖c‖^2
  have hpoint (y : E) : w y * (‖y-c‖^2-R) =
      w y * ‖y‖^2 - 2*⟪c,w y • y⟫_ℝ + w y * (‖c‖^2-R) := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm y c]
    ring
  have hsum : (∑ y ∈ s, w y * (‖y-c‖^2-R)) = (∑ y ∈ s, w y * ‖y‖^2) - L := by
    simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, ← inner_sum (𝕜 := ℝ), hs, hx, one_mul]
    dsimp [L]
    ring
  have hnon (y : E) (hy : y ∈ s) : 0 ≤ w y * (‖y-c‖^2-R) :=
    mul_nonneg (hw y hy) (sub_nonneg.mpr (hR y hy))
  change L ≤ (∑ y ∈ s, w y * ‖y‖^2) ∧ _
  refine ⟨sub_nonneg.mp (hsum ▸ Finset.sum_nonneg hnon), ?_⟩
  change (L = ∑ y ∈ s, w y * ‖y‖^2) ↔ _
  rw [eq_comm (a := L), ← sub_eq_zero, ← hsum, Finset.sum_eq_zero_iff_of_nonneg hnon]
  constructor
  · intro h y hy hwy
    exact sub_eq_zero.mp ((mul_eq_zero.mp (h y hy)).resolve_left hwy)
  · intro h y hy
    by_cases he : w y = 0
    · rw [he, zero_mul]
    · rw [h y hy he, sub_self, mul_zero]

end

theorem OMA.solution : type_of% @OMA.S_mo_65374.main := by
  intro E _ _
  exact ⟨local_simplex, smallest_radius, empty_sphere_certificate⟩
