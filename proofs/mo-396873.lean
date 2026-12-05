import OMAStatements.S_mo_396873

namespace OMA.S_mo_396873

open scoped BigOperators
open MvPolynomial

variable {m : ℕ} (K : Complex m)

private noncomputable def vertex (i : Fin m) : FaceRing K :=
  Ideal.Quotient.mk (faceIdeal K) (X i)

private theorem generators : Subring.closure (Set.range (vertex K)) = ⊤ := by
  apply top_unique
  intro a ha
  clear ha
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [show (C a : MvPolynomial (Fin m) ℤ) = (a : MvPolynomial (Fin m) ℤ) by simp, map_intCast]
    exact intCast_mem _ _
  | add p q hp hq => simpa only [map_add] using Subring.add_mem _ hp hq
  | mul_X p i hp =>
    rw [map_mul]
    exact Subring.mul_mem _ hp (Subring.subset_closure ⟨i, rfl⟩)

private theorem hom_ext {B : Type} [CommRing B] {g h : FaceRing K →+* B}
    (H : ∀ i, g (vertex K i) = h (vertex K i)) : g = h :=
  RingHom.eq_of_eqOn_set_dense (generators K) (by rintro _ ⟨i, rfl⟩; exact H i)

/-- Evaluate in any commutative ring with coordinates supported on a face. -/
private noncomputable def faceEval {B : Type} [CommRing B] (s : Finset (Fin m))
    (hs : s ∈ K.faces) (v : Fin m → B) (hv : ∀ i ∉ s, v i = 0) : FaceRing K →+* B :=
  Ideal.Quotient.lift _ (MvPolynomial.eval₂Hom (Int.castRingHom B) v) (by
    apply (show faceIdeal K ≤ RingHom.ker _ from ?_)
    apply Ideal.span_le.mpr
    rintro _ ⟨t, ht, rfl⟩
    have hn : ¬ t ⊆ s := fun h => ht.1 (K.down h hs)
    obtain ⟨i, hi, his⟩ := Finset.not_subset.mp hn
    change MvPolynomial.eval₂Hom (Int.castRingHom B) v (∏ i ∈ t, X i) = 0
    simp only [map_prod, MvPolynomial.eval₂Hom_X']
    exact Finset.prod_eq_zero hi (hv i his))

@[simp] private theorem faceEval_vertex {B : Type} [CommRing B] (s : Finset (Fin m))
    (hs : s ∈ K.faces) (v : Fin m → B) (hv : ∀ i ∉ s, v i = 0) (i : Fin m) :
    faceEval K s hs v hv (vertex K i) = v i := by
  exact MvPolynomial.eval₂Hom_X' _ _ _

private theorem mem_products {A : Type} [CommRing A] {k : ℕ} (y : Fin k → A)
    (s : Finset (Fin k)) : s ∈ products y ↔ ∏ i ∈ s, y i ≠ 0 := by
  classical
  simp [products]

private theorem solutions_eq {A : Type} [CommRing A] {k : ℕ} (y : Fin k → A) :
    solutions y = locus (products y) := by
  ext t
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun s => ?_
  rw [mem_products]
  constructor
  · intro h hs hy
    exact (Finset.prod_ne_zero_iff.mpr hs) (h hy)
  · intro h hy
    by_contra ht
    exact h (Finset.prod_ne_zero_iff.mp ht) hy

private theorem vertex_products : products (vertex K) = K.faces := by
  classical
  ext s
  rw [mem_products]
  constructor
  · contrapose!
    intro h
    change ∏ i ∈ s, Ideal.Quotient.mk (faceIdeal K) (X i) = 0
    rw [← map_prod, Ideal.Quotient.eq_zero_iff_mem]
    obtain ⟨t, hts, ht⟩ := exists_minimal_le_of_wellFoundedLT (fun u => u ∉ K.faces) s h
    apply (faceIdeal K).mem_of_dvd (Finset.prod_dvd_prod_of_subset t s X hts)
    exact Ideal.subset_span ⟨t, ht, rfl⟩
  · intro hs hz
    let g := faceEval K s hs (fun i => if i ∈ s then (1 : ℤ) else 0) (by simp)
    have H := congrArg g hz
    simp [g, map_prod, Finset.prod_ite] at H

private noncomputable def axis (i : Fin m) : FaceRing K →+* Polynomial ℚ :=
  faceEval K {i} (K.vertex_mem i) (fun j => if j = i then Polynomial.X else 0) (by simp)

private noncomputable def origin : FaceRing K →+* ℚ :=
  faceEval K ∅ K.empty_mem (fun _ => 0) (by simp)

private noncomputable def linearPart (a : FaceRing K) : Fin m → ℚ :=
  fun i => ((axis K i a).derivative).eval 0

private theorem axis_origin (i : Fin m) (a : FaceRing K) :
    (axis K i a).eval 0 = origin K a := by
  have H : (Polynomial.evalRingHom 0).comp (axis K i) = origin K := by
    apply hom_ext K
    intro j
    by_cases h : j = i <;> simp [axis, origin, h]
  exact DFunLike.congr_fun H a

private theorem linear_span {k : ℕ} (y : Fin k → FaceRing K)
    (hy : Subring.closure (Set.range y) = ⊤) :
    Submodule.span ℚ (Set.range (fun j => linearPart K (y j))) = ⊤ := by
  classical
  let S := Submodule.span ℚ (Set.range (fun j => linearPart K (y j)))
  have H (a : FaceRing K) : linearPart K a ∈ S := by
    have ha : a ∈ Subring.closure (Set.range y) := by rw [hy]; trivial
    induction ha using Subring.closure_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      exact Submodule.subset_span ⟨j, rfl⟩
    | zero =>
      rw [show linearPart K 0 = 0 by ext i; simp [linearPart]]
      exact S.zero_mem
    | one =>
      rw [show linearPart K 1 = 0 by ext i; simp [linearPart]]
      exact S.zero_mem
    | add a b _ _ ha hb =>
      convert S.add_mem ha hb using 1
      ext i
      simp [linearPart]
    | neg a _ ha =>
      convert S.neg_mem ha using 1
      ext i
      simp [linearPart]
    | mul a b _ _ ha hb =>
      convert S.add_mem (S.smul_mem (origin K b) ha) (S.smul_mem (origin K a) hb) using 1
      ext i
      simp [linearPart, Polynomial.derivative_mul, axis_origin, mul_comm]
  apply top_unique
  rw [← (Pi.basisFun ℚ (Fin m)).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  have hvec : (Pi.basisFun ℚ (Fin m)) j = linearPart K (vertex K j) := by
    ext i
    by_cases h : j = i <;> simp [linearPart, axis, Pi.basisFun_apply, h, eq_comm]
  rw [hvec]
  exact H _

private theorem generator_bound {k : ℕ} (y : Fin k → FaceRing K)
    (hy : Subring.closure (Set.range y) = ⊤) : m ≤ k := by
  have h := finrank_range_le_card (R := ℚ) (fun j => linearPart K (y j))
  change Module.finrank ℚ (Submodule.span ℚ _) ≤ _ at h
  rwa [linear_span K y hy, finrank_top, Module.finrank_pi, Fintype.card_fin, Fintype.card_fin] at h

private theorem matching (y : Fin m → FaceRing K)
    (hy : Subring.closure (Set.range y) = ⊤) :
    ∃ e : Equiv.Perm (Fin m), ∀ i, linearPart K (y (e i)) i ≠ 0 := by
  classical
  let A : Matrix (Fin m) (Fin m) ℚ := fun j => linearPart K (y j)
  have hi : LinearIndependent ℚ A.row := by
    apply linearIndependent_of_top_le_span_of_card_eq_finrank
    · exact (linear_span K y hy).ge
    · simp
  have hd := (A.isUnit_iff_isUnit_det.mp (Matrix.linearIndependent_rows_iff_isUnit.mp hi)).ne_zero
  by_contra! h
  apply hd
  rw [Matrix.det_apply']
  apply Finset.sum_eq_zero
  intro e _
  obtain ⟨i, hi'⟩ := h e
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (f := fun j => A (e j) j) (Finset.mem_univ i) hi')

/-- Restricting to a face gives a domain. A nonzero first derivative in one
of its vertex directions ensures the restriction is a nonzero polynomial. -/
private theorem matching_faces (y : Fin m → FaceRing K) (e : Equiv.Perm (Fin m))
    (he : ∀ i, linearPart K (y (e i)) i ≠ 0) {s : Finset (Fin m)} (hs : s ∈ K.faces) :
    s.map e.toEmbedding ∈ products y := by
  classical
  rw [mem_products, Finset.prod_map]
  let r := faceEval K s hs (fun i => if i ∈ s then (X i : MvPolynomial (Fin m) ℤ) else 0)
    (by simp)
  intro h
  have hz : ∏ i ∈ s, r (y (e i)) = 0 := by simpa using congrArg r h
  obtain ⟨i, hi, hiz⟩ := Finset.prod_eq_zero_iff.mp hz
  let g := MvPolynomial.eval₂Hom (Int.castRingHom (Polynomial ℚ))
    (fun j : Fin m => if j = i then Polynomial.X else 0)
  have hh : g.comp r = axis K i := by
    apply hom_ext K
    intro j
    by_cases hj : j ∈ s <;> by_cases hji : j = i <;>
      simp_all [r, g, axis]
  have haxis : axis K i (y (e i)) = 0 := by rw [← hh]; simp [hiz]
  exact he i (by simp [linearPart, haxis])

private theorem matching_subset (y : Fin m → FaceRing K) (e : Equiv.Perm (Fin m))
    (he : ∀ i, linearPart K (y (e i)) i ≠ 0) :
    K.faces.map (Finset.mapEmbedding e.toEmbedding).toEmbedding ⊆ products y := by
  rintro _ ht
  obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp ht
  exact matching_faces K y e he hs

private theorem vertex_optimal : optimal (vertex K) := by
  refine ⟨generators K, fun _ y hy => generator_bound K y hy, ?_⟩
  intro y hy
  obtain ⟨e, he⟩ := matching K y hy
  simpa [vertex_products] using Finset.card_le_card (matching_subset K y e he)

private theorem recover (y : Fin m → FaceRing K) (hy : optimal y) :
    ∃ e : Equiv.Perm (Fin m), ∀ s, s ∈ K.faces ↔ s.map e.toEmbedding ∈ products y := by
  obtain ⟨e, he⟩ := matching K y hy.1
  have h := Finset.eq_of_subset_of_card_le (matching_subset K y e he)
    (by simpa [vertex_products] using hy.2.2 (vertex K) (generators K))
  refine ⟨e, fun s => ?_⟩
  rw [← h]
  exact (Finset.mem_map' (f := (Finset.mapEmbedding e.toEmbedding).toEmbedding)).symm

private theorem pull_coords {F G : Finset (Finset (Fin m))} (e : Equiv.Perm (Fin m))
    (h : ∀ s, s ∈ F ↔ s.map e.toEmbedding ∈ G) {x : Fin m → ℝ} (hx : x ∈ locus G) :
    (fun i => x (e i)) ∈ locus F := by
  refine ⟨fun i => hx.1 _, (Equiv.sum_comp e x).trans hx.2.1, fun s hs => (h s).mpr (hx.2.2 _ ?_)⟩
  intro j hj
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
  exact hs i hi

private def reindex {F G : Finset (Finset (Fin m))} (e : Equiv.Perm (Fin m))
    (h : ∀ s, s ∈ F ↔ s.map e.toEmbedding ∈ G) : locus F ≃ₜ locus G where
  toFun x := ⟨fun i => x.val (e.symm i), pull_coords e.symm (fun s => by
    simpa [Finset.map_map] using (h (s.map e.symm.toEmbedding)).symm) x.property⟩
  invFun x := ⟨fun i => x.val (e i), pull_coords e h x.property⟩
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact (continuous_apply (e.symm i) : Continuous (fun x : Fin m → ℝ => x (e.symm i))).comp
      (continuous_subtype_val : Continuous (Subtype.val : locus F → (Fin m → ℝ)))
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact (continuous_apply (e i) : Continuous (fun x : Fin m → ℝ => x (e i))).comp
      (continuous_subtype_val : Continuous (Subtype.val : locus G → (Fin m → ℝ)))

/-- Every real algebra character of the sphere function ring is point evaluation. -/
private theorem eval_bijective (d : ℕ) :
    Function.Bijective (ContinuousMap.evalAlgHom (X := Sphere d) ℝ ℝ) := by
  constructor
  · intro x y h
    let f : C(Sphere d, ℝ) := ⟨fun z => dist z y, continuous_id.dist continuous_const⟩
    have H : f x = f y := DFunLike.congr_fun h f
    simpa [f] using H
  · intro χ
    let I := RingHom.ker χ.toRingHom
    have : I.IsMaximal := RingHom.ker_isMaximal_of_surjective _ (fun r =>
      ⟨algebraMap ℝ _ r, χ.commutes r⟩)
    obtain ⟨x, hx⟩ := (ContinuousMap.ideal_isMaximal_iff I).mp inferInstance
    refine ⟨x, ?_⟩
    ext f
    change f x = χ f
    have h : f - algebraMap ℝ _ (χ f) ∈ I := by
      change χ (f - algebraMap ℝ _ (χ f)) = 0
      simp [χ.commutes]
    rw [← hx, ContinuousMap.mem_idealOfSet_compl_singleton] at h
    exact sub_eq_zero.mp h

private theorem joint_values {k d : ℕ} (F : Finset (Finset (Fin k))) :
    Nonempty (locus F ≃ₜ Sphere d) ↔ ∃ f : Fin k → C(Sphere d, ℝ),
      let v := fun χ : C(Sphere d, ℝ) →ₐ[ℝ] ℝ => fun i => χ (f i)
      Function.Injective v ∧ Set.range v = locus F := by
  classical
  let ev := ContinuousMap.evalAlgHom (X := Sphere d) ℝ ℝ
  have hev : Function.Bijective ev := eval_bijective d
  constructor
  · rintro ⟨h⟩
    let f : Fin k → C(Sphere d, ℝ) := fun i =>
      ⟨fun p => (h.symm p).val i,
        (continuous_apply i).comp (continuous_subtype_val.comp h.symm.continuous)⟩
    refine ⟨f, ?_, ?_⟩
    · intro a b hab
      obtain ⟨p, rfl⟩ := hev.surjective a
      obtain ⟨q, rfl⟩ := hev.surjective b
      exact congrArg ev (h.symm.injective (Subtype.ext hab))
    · ext x
      constructor
      · rintro ⟨a, rfl⟩
        obtain ⟨p, rfl⟩ := hev.surjective a
        exact (h.symm p).property
      · intro hx
        refine ⟨ev (h ⟨x, hx⟩), ?_⟩
        change (h.symm (h ⟨x, hx⟩)).val = x
        simp
  · rintro ⟨f, hinj, hr⟩
    let g : Sphere d → locus F := fun p => ⟨fun i => f i p, hr ▸ ⟨ev p, rfl⟩⟩
    have hg : Function.Bijective g := by
      constructor
      · intro p q h
        exact hev.injective (hinj (congrArg Subtype.val h))
      · rintro ⟨x, hx⟩
        obtain ⟨a, ha⟩ := hr.symm ▸ hx
        obtain ⟨p, rfl⟩ := hev.surjective a
        exact ⟨p, Subtype.ext ha⟩
    let e := Equiv.ofBijective g hg
    have hc : Continuous e := Continuous.subtype_mk (continuous_pi fun i => (f i).continuous) _
    exact ⟨hc.homeoOfEquivCompactToT2.symm⟩

private theorem characterize (d : ℕ) :
    Nonempty (locus K.faces ≃ₜ Sphere d) ↔ sphereCriterion (FaceRing K) d := by
  constructor
  · intro h
    refine ⟨m, vertex K, vertex_optimal K, ?_⟩
    rw [solutions_eq, vertex_products]
    exact (joint_values K.faces).mp h
  · rintro ⟨k, y, hy, hf⟩
    have hk := Nat.le_antisymm (hy.2.1 m (vertex K) (generators K)) (generator_bound K y hy.1)
    subst k
    obtain ⟨e, he⟩ := recover K y hy
    simp only [solutions_eq] at hf
    obtain ⟨g⟩ := (joint_values (products y)).mpr hf
    exact ⟨(reindex e he).trans g⟩

end OMA.S_mo_396873

theorem OMA.solution : type_of% @OMA.S_mo_396873.main :=
  fun _ d K => OMA.S_mo_396873.characterize K d
