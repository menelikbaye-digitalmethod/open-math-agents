import OMAStatements.S_mo_423898

/-!
Georgakopoulos's ambient extension theorem (arXiv:2208.11534, Theorem 1.1) applies
after adjoining infinity. In a stereographic chart, injective projections and
Tietze extension give the ambient homeomorphism by shears.
-/

open Function Set Topology
open scoped Polynomial

namespace OMA.Mo423898

noncomputable section

private abbrev E := EuclideanSpace ℝ (Fin 3)
private abbrev R3 := ℝ × ℝ × ℝ

private def coordinates : E ≃ₜ R3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.trans
    { toFun := fun x => (x 0, x 1, x 2)
      invFun := fun x => ![x.1, x.2.1, x.2.2]
      left_inv := by
        intro x
        funext i
        fin_cases i <;> rfl
      right_inv := by
        intro x
        rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by
        apply continuous_pi
        intro i
        fin_cases i <;> first | exact continuous_fst | exact continuous_snd.fst |
          exact continuous_snd.snd }

private theorem exists_outside {X : Type*} [Uncountable X] {K : Set X} (hK : K.Countable) :
    ∃ x, x ∉ K := by
  by_contra! h
  exact not_countable_univ (Set.eq_univ_of_forall h ▸ hK)

/-- The directions that identify two given distinct points are roots of a nonzero polynomial. -/
private theorem separating_shear {K : Set R3} (hK : K.Countable) :
    ∃ e : R3 ≃ₜ R3, Injective (fun x : K => (e x).1) := by
  classical
  let : Countable K := hK.to_subtype
  let D := {p : K × K // p.1 ≠ p.2}
  let P (p : D) : ℝ[X] :=
    Polynomial.monomial 0 ((p.1.1 : R3).1 - (p.1.2 : R3).1) +
      Polynomial.monomial 1 ((p.1.1 : R3).2.1 - (p.1.2 : R3).2.1) +
      Polynomial.monomial 2 ((p.1.1 : R3).2.2 - (p.1.2 : R3).2.2)
  have hP (p : D) : P p ≠ 0 := by
    intro hp
    apply p.2
    apply Subtype.ext
    apply Prod.ext
    · have h := congrArg (fun q : ℝ[X] => q.coeff 0) hp
      simpa [P, Polynomial.coeff_monomial, sub_eq_zero] using h
    · apply Prod.ext
      · have h := congrArg (fun q : ℝ[X] => q.coeff 1) hp
        simpa [P, Polynomial.coeff_monomial, sub_eq_zero] using h
      · have h := congrArg (fun q : ℝ[X] => q.coeff 2) hp
        simpa [P, Polynomial.coeff_monomial, sub_eq_zero] using h
  obtain ⟨t, ht⟩ := exists_outside
    (countable_iUnion fun p : D => ((P p).rootSet_finite ℝ).countable)
  let e : R3 ≃ₜ R3 :=
    { toFun := fun x => (x.1 + t * x.2.1 + t ^ 2 * x.2.2, x.2)
      invFun := fun x => (x.1 - t * x.2.1 - t ^ 2 * x.2.2, x.2)
      left_inv := by
        intro x
        apply Prod.ext
        · dsimp
          ring
        · rfl
      right_inv := by
        intro x
        apply Prod.ext
        · dsimp
          ring
        · rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨e, fun x y h => ?_⟩
  by_contra hne
  let p : D := ⟨(x, y), hne⟩
  apply ht (mem_iUnion.mpr ⟨p, ?_⟩)
  rw [Polynomial.mem_rootSet_of_ne (hP p)]
  change (x : R3).1 + t * (x : R3).2.1 + t ^ 2 * (x : R3).2.2 =
    (y : R3).1 + t * (y : R3).2.1 + t ^ 2 * (y : R3).2.2 at h
  simp [P, p]
  linear_combination h

private def shear (g : C(ℝ, ℝ × ℝ)) : R3 ≃ₜ R3 where
  toFun x := (x.1, x.2 + g x.1)
  invFun x := (x.1, x.2 - g x.1)
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def swap : R3 ≃ₜ R3 where
  toFun x := (x.2.1, x.1, x.2.2)
  invFun x := (x.2.1, x.1, x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- After choosing injective coordinates, two Tietze extensions give successive shears. -/
private theorem extend_compact {K L : Set R3} (hK : IsCompact K)
    (cK : K.Countable) (cL : L.Countable) (f : K ≃ₜ L) :
    ∃ H : R3 ≃ₜ R3, ∀ x : K, H x = f x := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨eK, heK⟩ := separating_shear cK
  obtain ⟨eL, heL⟩ := separating_shear cL
  let u (x : K) := eK x
  let v (x : K) := eL (f x)
  have hu : Continuous u := eK.continuous.comp continuous_subtype_val
  have hv : Continuous v := eL.continuous.comp (continuous_subtype_val.comp f.continuous)
  have hi : IsClosedEmbedding (fun x : K => (u x).1) :=
    hu.fst.isClosedEmbedding heK
  have hj : IsClosedEmbedding (fun x : K => (v x).1) :=
    hv.fst.isClosedEmbedding (heL.comp f.injective)
  let a : C(K, ℝ × ℝ) :=
    ⟨fun x => ((v x).1 - (u x).2.1, (v x).2.2 - (u x).2.2), by fun_prop⟩
  let b : C(K, ℝ × ℝ) :=
    ⟨fun x => ((v x).2.1 - (u x).1, 0), by fun_prop⟩
  obtain ⟨g, hg⟩ := a.exists_extension' hi
  obtain ⟨j, hj'⟩ := b.exists_extension' hj
  refine ⟨eK.trans ((shear g).trans (swap.trans ((shear j).trans eL.symm))), fun x => ?_⟩
  have hgx : g (u x).1 = ((v x).1 - (u x).2.1, (v x).2.2 - (u x).2.2) :=
    congrFun hg x
  have hjx : j (v x).1 = ((v x).2.1 - (u x).1, 0) :=
    congrFun hj' x
  have hs : shear g (u x) = ((u x).1, (v x).1, (v x).2.2) := by
    change ((u x).1, (u x).2 + g (u x).1) = _
    rw [hgx]
    apply Prod.ext
    · rfl
    · apply Prod.ext <;> simp
  apply eL.injective
  change eL (eL.symm (shear j (swap (shear g (u x))))) = v x
  rw [eL.apply_symm_apply, hs]
  change ((v x).1, ((u x).1, (v x).2.2) + j (v x).1) = v x
  rw [hjx]
  simp

private def adjoinInfinity (A : Set E) : Set (OnePoint E) :=
  insert OnePoint.infty (OnePoint.some '' A)

@[simp] private theorem coe_mem_adjoinInfinity {A : Set E} {x : E} :
    (x : OnePoint E) ∈ adjoinInfinity A ↔ x ∈ A := by
  simp [adjoinInfinity, OnePoint.some_eq_iff]

private theorem adjoinInfinity_closed {A : Set E} (hA : IsClosed A) :
    IsClosed (adjoinInfinity A) := by
  apply (OnePoint.isClosed_iff_of_mem (mem_insert _ _)).2
  convert hA using 1
  ext x
  exact coe_mem_adjoinInfinity

private theorem adjoinInfinity_countable {A : Set E} (hA : A.Countable) :
    (adjoinInfinity A).Countable :=
  (hA.image OnePoint.some).insert _

/-- Adjoining the ambient point at infinity to a closed set gives its one-point compactification. -/
private def liftSet {A : Set E} (hA : IsClosed A) :
    OnePoint A ≃ₜ adjoinInfinity A := by
  letI : CompactSpace (adjoinInfinity A) :=
    isCompact_iff_compactSpace.mp (adjoinInfinity_closed hA).isCompact
  let p : adjoinInfinity A := ⟨OnePoint.infty, mem_insert _ _⟩
  let j (x : A) : adjoinInfinity A := ⟨(x.1 : OnePoint E), coe_mem_adjoinInfinity.mpr x.2⟩
  have hj : IsEmbedding j :=
    (OnePoint.isOpenEmbedding_coe.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict _ _
  refine OnePoint.equivOfIsEmbeddingOfRangeEq p j hj ?_
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact fun h => OnePoint.coe_ne_infty y.1 (congrArg Subtype.val h)
  · intro hx
    have hx' : x.1 ≠ OnePoint.infty := fun h => hx (Subtype.ext h)
    obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.mp hx'
    have hmem : (y : OnePoint E) ∈ adjoinInfinity A := hy ▸ x.2
    exact ⟨⟨y, coe_mem_adjoinInfinity.mp hmem⟩, Subtype.ext hy⟩

/-- A stereographic chart puts the chosen point at infinity. -/
private theorem stereographicCompactification (p : OnePoint E) :
    ∃ d : OnePoint R3 ≃ₜ OnePoint E, d OnePoint.infty = p := by
  let s : OnePoint E ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    onePointEquivSphereOfFinrankEq (by simp [finrank_euclideanSpace])
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨by simp [finrank_euclideanSpace]⟩
  let chart := stereographic' 3 (s p)
  have htarget : chart.symm.source = univ := stereographic'_target _
  have hrange : range chart.symm = {s p}ᶜ := by
    rw [← image_univ, ← htarget, chart.symm.image_source_eq_target]
    exact stereographic'_source _
  have hj : IsEmbedding (chart.symm ∘ coordinates.symm) :=
    (chart.symm.isOpenEmbedding htarget).isEmbedding.comp coordinates.symm.isEmbedding
  have hr : range (chart.symm ∘ coordinates.symm) = {s p}ᶜ := by
    rw [range_comp, coordinates.symm.surjective.range_eq, image_univ, hrange]
  let d := OnePoint.equivOfIsEmbeddingOfRangeEq (s p) _ hj hr
  exact ⟨d.trans s.symm, by simp [d]⟩

private def complementHomeo (A : Set E) : (Aᶜ : Set E) ≃ₜ ↥((adjoinInfinity A)ᶜ) := by
  have h : (adjoinInfinity A)ᶜ ⊆ range OnePoint.some := by
    rw [← OnePoint.compl_infty]
    exact compl_subset_compl.mpr (singleton_subset_iff.mpr (mem_insert _ _))
  have hpre : OnePoint.some ⁻¹' (adjoinInfinity A)ᶜ = Aᶜ := by
    ext x
    simp
  exact (Homeomorph.setCongr hpre.symm).trans
    (OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphOfSubsetRange h)

private theorem solve (A B : Set E) (hA : IsClosed A) (hB : IsClosed B)
    (cA : A.Countable) (cB : B.Countable) (f : A ≃ₜ B) :
    Nonempty ((Aᶜ : Set E) ≃ₜ (Bᶜ : Set E)) := by
  let : Uncountable E :=
    (show Injective (fun t : ℝ => coordinates.symm (t, 0, 0)) from
      fun x y h => congrArg Prod.fst (coordinates.symm.injective h)).uncountable
  obtain ⟨p, hp⟩ := exists_outside (cA.union cB)
  obtain ⟨d, hd⟩ := stereographicCompactification (p : OnePoint E)
  let X := adjoinInfinity A
  let Y := adjoinInfinity B
  let j : R3 → OnePoint E := d ∘ OnePoint.some
  have hj : IsEmbedding j := d.isEmbedding.comp OnePoint.isOpenEmbedding_coe.isEmbedding
  have hr : range j = {(p : OnePoint E)}ᶜ := by
    rw [show j = d ∘ OnePoint.some from rfl, range_comp, ← OnePoint.compl_infty,
      image_compl_eq d.bijective, image_singleton, hd]
  have hX : X ⊆ range j := by
    rw [hr]
    intro x hx hx'
    have hxp : x = (p : OnePoint E) := hx'
    exact hp (Or.inl (coe_mem_adjoinInfinity.mp (hxp ▸ hx)))
  have hY : Y ⊆ range j := by
    rw [hr]
    intro y hy hy'
    have hyp : y = (p : OnePoint E) := hy'
    exact hp (Or.inr (coe_mem_adjoinInfinity.mp (hyp ▸ hy)))
  let K := j ⁻¹' X
  let L := j ⁻¹' Y
  let eK : K ≃ₜ X := hj.homeomorphOfSubsetRange hX
  let eL : L ≃ₜ Y := hj.homeomorphOfSubsetRange hY
  let F : X ≃ₜ Y := (liftSet hA).symm.trans (f.onePointCongr.trans (liftSet hB))
  let F' : K ≃ₜ L := eK.trans (F.trans eL.symm)
  have hK : IsCompact K := hj.isCompact_iff.mpr (by
    rw [show K = j ⁻¹' X from rfl, image_preimage_eq_of_subset hX]
    exact (adjoinInfinity_closed hA).isCompact)
  have cK : K.Countable := (adjoinInfinity_countable cA).preimage hj.injective
  have cL : L.Countable := (adjoinInfinity_countable cB).preimage hj.injective
  obtain ⟨H, hH⟩ := extend_compact hK cK cL F'
  have himage : H '' K = L := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hH ⟨y, hy⟩ ▸ (F' ⟨y, hy⟩).2
    · intro hx
      obtain ⟨y, hy⟩ := F'.surjective ⟨x, hx⟩
      exact ⟨y, y.2, (hH y).trans (congrArg Subtype.val hy)⟩
  let G := d.symm.trans (H.onePointCongr.trans d)
  have hG : G '' X = Y := calc
    G '' X = G '' (j '' K) := by rw [show K = j ⁻¹' X from rfl, image_preimage_eq_of_subset hX]
    _ = j '' (H '' K) := by
      rw [← image_comp, ← image_comp]
      congr 1
      funext x
      change d (H.onePointCongr (d.symm (d (x : OnePoint R3)))) = d (↑(H x))
      rw [d.symm_apply_apply]
      rfl
    _ = Y := by rw [himage, show L = j ⁻¹' Y from rfl, image_preimage_eq_of_subset hY]
  have hGc : G '' Xᶜ = Yᶜ := by rw [image_compl_eq G.bijective, hG]
  exact ⟨(complementHomeo A).trans ((G.image Xᶜ).trans
    ((Homeomorph.setCongr hGc).trans (complementHomeo B).symm))⟩

end

end OMA.Mo423898

theorem OMA.solution : type_of% @OMA.S_mo_423898.main := by
  intro A B hA hB cA cB ⟨f⟩
  exact OMA.Mo423898.solve A B hA hB cA cB f
