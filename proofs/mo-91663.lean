import OMAStatements.S_mo_91663

namespace CechCounterexample

open CategoryTheory Simplicial Set Filter OMA.S_mo_91663
open scoped Topology

universe u

section Sections

variable {X ι : Type u} [TopologicalSpace X]

/-- The projection from an ordinary Čech realization to the covered space. -/
def projection (U : ι → Set X) : C(Realization (Cech U), X) := by
  let p : Cells (Cech U) → X := fun z ↦ z.2.1.2.1
  have hr : ∀ a b, RealizationRel (Cech U) a b → p a = p b := by
    intro _ _ h
    cases h
    rfl
  refine ⟨Quot.lift p hr, continuous_quot_lift hr ?_⟩
  apply continuous_sigma_iff.mpr
  intro n
  have h : Continuous (fun z : CechLevel U n ↦ z.2.1) :=
    continuous_sigma_iff.mpr (fun _ ↦ continuous_subtype_val)
  exact h.comp continuous_fst

variable [LinearOrder ι] (ρ : PartitionOfUnity ι X univ)

private def degree (s : Finset ι) : SimplexCategory := ⦋s.card - 1⦌

private def enumeration (s : Finset ι) (hs : s.Nonempty) :
    Fin ((degree s).len + 1) ≃o s :=
  s.orderIsoOfFin (by change s.card = s.card - 1 + 1; exact (Nat.sub_add_cancel (Finset.card_pos.mpr hs)).symm)

private noncomputable def weights (s : Finset ι) (hs : s.Nonempty) (x : X)
    (h : ρ.finsupport x ⊆ s) : stdSimplex ℝ (Fin ((degree s).len + 1)) :=
  ⟨fun i ↦ ρ (enumeration s hs i) x, by
    refine ⟨fun i ↦ ρ.nonneg _ _, ?_⟩
    calc
      _ = ∑ i : s, ρ i x := (enumeration s hs).toEquiv.sum_comp (fun i : s ↦ ρ i x)
      _ = ∑ i ∈ s, ρ i x := (Finset.sum_subtype (p := fun i ↦ i ∈ s) s (fun _ ↦ Iff.rfl) (fun i ↦ ρ i x)).symm
      _ = 1 := ρ.sum_finsupport' (mem_univ _) h⟩

private noncomputable def patchPoint (U : ι → Set X) (s : Finset ι) (hs : s.Nonempty)
    (x : X) (hx : x ∈ FiniteIntersection U s) (h : ρ.finsupport x ⊆ s) :
    Realization (Cech U) :=
  Quot.mk _ ⟨degree s, ⟨fun i ↦ enumeration s hs i, x,
    fun i ↦ hx _ (enumeration s hs i).2⟩, weights ρ s hs x h⟩

private theorem patchPoint_eq_of_subset (U : ι → Set X) {s t : Finset ι}
    (hs : s.Nonempty) (ht : t.Nonempty) (hst : s ⊆ t) (x : X)
    (hx : x ∈ FiniteIntersection U t) (h : ρ.finsupport x ⊆ s) :
    patchPoint ρ U s hs x (fun i hi ↦ hx i (hst hi)) h =
      patchPoint ρ U t ht x hx (h.trans hst) := by
  classical
  let e := enumeration s hs
  let e' := enumeration t ht
  let f : degree s ⟶ degree t := SimplexCategory.Hom.mk
    ⟨fun i ↦ e'.symm ⟨e i, hst (e i).2⟩,
      fun _ _ hij ↦ e'.symm.monotone (e.monotone hij)⟩
  have hf (i) : e' (f i) = ⟨e i, hst (e i).2⟩ := e'.apply_symm_apply _
  have hi : Function.Injective (fun i ↦ f i) := by
    intro a b hab
    apply e.injective
    apply Subtype.ext
    exact congrArg (fun y : t ↦ (y : ι)) ((hf a).symm.trans ((congrArg e' hab).trans (hf b)))
  have hw : stdSimplex.map f (weights ρ s hs x h) =
      weights ρ t ht x (h.trans hst) := by
    apply Subtype.ext
    funext j
    change FunOnFinite.linearMap ℝ ℝ (fun i ↦ f i) (weights ρ s hs x h).1 j = _
    rw [FunOnFinite.linearMap_apply_apply]
    by_cases hj : ∃ i, f i = j
    · obtain ⟨i, rfl⟩ := hj
      have hfilt : Finset.univ.filter (fun a ↦ f a = f i) = {i} := by
        ext a
        simp [hi.eq_iff]
      rw [hfilt, Finset.sum_singleton]
      change ρ (e i) x = ρ (e' (f i)) x
      rw [hf]
    · have hfilt : Finset.univ.filter (fun a ↦ f a = j) = ∅ := by
        ext a
        simp [show ¬ f a = j from fun ha ↦ hj ⟨a, ha⟩]
      rw [hfilt, Finset.sum_empty]
      change 0 = ρ (e' j) x
      by_contra hn
      have hm : (e' j : ι) ∈ s := h ((ρ.mem_finsupport x).2 (Ne.symm hn))
      apply hj
      refine ⟨e.symm ⟨e' j, hm⟩, ?_⟩
      apply e'.injective
      rw [hf, e.apply_symm_apply]
  let z : (Cech U).obj (Opposite.op (degree t)) :=
    ⟨fun i ↦ e' i, x, fun i ↦ hx _ (e' i).2⟩
  have hz : (Cech U).map f.op z =
      ⟨fun i ↦ e i, x, fun i ↦ hx _ (hst (e i).2)⟩ := by
    have he : (fun i ↦ (e' (f i) : ι)) = fun i ↦ (e i : ι) := by
      funext i
      exact congrArg Subtype.val (hf i)
    change Sigma.mk (fun i ↦ (e' (f i) : ι)) _ = Sigma.mk (fun i ↦ (e i : ι)) _
    apply Sigma.ext he
    apply (Subtype.heq_iff_coe_eq (fun y ↦ ?_)).mpr
    · rfl
    · change (∀ j, y ∈ U (e' (f j))) ↔ (∀ j, y ∈ U (e j))
      exact Iff.of_eq (congrArg (fun k : Fin ((degree s).len + 1) → ι ↦ ∀ j, y ∈ U (k j)) he)
  have eq := Quot.sound (RealizationRel.operatorRelation f z (weights ρ s hs x h))
  rw [hw, hz] at eq
  exact eq

/-- A subordinate partition of unity gives a continuous section of the projection. -/
theorem exists_section [NormalSpace X] [ParacompactSpace X] (U : ι → Set X)
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i) :
    ∃ s : C(X, Realization (Cech U)), (projection U).comp s = ContinuousMap.id X := by
  classical
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U ho
    (fun x _ ↦ Set.mem_iUnion.mpr (hc x))
  have hn (x : X) : (ρ.finsupport x).Nonempty := by
    obtain ⟨i, hi⟩ := ρ.exists_pos (mem_univ x)
    exact ⟨i, (ρ.mem_finsupport x).2 hi.ne'⟩
  have hmem (x : X) : x ∈ FiniteIntersection U (ρ.finsupport x) :=
    fun i hi ↦ hρ i (subset_closure ((ρ.mem_finsupport x).1 hi))
  let s : X → Realization (Cech U) :=
    fun x ↦ patchPoint ρ U (ρ.finsupport x) (hn x) x (hmem x) Finset.Subset.rfl
  have hcont : Continuous s := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨t, N, hN, hNU, hNt⟩ := PartitionOfUnity.exists_finset_nhds_support_subset hρ ho x
    have hm (y : N) : y.1 ∈ FiniteIntersection U t :=
      fun i hi ↦ Set.mem_iInter₂.mp (hNU y.2) i hi
    have hs (y : N) : ρ.finsupport y.1 ⊆ t :=
      fun i hi ↦ hNt _ y.2 ((ρ.mem_finsupport y.1).1 hi)
    have ht : t.Nonempty := (hn x).mono (hs ⟨x, mem_of_mem_nhds hN⟩)
    let p : N → Realization (Cech U) :=
      fun y ↦ patchPoint ρ U t ht y.1 (hm y) (hs y)
    have hp : Continuous p := by
      apply continuous_quot_mk.comp
      apply continuous_sigmaMk.comp
      apply Continuous.prodMk
      · exact continuous_sigmaMk.comp (continuous_subtype_val.subtype_mk _)
      · exact Continuous.subtype_mk (continuous_pi fun _ ↦
          (ContinuousMap.continuous _).comp continuous_subtype_val) _
    have he : ContinuousOn s N := continuousOn_iff_continuous_domRestrict.mpr (by
      convert hp using 1
      funext y
      exact patchPoint_eq_of_subset ρ U (hn y.1) ht (hs y) y.1 (hm y) Finset.Subset.rfl)
    exact (he x (mem_of_mem_nhds hN)).continuousAt hN
  exact ⟨⟨s, hcont⟩, by ext x; simp [projection, s, patchPoint]⟩


end Sections

private abbrev CircleBase := AddCircle (1 : ℝ)
private abbrev CircleSpace := ULift.{u} CircleBase
private abbrev Labels (n : ℕ) := ULift.{u} (Fin n)
private abbrev q : ℝ → CircleBase := (↑)
private abbrev downCircle : CircleSpace.{u} ≃ₜ CircleBase := Homeomorph.ulift

private theorem q_eq_iff (x y : ℝ) : q x = q y ↔ ∃ k : ℤ, (k : ℝ) = x - y := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  simp [zsmul_eq_mul]

private noncomputable def leftEndpoint {n : ℕ} (w : ℝ) (i : Fin n) : ℝ := ((i.val : ℝ) + 1 / 2) / n - w / 2

private def arcInterval {n : ℕ} (w : ℝ) (i : Fin n) : Set ℝ :=
  Ioo (leftEndpoint w i) (leftEndpoint w i + w)

private def arcs {n : ℕ} (w : ℝ) (i : Labels.{u} n) : Set CircleSpace.{u} :=
  downCircle ⁻¹' (q '' arcInterval w i.down)

private theorem arcs_open {n : ℕ} (w : ℝ) (i : Labels.{u} n) : IsOpen (arcs w i) :=
  ((AddCircle.isCoveringMap_coe (1 : ℝ)).isOpenMap _ isOpen_Ioo).preimage downCircle.continuous

private theorem arcs_cover {n : ℕ} (w : ℝ) (hw : 1 < (n : ℝ) * w) (x : CircleSpace.{u}) :
    ∃ i : Labels.{u} n, x ∈ arcs w i := by
  have hn : 0 < (n : ℝ) := by
    by_contra! h
    have hz : (n : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg n)
    rw [hz, zero_mul] at hw
    linarith
  have hr : 1 / (n : ℝ) < w := (div_lt_iff₀ hn).mpr (by simpa [mul_comm] using hw)
  obtain ⟨t, ht, he⟩ := AddCircle.eq_coe_Ico (downCircle x)
  have ht0 : 0 ≤ t * n := mul_nonneg ht.1 hn.le
  have htn : t * n < (n : ℝ) := by
    simpa using (mul_lt_mul_of_pos_right ht.2 hn)
  let k := ⌊t * (n : ℝ)⌋₊
  have hk : k < n := (Nat.floor_lt ht0).2 htn
  let i : Fin n := ⟨k, hk⟩
  refine ⟨⟨i⟩, t, ?_, he⟩
  have hlo : (k : ℝ) / n ≤ t := (div_le_iff₀ hn).mpr (Nat.floor_le ht0)
  have hhi : t < ((k : ℝ) + 1) / n := (lt_div_iff₀ hn).mpr (Nat.lt_floor_add_one _)
  change leftEndpoint w i < t ∧ t < leftEndpoint w i + w
  unfold leftEndpoint
  change ((k : ℝ) + 1 / 2) / n - w / 2 < t ∧ t < ((k : ℝ) + 1 / 2) / n - w / 2 + w
  rw [add_div] at hhi
  rw [add_div]
  have hh : (1 / 2 : ℝ) / n = (1 / (n : ℝ)) / 2 := by ring
  rw [hh]
  constructor <;> linarith

private theorem same_shift {a b x x' y y' : ℝ}
    (hx : x ∈ Ioo a (a + 1 / 2)) (hx' : x' ∈ Ioo a (a + 1 / 2))
    (hy : y ∈ Ioo b (b + 1 / 2)) (hy' : y' ∈ Ioo b (b + 1 / 2))
    (h : q x = q y) (h' : q x' = q y') : x - y = x' - y' := by
  obtain ⟨k, hk⟩ := (q_eq_iff _ _).mp h
  obtain ⟨k', hk'⟩ := (q_eq_iff _ _).mp h'
  have hlo : (-1 : ℝ) < ((k - k' : ℤ) : ℝ) := by
    push_cast
    linarith [hx.1, hx'.2, hy'.1, hy.2]
  have hhi : ((k - k' : ℤ) : ℝ) < 1 := by
    push_cast
    linarith [hx.2, hx'.1, hy.1, hy'.2]
  have hlo' : -1 < k - k' := by exact_mod_cast hlo
  have hhi' : k - k' < 1 := by exact_mod_cast hhi
  have he : k = k' := by omega
  rw [he, hk'] at hk
  exact hk.symm

private theorem arc_intersection {n : ℕ} (s : Finset (Labels.{u} n)) (hs : s.Nonempty)
    (h : (FiniteIntersection (arcs (1 / 2)) s).Nonempty) :
    ContractibleSpace (FiniteIntersection (arcs (1 / 2)) s) := by
  classical
  obtain ⟨i, hi⟩ := hs
  obtain ⟨x, hx⟩ := h
  obtain ⟨t, ht, htq⟩ := hx i hi
  have hy (j : s) : ∃ v ∈ arcInterval (1 / 2) j.1.down, q v = q t := by
    obtain ⟨v, hv, he⟩ := hx j.1 j.2
    exact ⟨v, hv, he.trans htq.symm⟩
  choose v hv hq using hy
  let a (j : s) := leftEndpoint (1 / 2) j.1.down + (t - v j)
  let S : Set ℝ := arcInterval (1 / 2) i.down ∩ ⋂ j : s, Ioo (a j) (a j + 1 / 2)
  have hc : Convex ℝ S := convex_Ioo .. |>.inter (convex_iInter fun j ↦ convex_Ioo ..)
  have hqv (j : s) (z : ℝ) : q (z - (t - v j)) = q z := by
    change ((z - (t - v j) : ℝ) : CircleBase) = (z : CircleBase)
    rw [AddCircle.coe_sub, AddCircle.coe_sub]
    have eq : (v j : CircleBase) = (t : CircleBase) := hq j
    rw [eq, sub_self, sub_zero]
  have hS : S.Nonempty := by
    refine ⟨t, ht, Set.mem_iInter.mpr fun j ↦ ?_⟩
    have hj := hv j
    exact ⟨by dsimp [a]; linarith [hj.1], by dsimp [a]; linarith [hj.2]⟩
  have him : ((downCircle.symm ∘ q) '' S) = FiniteIntersection (arcs (1 / 2)) s := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩ j hj
      let j' : s := ⟨j, hj⟩
      have hj' := Set.mem_iInter.mp hz.2 j'
      refine ⟨z - (t - v j'), ?_, ?_⟩
      · exact ⟨by dsimp [a, j'] at *; linarith [hj'.1],
          by dsimp [a, j'] at *; linarith [hj'.2]⟩
      · simpa only [Function.comp_apply, Homeomorph.apply_symm_apply] using hqv j' z
    · intro hy
      obtain ⟨z, hz, hzy⟩ := hy i hi
      refine ⟨z, ⟨hz, Set.mem_iInter.mpr fun j ↦ ?_⟩, downCircle.symm_apply_eq.mpr hzy⟩
      obtain ⟨r, hr, hrq⟩ := hy j.1 j.2
      have hshift := same_shift hz ht hr (hv j) (hzy.trans hrq.symm) (hq j).symm
      exact ⟨by dsimp [a]; linarith [hr.1], by dsimp [a]; linarith [hr.2]⟩
  let a₀ := leftEndpoint (1 / 2) i.down
  let e := AddCircle.openPartialHomeomorphCoe (1 : ℝ) a₀
  have he : S ⊆ e.source := by
    intro z hz
    change a₀ < z ∧ z < a₀ + 1
    exact ⟨hz.1.1, by linarith [hz.1.2]⟩
  let e₁ : S ≃ₜ q '' S := e.homeomorphOfImageSubsetSource he rfl
  let e₂ : (q '' S) ≃ₜ (downCircle.symm '' (q '' S)) := downCircle.symm.image _
  rw [Set.image_comp] at him
  let : ContractibleSpace S := hc.contractibleSpace hS
  exact ((e₁.trans e₂).trans (Homeomorph.setCongr him)).symm.contractibleSpace

private theorem source_good : IsGoodCover (arcs.{u} (n := 3) (1 / 2)) := by
  classical
  refine ⟨arcs_open _, arcs_cover _ (by norm_num), ?_, ?_⟩
  · intro i
    have hn : (FiniteIntersection (arcs (1 / 2)) ({i} : Finset (Labels.{u} 3))).Nonempty :=
      ⟨downCircle.symm (q (leftEndpoint (1 / 2) i.down + 1 / 4)), by
        intro j hj
        obtain rfl := Finset.mem_singleton.mp hj
        exact ⟨_, ⟨by linarith, by linarith⟩, (downCircle.apply_symm_apply _).symm⟩⟩
    have h := arc_intersection _ (Finset.singleton_nonempty i) hn
    have he : FiniteIntersection (arcs (1 / 2)) ({i} : Finset (Labels.{u} 3)) = arcs (1 / 2) i := by
      ext x
      simp [FiniteIntersection]
    rwa [he] at h
  · intro s hs
    rcases (FiniteIntersection (arcs (1 / 2)) s).eq_empty_or_nonempty with he | hn
    · exact Or.inl he
    · exact Or.inr (arc_intersection _ hs hn)

private noncomputable def mark (i : Fin 4) : CircleSpace.{u} :=
  downCircle.symm (q ((i.val : ℝ) / 4))

private theorem mark_unique_in_arc (i j : Fin 4) (a : Labels.{u} 5)
    (hi : mark i ∈ arcs (1 / 4) a) (hj : mark j ∈ arcs (1 / 4) a) : i = j := by
  obtain ⟨x, hx, hxe⟩ := hi
  obtain ⟨y, hy, hye⟩ := hj
  rw [show downCircle (mark.{u} i) = q ((i.val : ℝ) / 4) from downCircle.apply_symm_apply _] at hxe
  rw [show downCircle (mark.{u} j) = q ((j.val : ℝ) / 4) from downCircle.apply_symm_apply _] at hye
  obtain ⟨k, hk⟩ := (q_eq_iff _ _).mp hxe
  obtain ⟨l, hl⟩ := (q_eq_iff _ _).mp hye
  let m : ℤ := (i.val : ℤ) - j.val + 4 * (k - l)
  have hm : (m : ℝ) = 4 * (x - y) := by dsimp [m]; push_cast; linarith
  have hlow : (-1 : ℝ) < (m : ℝ) := by rw [hm]; linarith [hx.1, hy.2]
  have hhigh : (m : ℝ) < 1 := by rw [hm]; linarith [hx.2, hy.1]
  have hlow' : -1 < m := by exact_mod_cast hlow
  have hhigh' : m < 1 := by exact_mod_cast hhigh
  apply Fin.ext
  have hii := i.isLt
  have hjj := j.isLt
  dsimp [m] at *
  omega


private def vertexAt (U : Labels.{u} 3 → Set CircleSpace.{u})
    (i : Labels.{u} 3) (x : U i) : CechLevel U ⦋0⦌ :=
  ⟨fun _ ↦ i, x.1, fun _ ↦ x.2⟩

private def vertexLabel {U : Labels.{u} 3 → Set CircleSpace.{u}}
    {V : Labels.{u} 5 → Set CircleSpace.{u}} (g : Cech U ⟶ Cech V)
    (i : Labels.{u} 3) (x : U i) : Labels.{u} 5 :=
  ((g.app (Opposite.op ⦋0⦌) (vertexAt U i x) : CechLevel V ⦋0⦌).1 0)

private theorem simplicial_image {U : Labels.{u} 3 → Set CircleSpace.{u}}
    {V : Labels.{u} 5 → Set CircleSpace.{u}} (hg : IsGoodCover U) (g : Cech U ⟶ Cech V) :
    ∃ l : Labels.{u} 3 → Labels.{u} 5,
      ∀ z : Realization (Cech U), ∃ i, projection V (realizeMap g z) ∈ V (l i) := by
  classical
  let point (i : Labels.{u} 3) : U i :=
    haveI := hg.contractible i
    Classical.choice (inferInstance : Nonempty (U i))
  let : TopologicalSpace (Labels.{u} 5) := ⊥
  let : DiscreteTopology (Labels.{u} 5) := ⟨rfl⟩
  have hv (i : Labels.{u} 3) (x : U i) : vertexLabel g i x = vertexLabel g i (point i) := by
    let : ContractibleSpace (U i) := hg.contractible i
    have h₁ : Continuous (vertexAt U i) :=
      continuous_sigmaMk.comp (continuous_subtype_val.subtype_mk _)
    have h₂ : Continuous (fun z : CechLevel V ⦋0⦌ ↦ z.1 0) :=
      continuous_sigma_iff.mpr fun _ ↦ continuous_const
    exact TotallyDisconnectedSpace.eq_of_continuous (vertexLabel g i)
      (h₂.comp ((g.app (Opposite.op ⦋0⦌)).hom.continuous.comp h₁)) x (point i)
  refine ⟨fun i ↦ vertexLabel g i (point i), fun z ↦ Quot.inductionOn z ?_⟩
  rintro ⟨n, c, t⟩
  let c' : CechLevel V n := g.app (Opposite.op n) c
  let d : ⦋0⦌ ⟶ n := SimplexCategory.Hom.mk ⟨fun _ ↦ 0, monotone_const⟩
  let i : Labels.{u} 3 := c.1 0
  let x : U i := ⟨c.2.1, c.2.2 0⟩
  have e := congrArg (fun k : (Cech U).obj (Opposite.op n) ⟶
    (Cech V).obj (Opposite.op ⦋0⦌) ↦ (k c : CechLevel V ⦋0⦌).1 0) (g.naturality d.op)
  change vertexLabel g i x = c'.1 0 at e
  refine ⟨i, ?_⟩
  change c'.2.1 ∈ V (vertexLabel g i (point i))
  rw [← hv i x, e]
  exact c'.2.2 0

private theorem omitted_mark (l : Labels.{u} 3 → Labels.{u} 5) :
    ∃ k : Fin 4, ∀ i, mark.{u} k ∉ arcs (1 / 4) (l i) := by
  classical
  by_contra! h
  choose i hi using h
  obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin 4 ↦ (i k).down) (by decide)
  have eq : i a = i b := ULift.down_injective he
  apply hab
  exact mark_unique_in_arc a b (l (i a)) (hi a) (by rw [eq]; exact hi b)

private theorem no_circle_lift (r : C(CircleSpace.{u}, ℝ))
    (hr : ∀ x, q (r x) = downCircle x) : False := by
  let cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  let c := r (downCircle.symm (q 0))
  have hc : q c = 0 := by
    simpa [c] using hr (downCircle.symm (q 0))
  let g₁ : ℝ → ℝ := r ∘ downCircle.symm ∘ q
  let g₂ : ℝ → ℝ := fun x ↦ x + c
  have eq : g₁ = g₂ := cov.eq_of_comp_eq
    (r.continuous.comp (downCircle.symm.continuous.comp cov.continuous))
    (continuous_id.add continuous_const)
    (by
      funext x
      change q (r (downCircle.symm (q x))) = ((x + c : ℝ) : CircleBase)
      rw [hr, Homeomorph.apply_symm_apply, AddCircle.coe_add]
      change q x = q x + q c
      rw [hc, add_zero])
    0 (by change c = 0 + c; rw [zero_add])
  have h01 : g₁ 1 = g₁ 0 := by
    change r (downCircle.symm ((1 : ℝ) : CircleBase)) =
      r (downCircle.symm ((0 : ℝ) : CircleBase))
    rw [AddCircle.coe_period, AddCircle.coe_zero]
  rw [eq] at h01
  change (1 : ℝ) + c = 0 + c at h01
  linarith

private theorem identity_not_homotopic_of_omitted (h : C(CircleSpace.{u}, CircleSpace.{u}))
    (a : ℝ) (ha : ∀ x, h x ≠ downCircle.symm (q a)) :
    ¬ (ContinuousMap.id CircleSpace.{u}).Homotopic h := by
  rintro ⟨H⟩
  let e := AddCircle.openPartialHomeomorphCoe (1 : ℝ) a
  have he (x : CircleSpace.{u}) : downCircle (h x) ∈ e.target := by
    change downCircle (h x) ≠ q a
    exact fun he ↦ ha x ((downCircle.toEquiv.eq_symm_apply).mpr he)
  let g : C(CircleSpace.{u}, ℝ) :=
    ⟨fun x ↦ e.symm (downCircle (h x)),
      e.continuousOn_invFun.comp_continuous (downCircle.continuous.comp h.continuous) he⟩
  let F : C(unitInterval × CircleSpace.{u}, CircleBase) :=
    (⟨downCircle, downCircle.continuous⟩ : C(CircleSpace.{u}, CircleBase)).comp H.symm.toContinuousMap
  have h₀ (x : CircleSpace.{u}) : F (0, x) = q (g x) := by
    change downCircle (H.symm (0, x)) = e (e.symm (downCircle (h x)))
    rw [H.symm.apply_zero, e.right_inv (he x)]
  let cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  let L := cov.liftHomotopy F g h₀
  let r : C(CircleSpace.{u}, ℝ) :=
    L.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _))
  apply no_circle_lift r
  intro x
  change q (L (1, x)) = downCircle x
  calc
    _ = F (1, x) := congr_fun (cov.liftHomotopy_lifts F g h₀) (1, x)
    _ = _ := by change downCircle (H.symm (1, x)) = _; rw [H.symm.apply_one]; rfl

end CechCounterexample

open CechCounterexample OMA.S_mo_91663 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_91663.main) := by
  intro H
  let U := arcs (n := 3) (1 / 2)
  let V := arcs (n := 5) (1 / 4)
  obtain ⟨s, hs⟩ := exists_section U (arcs_open _) source_good.covers
  obtain ⟨t, ht⟩ := exists_section V (arcs_open _) (arcs_cover _ (by norm_num))
  let f := t.comp (projection U)
  obtain ⟨g, hg⟩ := H CircleSpace (Labels 3) U source_good (Cech V) f
  obtain ⟨labels, hlabels⟩ := simplicial_image source_good g
  obtain ⟨k, hk⟩ := omitted_mark labels
  let h := ((projection V).comp (realizeMap g)).comp s
  have hom := ((ContinuousMap.Homotopic.refl (projection V)).comp hg).comp
    (ContinuousMap.Homotopic.refl s)
  have hleft : ((projection V).comp f).comp s = ContinuousMap.id CircleSpace := by
    rw [show f = t.comp (projection U) from rfl, ← ContinuousMap.comp_assoc, ht]
    simpa using hs
  rw [hleft] at hom
  apply identity_not_homotopic_of_omitted h ((k.val : ℝ) / 4) _ hom
  intro x hx
  obtain ⟨i, hi⟩ := hlabels (s x)
  change h x ∈ V (labels i) at hi
  rw [hx] at hi
  exact hk i hi

