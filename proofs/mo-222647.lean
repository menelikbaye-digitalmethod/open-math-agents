import OMAStatements.S_mo_222647

namespace ZetaAux

open OMA.S_mo_222647 Set Topology
open scoped ContDiff Manifold

theorem cont_ext {n m : ℕ} (U : Set (E n)) (f : U → E m) (h : HasLocalContExt U f) :
    HasNbhdContExt U f := by
  classical
  choose! Ω hΩo hxΩ F hFc hFf using h
  set W : Set (E n) := ⋃ x ∈ U, Ω x with hW
  have hWo : IsOpen W := isOpen_biUnion fun x hx => hΩo x hx
  have hUW : U ⊆ W := fun x hx => mem_biUnion hx (hxΩ x hx)
  let t : W → Set (E m) := fun w => ⋂ (h : (w : E n) ∈ U), {f ⟨w, h⟩}
  have ht : ∀ w, Convex ℝ (t w) := fun w => convex_iInter fun _ => convex_singleton _
  have hloc : ∀ w : W, ∃ V ∈ 𝓝 w, ∃ g : W → E m, ContinuousOn g V ∧ ∀ y ∈ V, g y ∈ t y := by
    intro w
    obtain ⟨x, hxU, hwx⟩ := mem_iUnion₂.1 w.2
    refine ⟨Subtype.val ⁻¹' Ω x, ((hΩo x hxU).preimage continuous_subtype_val).mem_nhds hwx,
      fun y => F x y, ?_, ?_⟩
    · exact (hFc x hxU).comp continuous_subtype_val.continuousOn (fun y hy => hy)
    · intro y hy
      exact mem_iInter.2 fun hyU => by simpa using hFf x hxU ⟨y, hyU⟩ hy
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local ht hloc
  refine ⟨W, hWo, hUW, fun e => if h : e ∈ W then g ⟨e, h⟩ else 0, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert g.continuous using 1
    funext ⟨e, he⟩
    simp [he]
  · intro y
    have hyW : (y : E n) ∈ W := hUW y.2
    have := mem_iInter.1 (hg ⟨y, hyW⟩) y.2
    simpa [hyW] using this

theorem smooth_ext {n m : ℕ} (U : Set (E n)) (f : U → E m) (h : IsSmooth U f) :
    HasNbhdSmoothExt U f := by
  classical
  choose! Ω hΩo hxΩ F hFc hFf using h
  set W : Set (E n) := ⋃ x ∈ U, Ω x with hW
  have hWo : IsOpen W := isOpen_biUnion fun x hx => hΩo x hx
  have hUW : U ⊆ W := fun x hx => mem_biUnion hx (hxΩ x hx)
  let W' : TopologicalSpace.Opens (E n) := ⟨W, hWo⟩
  have : LocallyCompactSpace W' := hWo.locallyCompactSpace
  let t : W' → Set (E m) := fun w => ⋂ (h : (w : E n) ∈ U), {f ⟨w, h⟩}
  have ht : ∀ w, Convex ℝ (t w) := fun w => convex_iInter fun _ => convex_singleton _
  have hloc : ∀ w : W', ∃ V ∈ 𝓝 w, ∃ g : W' → E m,
      ContMDiffOn 𝓘(ℝ, E n) 𝓘(ℝ, E m) (⊤ : ℕ∞) g V ∧ ∀ y ∈ V, g y ∈ t y := by
    intro w
    obtain ⟨x, hxU, hwx⟩ := mem_iUnion₂.1 w.2
    refine ⟨Subtype.val ⁻¹' Ω x, ((hΩo x hxU).preimage continuous_subtype_val).mem_nhds hwx,
      fun y => F x y, ?_, ?_⟩
    · intro y hy
      apply ContMDiffAt.contMDiffWithinAt
      rw [contMDiffAt_subtype_iff, contMDiffAt_iff_contDiffAt]
      exact (hFc x hxU).contDiffAt ((hΩo x hxU).mem_nhds hy)
    · intro y hy
      exact mem_iInter.2 fun hyU => by simpa using hFf x hxU ⟨y, hyU⟩ hy
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, E n) ht hloc
  refine ⟨W, hWo, hUW, fun e => if h : e ∈ W then g ⟨e, h⟩ else 0, ?_, ?_⟩
  · intro e he
    apply ContDiffAt.contDiffWithinAt
    rw [← contMDiffAt_iff_contDiffAt]
    have h1 := g.contMDiff ⟨e, he⟩
    have h2 : (g : W' → E m) = fun y : W' => (fun e => if h : e ∈ W then g ⟨e, h⟩ else 0) y := by
      funext ⟨y, hy⟩
      have hy' : y ∈ W := hy
      simp [hy']
    rw [h2] at h1
    exact (contMDiffAt_subtype_iff (U := W')
      (f := fun e => if h : e ∈ W then g ⟨e, h⟩ else 0) (x := ⟨e, he⟩)).1 h1
  · intro y
    have hyW : (y : E n) ∈ W := hUW y.2
    have := mem_iInter.1 (hg ⟨y, hyW⟩) y.2
    simpa [hyW] using this

end ZetaAux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_222647.main) := by
  rintro (⟨n, m, U, f, -, -, -, h1, h2⟩ | ⟨n, m, U, f, h1, h2⟩ | ⟨n, m, U, f, h1, h2, -⟩)
  · exact h2 (ZetaAux.cont_ext U f h1)
  · exact h2 (ZetaAux.smooth_ext U f h1)
  · exact h2 (ZetaAux.smooth_ext U f h1)
