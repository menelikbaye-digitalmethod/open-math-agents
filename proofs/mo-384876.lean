import OMAStatements.S_mo_384876
import Mathlib
open Set OMA.S_mo_384876

theorem OMA.solution : type_of% @OMA.S_mo_384876.main := by
  intro X Y _ _ mx dx my dy a b _ _ _ _ K L _ _ _ _ _ _ A B f
  letI : UniformSpace X := UniformSpace.comap (coords a) inferInstance
  letI : UniformSpace Y := UniformSpace.comap (coords b) inferInstance
  constructor
  · rintro ⟨F, hc, he, hb⟩
    constructor
    · apply B.martin.uniformContinuous_iff.mpr
      have eq : B.vertex ∘ f = F ∘ A.vertex := funext fun x => (he x).symm
      rw [eq]
      exact (CompactSpace.uniformContinuous_of_continuous hc).comp A.martin.uniformContinuous
    · intro y
      let s := F ⁻¹' {B.vertex y}
      have hs : IsCompact s := (isClosed_singleton.preimage hc).isCompact
      have hv : s ⊆ range A.vertex := by
        intro z hz
        by_contra h
        exact hb h ⟨y, (show F z = B.vertex y from hz).symm⟩
      have hf := hs.finite (isDiscrete_iff_forall_exists_isOpen.mpr (by
        intro z hz
        obtain ⟨x, rfl⟩ := hv hz
        exact ⟨_, A.isolated x, inter_eq_left.mpr (singleton_subset_iff.mpr hz)⟩))
      apply Set.Finite.of_finite_image (f := A.vertex) _ A.injective.injOn
      apply hf.subset
      rintro _ ⟨x, hx, rfl⟩
      change F (A.vertex x) = B.vertex y
      rw [he, show f x = y from hx]
  · rintro ⟨hu, hf⟩
    have h := B.martin.uniformContinuous_iff.mp hu
    let d := A.martin.isDenseInducing A.dense
    let F := d.extend (B.vertex ∘ f)
    have hc : Continuous F := (uniformContinuous_uniformly_extend A.martin A.dense h).continuous
    have he : ∀ x, F (A.vertex x) = B.vertex (f x) := d.extend_eq h.continuous
    refine ⟨F, hc, he, ?_⟩
    intro z hz hm
    obtain ⟨y, hy⟩ := hm
    let t := A.vertex '' (f ⁻¹' {y})
    have ht : IsClosed t := ((hf y).image A.vertex).isClosed
    have ho := ((B.isolated y).preimage hc).inter ht.isOpen_compl
    have hz' : z ∈ (F ⁻¹' {B.vertex y}) ∩ tᶜ := ⟨hy.symm, fun ⟨x, _, hx⟩ => hz ⟨x, hx⟩⟩
    obtain ⟨x, hx, hn⟩ := A.dense.exists_mem_open ho ⟨z, hz'⟩
    exact hn ⟨x, B.injective ((he x).symm.trans hx), rfl⟩
