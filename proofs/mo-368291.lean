import OMAStatements.S_mo_368291

open Filter Set Topology OMA.S_mo_368291
open scoped Uniformity SetRel

theorem OMA.solution : type_of% @OMA.S_mo_368291.main := by
  classical
  intro X t _ hbase
  let adm := @ClopenClasses X t
  let F : Filter (X × X) := {
    sets := {s | ∃ r, adm r ∧ relation r ⊆ s}
    univ_sets := ⟨⊤, fun _ => isClopen_univ, Set.subset_univ _⟩
    sets_of_superset := by
      rintro s v ⟨r, hr, h⟩ hv
      exact ⟨r, hr, h.trans hv⟩
    inter_sets := by
      rintro s v ⟨r, hr, h⟩ ⟨q, hq, g⟩
      exact ⟨r ⊓ q, fun x => (hr x).inter (hq x), fun p hp => ⟨h hp.1, g hp.2⟩⟩
  }
  let core : UniformSpace.Core X := .mk' F
    (by rintro s ⟨r, hr, h⟩ x; exact h (r.refl x))
    (by rintro s ⟨r, hr, h⟩; exact ⟨r, hr, fun p hp => h (r.symm hp)⟩)
    (by
      rintro s ⟨r, hr, h⟩
      exact ⟨relation r, ⟨r, hr, Subset.rfl⟩, fun p ⟨y, hxy, hyz⟩ => h (r.trans hxy hyz)⟩)
  letI u : UniformSpace X := .ofCore core
  have hb : (𝓤[u]).HasBasis adm relation := ⟨fun _ => Iff.rfl⟩
  have ht : u.toTopologicalSpace = t := by
    apply TopologicalSpace.ext_nhds
    intro x
    ext s
    rw [(nhds_basis_uniformity' hb).mem_iff, hbase.mem_nhds_iff]
    constructor
    · rintro ⟨r, hr, h⟩
      exact ⟨{y | r.r x y}, hr x, r.refl x, h⟩
    · rintro ⟨v, hv, hx, h⟩
      let r : Setoid X := Setoid.ker (fun x => x ∈ v)
      have hr : adm r := by
        intro z
        change @IsClopen X t {y | (z ∈ v) = (y ∈ v)}
        by_cases hz : z ∈ v
        · simpa [hz] using hv
        · have heq : {y | (z ∈ v) = (y ∈ v)} = vᶜ := by
            ext y
            simp [hz]
          rw [heq]
          exact hv.compl
      refine ⟨r, hr, ?_⟩
      intro y hy
      exact h (Eq.mp (show (x ∈ v) = (y ∈ v) from hy) hx)
  refine ⟨u, ht, hb, ?_⟩
  have hc (l : Ultrafilter X) : Cauchy (l : Filter X) ↔ @PartitionPrime X t l := by
    rw [hb.cauchy_iff]
    constructor
    · rintro ⟨_, h⟩ r hr
      obtain ⟨s, hs, hh⟩ := h r hr
      obtain ⟨x, hx⟩ := Filter.nonempty_of_mem hs
      exact ⟨x, Filter.mem_of_superset hs (fun y hy => hh x hx y hy)⟩
    · intro h
      refine ⟨inferInstance, ?_⟩
      intro r hr
      obtain ⟨x, hx⟩ := h r hr
      exact ⟨_, hx, fun a ha b hb' => r.trans (r.symm ha) hb'⟩
  rw [completeSpace_iff_ultrafilter]
  have hn (x : X) : @nhds X u.toTopologicalSpace x = @nhds X t x :=
    congrArg (fun T : TopologicalSpace X => @nhds X T x) ht
  constructor
  · intro h l hl
    obtain ⟨x, hx⟩ := h l ((hc l).2 hl)
    exact ⟨x, (hn x) ▸ hx⟩
  · intro h l hl
    obtain ⟨x, hx⟩ := h l ((hc l).1 hl)
    exact ⟨x, (hn x).symm ▸ hx⟩
