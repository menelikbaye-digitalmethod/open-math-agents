import OMAStatements.S_mo_302735

-- Credit: @menelikbaye-digitalmethod

open OMA.S_mo_302735

section
variable {ι : Type*} (N : Submodule ℤ (Free ι))

private noncomputable def descend : stabilizer N →+* Module.End ℤ (Free ι ⧸ N) where
  toFun f := N.mapQ N f.val (fun {x} hx => f.property x hx)
  map_zero' := by
    apply LinearMap.ext
    intro x
    obtain ⟨x, rfl⟩ := N.mkQ_surjective x
    change N.mkQ (0 : Free ι) = 0
    exact map_zero _
  map_one' := by
    apply LinearMap.ext
    intro x
    obtain ⟨x, rfl⟩ := N.mkQ_surjective x
    rfl
  map_add' f g := by
    apply LinearMap.ext
    intro x
    obtain ⟨x, rfl⟩ := N.mkQ_surjective x
    exact N.mkQ.map_add (f.val x) (g.val x)
  map_mul' f g := by
    apply LinearMap.ext
    intro x
    obtain ⟨x, rfl⟩ := N.mkQ_surjective x
    rfl

private theorem kernel_descend (f : stabilizer N) :
    f ∈ RingHom.ker (descend N) ↔ ∀ x, f.val x ∈ N := by
  change descend N f = 0 ↔ _
  constructor
  · intro h x
    exact (Submodule.Quotient.mk_eq_zero N).mp (LinearMap.congr_fun h (N.mkQ x))
  · intro h
    apply LinearMap.ext
    intro x
    obtain ⟨x, rfl⟩ := N.mkQ_surjective x
    exact (Submodule.Quotient.mk_eq_zero N).mpr (h x)

private theorem surjective_descend : Function.Surjective (descend N) := by
  intro f
  obtain ⟨g, hg⟩ := Module.projective_lifting_property N.mkQ (f.comp N.mkQ) N.mkQ_surjective
  have commute (x : Free ι) : N.mkQ (g x) = f (N.mkQ x) := LinearMap.congr_fun hg x
  have stable (x : Free ι) (hx : x ∈ N) : g x ∈ N := by
    apply (Submodule.Quotient.mk_eq_zero N).mp
    change N.mkQ (g x) = 0
    rw [commute, show N.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero N).mpr hx, map_zero]
  refine ⟨⟨g, stable⟩, ?_⟩
  apply LinearMap.ext
  intro x
  obtain ⟨x, rfl⟩ := N.mkQ_surjective x
  exact commute x
end

theorem OMA.solution : type_of% @OMA.S_mo_302735.main := by
  intro R _
  constructor
  · rintro ⟨A, hA, ⟨e⟩⟩
    letI := hA
    let π : Free A →ₗ[ℤ] A := Finsupp.linearCombination ℤ id
    have onto : Function.Surjective π := fun x => ⟨Finsupp.single x 1, by simp [π]⟩
    let N := LinearMap.ker π
    let eqv := (descend N).quotientKerEquivOfSurjective (surjective_descend N)
    refine ⟨A, N, RingHom.ker (descend N), inferInstance, kernel_descend N, ⟨?_⟩⟩
    exact ((e.trans (addMonoidEndRingEquivInt A)).trans
      (π.quotKerEquivOfSurjective onto).symm.conjRingEquiv).trans eqv.symm
  · rintro ⟨ι, N, I, hI, h, ⟨e⟩⟩
    have eq : I = RingHom.ker (descend N) := by
      ext f
      exact (h f).trans (kernel_descend N f).symm
    subst I
    refine ⟨Free ι ⧸ N, inferInstance, ⟨?_⟩⟩
    exact (e.trans ((descend N).quotientKerEquivOfSurjective (surjective_descend N))).trans
      (addMonoidEndRingEquivInt _).symm
