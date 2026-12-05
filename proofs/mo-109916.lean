import OMAStatements.S_mo_109916

-- Proof for MathOverflow 109916. Scaling the measure: for `r > 0` let `M r` be the two-element
-- Boolean algebra with `μ ⊤ = r`. A left adjoint `F` would give, for the free object `F X` on a
-- suitable `X` (the two-element Boolean algebra, resp. a one-point metric space), a morphism
-- `F X ⟶ M r` for every `r`; a Boolean homomorphism sends `⊤` to `⊤`, so non-expansiveness gives
-- `r = d ⊤ ⊥ ≤ μ_{F X} (⊤ ∆ ⊥)` for every `r`, which is absurd.

namespace OMA.P109916

open CategoryTheory OMA.S_mo_109916

/-- The two-element Boolean algebra with `μ ⊤ = r`. -/
noncomputable def M (r : ℝ) (hr : 0 < r) : MBool where
  carrier := Bool
  μ b := if b then r else 0
  additive x y h := by
    cases x <;> cases y <;> simp_all
  pos x hx := by
    cases x
    · exact absurd rfl hx
    · simpa using hr

lemma no_maps (A : MBool) (h : ∀ (r : ℝ) (hr : 0 < r), Nonempty (A ⟶ M r hr)) : False := by
  set c := A.μ (symmDiff (⊤ : A) ⊥)
  have hpos : 0 < |c| + 1 := by positivity
  obtain ⟨f⟩ := h (|c| + 1) hpos
  have h1 := f.nonexp ⊤ ⊥
  rw [map_top, map_bot] at h1
  have h2 : (M (|c| + 1) hpos).d ⊤ ⊥ = |c| + 1 := by
    show (if symmDiff (true : Bool) false then |c| + 1 else 0) = |c| + 1
    rfl
  rw [h2] at h1
  have : A.d ⊤ ⊥ = c := rfl
  rw [this] at h1
  linarith [le_abs_self c]

end OMA.P109916

open OMA.P109916 OMA.S_mo_109916 CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_109916.main := by
  constructor
  · rintro ⟨F, ⟨adj⟩⟩
    refine no_maps (F.obj (BoolAlg.of Bool)) fun r hr => ⟨(adj.homEquiv _ _).symm ?_⟩
    exact BoolAlg.ofHom (BoundedLatticeHom.id Bool)
  · rintro ⟨F, ⟨adj⟩⟩
    refine no_maps (F.obj (MetSp.mk PUnit)) fun r hr => ⟨(adj.homEquiv _ _).symm ?_⟩
    exact ⟨fun _ => (⊥ : Bool), LipschitzWith.of_dist_le_mul fun x y => by
      simp only [dist_self]; positivity⟩
