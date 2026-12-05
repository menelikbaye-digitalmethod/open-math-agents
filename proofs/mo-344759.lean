import OMAStatements.S_mo_344759

open OMA.S_mo_344759

private noncomputable def hom {n : ℕ} (f : Point n →ᵃ[ℝ] ℝ) : Homogeneous n →ₗ[ℝ] ℝ :=
  (f 0 • LinearMap.id).coprod f.linear

private lemma hom_ev {n : ℕ} (f : Point n →ᵃ[ℝ] ℝ) (x : Point n) : hom f (1, x) = f x := by
  simpa [hom, LinearMap.coprod_apply, add_comm] using (congrFun f.decomp x).symm

private noncomputable def rest {n : ℕ} (F : Homogeneous n →ₗ[ℝ] ℝ) : Point n →ᵃ[ℝ] ℝ :=
  F.toAffineMap.comp ((AffineMap.const ℝ (Point n) (1 : ℝ)).prod (AffineMap.id ℝ (Point n)))

theorem OMA.solution : type_of% @OMA.S_mo_344759.main := by
  classical
  intro ι n A _
  let T := coordinateSum ι n
  refine ⟨fun h v ⟨hvS, hvT⟩ => ?_, fun h f hf => ?_⟩
  · by_contra hn
    obtain ⟨F, hF, hker⟩ := Submodule.exists_le_ker_of_notMem hn
    obtain ⟨g, hg⟩ := h (fun i => rest (F.comp (Finsupp.lsingle i))) fun i j x hi hj =>
      sub_eq_zero.mp ((map_sub F _ _).symm.trans (hker (Submodule.subset_span ⟨i, j, x, hi, hj, rfl⟩)))
    have hag : pointSpan A ≤ LinearMap.ker (F - (hom g).comp T) := Submodule.span_le.mpr fun _ ⟨i, x, hi, heq⟩ => by
      subst heq
      change F (marked i x) - hom g (coordinateSum ι n (marked i x)) = 0
      rw [show coordinateSum ι n (marked i x) = (1, x) from Finsupp.lsum_single ℝ _ _ _,
        hom_ev, hg i x hi]; exact sub_self _
    have he : F v - hom g (T v) = 0 := hag hvS
    exact hF (by simpa [show T v = 0 from hvT] using he)
  · let F : Copies ι n →ₗ[ℝ] ℝ := Finsupp.lsum ℝ fun i => hom (f i)
    have hm (i : ι) (x : Point n) : F (marked i x) = f i x :=
      (Finsupp.lsum_single ℝ _ _ _).trans (hom_ev (f i) x)
    have hvan : overlapSpan A ≤ LinearMap.ker F := Submodule.span_le.mpr fun _ ⟨i, j, x, hi, hj, heq⟩ => by
      subst heq
      change F (marked i x - marked j x) = 0; rw [map_sub, hm, hm, hf i j x hi hj, sub_self]
    let U := pointSpan A
    let L := T.comp U.subtype
    have hr : F.comp U.subtype ∈ LinearMap.range L.dualMap := by
      have he := LinearMap.range_dualMap_eq_dualAnnihilator_ker (K := ℝ) (V₁ := ↥U) (V₂ := Homogeneous n) L
      rw [he, Submodule.mem_dualAnnihilator]
      exact fun v hv => hvan (h ⟨v.2, hv⟩)
    obtain ⟨G, hG⟩ := hr
    refine ⟨rest G, fun i x hi => ?_⟩
    have hh := DFunLike.congr_fun hG ⟨marked i x, Submodule.subset_span ⟨i, x, hi, rfl⟩⟩
    change G (coordinateSum ι n (marked i x)) = F (marked i x) at hh
    rwa [show coordinateSum ι n (marked i x) = (1, x) from Finsupp.lsum_single ℝ _ _ _, hm] at hh
