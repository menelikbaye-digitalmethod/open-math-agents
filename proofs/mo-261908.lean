import OMAStatements.S_mo_261908

open CategoryTheory CategoryTheory.Limits Simplicial
open scoped Topology

namespace OMA.P_mo_261908

private noncomputable def f₀ : (∐ fun _ : ℕ => (Δ[0] : SSet.{0})) ⟶ (∐ fun _ : ℕ => (Δ[1] : SSet.{0})) :=
  Limits.Sigma.map fun _ => SSet.stdSimplex.δ 1

private noncomputable def g₀ : (∐ fun _ : ℕ => (Δ[0] : SSet.{0})) ⟶ (Δ[0] : SSet.{0}) :=
  Limits.Sigma.desc fun _ => 𝟙 _

private noncomputable def K : SSet.{0} := pushout f₀ g₀

private noncomputable def basePt : SSet.toTop.obj K :=
  SSet.toTop.map (pushout.inr f₀ g₀) default

private noncomputable def ray (n : ℕ) : TopCat.I.{0} ⟶ SSet.toTop.obj K :=
  SSet.stdSimplex.toTopObjIsoI.{0}.inv ≫
    SSet.toTop.map (Sigma.ι (fun _ : ℕ => (Δ[1] : SSet.{0})) n ≫ pushout.inl f₀ g₀)

private lemma δ1_toTop_eq_zero (u : SSet.toTop.obj (Δ[0] : SSet.{0})) :
    SSet.stdSimplex.toTopObjIsoI.{0}.hom (SSet.toTop.map (SSet.stdSimplex.δ 1) u) =
      (0 : TopCat.I.{0}) := by
  have h1 : ⦋1⦌.toTopHomeo (SSet.toTop.map (SSet.stdSimplex.δ 1) u) = stdSimplex.vertex 0 := by
    refine (SimplexCategory.toTopHomeo_naturality_apply _ _).trans ?_
    rw [Subsingleton.elim (⦋0⦌.toTopHomeo u) (stdSimplex.vertex 0), stdSimplex.map_vertex]
    rfl
  change TopCat.stdSimplexHomeomorphI.{0} (⦋1⦌.toTopHomeo _) = 0
  rw [h1]
  exact TopCat.stdSimplexHomeomorphI_vertex_zero

private lemma ray_zero (n : ℕ) : ray n (0 : TopCat.I.{0}) = basePt := by
  have hinv : SSet.stdSimplex.toTopObjIsoI.{0}.inv (0 : TopCat.I.{0}) =
      SSet.toTop.map (SSet.stdSimplex.δ 1) default := by
    rw [← δ1_toTop_eq_zero default]
    exact ConcreteCategory.congr_hom SSet.stdSimplex.toTopObjIsoI.{0}.hom_inv_id _
  have hfac : SSet.stdSimplex.δ 1 ≫ Sigma.ι (fun _ : ℕ => (Δ[1] : SSet.{0})) n ≫ pushout.inl f₀ g₀ =
      pushout.inr f₀ g₀ := by
    calc SSet.stdSimplex.δ 1 ≫ Sigma.ι (fun _ : ℕ => (Δ[1] : SSet.{0})) n ≫ pushout.inl f₀ g₀
        = (Sigma.ι (fun _ : ℕ => (Δ[0] : SSet.{0})) n ≫ f₀) ≫ pushout.inl f₀ g₀ := by
            simp [f₀]
      _ = Sigma.ι (fun _ : ℕ => (Δ[0] : SSet.{0})) n ≫ g₀ ≫ pushout.inr f₀ g₀ := by
            rw [Category.assoc, pushout.condition]
      _ = pushout.inr f₀ g₀ := by
            rw [← Category.assoc]; simp [g₀]
  change SSet.toTop.map (Sigma.ι _ n ≫ pushout.inl f₀ g₀)
    (SSet.stdSimplex.toTopObjIsoI.{0}.inv 0) = basePt
  rw [hinv]
  have hcomp := ConcreteCategory.congr_hom
    (SSet.toTop.map_comp (SSet.stdSimplex.δ 1)
      (Sigma.ι (fun _ : ℕ => (Δ[1] : SSet.{0})) n ≫ pushout.inl f₀ g₀))
    (default : SSet.toTop.obj (Δ[0] : SSet.{0}))
  rw [hfac] at hcomp
  simpa [basePt] using hcomp.symm

theorem main :
    ∃ K' : SSet.{0},
      ¬ LocallyCompactSpace (SSet.toTop.obj K') ∧
      ¬ WeaklyLocallyCompactSpace (SSet.toTop.obj K') := by
  have hnot : ¬ WeaklyLocallyCompactSpace (SSet.toTop.obj K) := by
    intro hweak
    obtain ⟨C, hCcpt, hCnhds⟩ := hweak.exists_compact_mem_nhds basePt
    have hpt : ∀ n : ℕ, ∃ t : unitInterval, 0 < (t : ℝ) ∧ ray n (ULift.up t) ∈ C := by
      intro n
      have hpre : (fun t : unitInterval => ray n (ULift.up t)) ⁻¹' C ∈ 𝓝 (0 : unitInterval) := by
        have hcont : Continuous (fun t : unitInterval => ray n (ULift.up t)) :=
          (ray n).hom.continuous.comp continuous_uliftUp
        exact hcont.continuousAt.preimage_mem_nhds (by
          change C ∈ 𝓝 (ray n (0 : TopCat.I.{0})); rw [ray_zero n]; exact hCnhds)
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
      let tval : ℝ := min (ε / 2) (1 / 2)
      have ht0 : 0 < tval := lt_min (half_pos hε) (by norm_num)
      refine ⟨⟨tval, ht0.le, le_trans (min_le_right _ _) (by norm_num)⟩, ht0, hball ?_⟩
      change abs (tval - 0) < ε
      rw [sub_zero, abs_of_pos ht0]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    choose t ht0 htC using hpt
    let hcP := isColimitOfHasPushoutOfPreservesColimit SSet.toTop.{0} f₀ g₀
    let hc1 := isColimitOfHasCoproductOfPreservesColimit SSet.toTop.{0} (fun _ : ℕ => (Δ[1] : SSet.{0}))
    let hc0 := isColimitOfHasCoproductOfPreservesColimit SSet.toTop.{0} (fun _ : ℕ => (Δ[0] : SSet.{0}))
    let gn : ℕ → (TopCat.I.{0} ⟶ TopCat.of ℝ) := fun n =>
      TopCat.ofHom ⟨fun s => (n : ℝ) * (s.down : ℝ) / (t n : ℝ), by fun_prop⟩
    let fn : ℕ → (SSet.toTop.obj (Δ[1] : SSet.{0}) ⟶ TopCat.of ℝ) := fun n =>
      SSet.stdSimplex.toTopObjIsoI.{0}.hom ≫ gn n
    let ψ : SSet.toTop.obj (∐ fun _ : ℕ => (Δ[1] : SSet.{0})) ⟶ TopCat.of ℝ :=
      hc1.desc (Cofan.mk (TopCat.of ℝ) fn)
    have hψ : ∀ n, SSet.toTop.map (Sigma.ι (fun _ : ℕ => (Δ[1] : SSet.{0})) n) ≫ ψ = fn n :=
      fun n => hc1.fac (Cofan.mk (TopCat.of ℝ) fn) ⟨n⟩
    let ψ₀ : SSet.toTop.obj (Δ[0] : SSet.{0}) ⟶ TopCat.of ℝ :=
      TopCat.ofHom ⟨fun _ => 0, continuous_const⟩
    have hcompat : SSet.toTop.map f₀ ≫ ψ = SSet.toTop.map g₀ ≫ ψ₀ := by
      refine hc0.hom_ext fun ⟨n⟩ => ?_
      change SSet.toTop.map (Sigma.ι _ n) ≫ SSet.toTop.map f₀ ≫ ψ =
        SSet.toTop.map (Sigma.ι _ n) ≫ SSet.toTop.map g₀ ≫ ψ₀
      rw [← Category.assoc, ← Category.assoc, ← SSet.toTop.map_comp, ← SSet.toTop.map_comp]
      have hf : Sigma.ι (fun _ : ℕ => (Δ[0] : SSet.{0})) n ≫ f₀ =
          SSet.stdSimplex.δ 1 ≫ Sigma.ι (fun _ : ℕ => (Δ[1] : SSet.{0})) n := by simp [f₀]
      have hg : Sigma.ι (fun _ : ℕ => (Δ[0] : SSet.{0})) n ≫ g₀ = 𝟙 _ := by simp [g₀]
      rw [hf, hg, SSet.toTop.map_comp, Category.assoc, hψ n, SSet.toTop.map_id, Category.id_comp]
      ext u
      change (n : ℝ) * ((SSet.stdSimplex.toTopObjIsoI.{0}.hom
        (SSet.toTop.map (SSet.stdSimplex.δ 1) u)).down : ℝ) / (t n : ℝ) = 0
      rw [δ1_toTop_eq_zero]
      change (n : ℝ) * (0 : ℝ) / (t n : ℝ) = 0
      simp
    let Φ : SSet.toTop.obj K ⟶ TopCat.of ℝ :=
      hcP.desc (PushoutCocone.mk ψ ψ₀ hcompat)
    have hΦ_inl : SSet.toTop.map (pushout.inl f₀ g₀) ≫ Φ = ψ :=
      hcP.fac (PushoutCocone.mk ψ ψ₀ hcompat) WalkingSpan.left
    have hΦ_ray : ∀ n, Φ (ray n (ULift.up (t n))) = (n : ℝ) := by
      intro n
      have hmap : SSet.toTop.map (Sigma.ι (fun _ : ℕ => (Δ[1] : SSet.{0})) n ≫ pushout.inl f₀ g₀) ≫ Φ = fn n := by
        calc SSet.toTop.map (Sigma.ι (fun _ : ℕ => (Δ[1] : SSet.{0})) n ≫ pushout.inl f₀ g₀) ≫ Φ
            = (SSet.toTop.map (Sigma.ι (fun _ : ℕ => (Δ[1] : SSet.{0})) n) ≫
                SSet.toTop.map (pushout.inl f₀ g₀)) ≫ Φ :=
              congrArg (· ≫ Φ) (SSet.toTop.map_comp _ _)
          _ = SSet.toTop.map (Sigma.ι (fun _ : ℕ => (Δ[1] : SSet.{0})) n) ≫
                (SSet.toTop.map (pushout.inl f₀ g₀) ≫ Φ) := Category.assoc _ _ _
          _ = SSet.toTop.map (Sigma.ι (fun _ : ℕ => (Δ[1] : SSet.{0})) n) ≫ ψ := congrArg _ hΦ_inl
          _ = fn n := hψ n
      have hcomp : ray n ≫ Φ = gn n := by
        calc ray n ≫ Φ
            = SSet.stdSimplex.toTopObjIsoI.{0}.inv ≫
                (SSet.toTop.map (Sigma.ι (fun _ : ℕ => (Δ[1] : SSet.{0})) n ≫ pushout.inl f₀ g₀) ≫ Φ) :=
              Category.assoc _ _ _
          _ = SSet.stdSimplex.toTopObjIsoI.{0}.inv ≫
                (SSet.stdSimplex.toTopObjIsoI.{0}.hom ≫ gn n) := congrArg _ hmap
          _ = (SSet.stdSimplex.toTopObjIsoI.{0}.inv ≫ SSet.stdSimplex.toTopObjIsoI.{0}.hom) ≫ gn n :=
              (Category.assoc _ _ _).symm
          _ = gn n := by rw [Iso.inv_hom_id, Category.id_comp]
      have hv := ConcreteCategory.congr_hom hcomp (ULift.up (t n))
      change Φ (ray n (ULift.up (t n))) = (n : ℝ) * (t n : ℝ) / (t n : ℝ) at hv
      rw [hv, mul_div_cancel_right₀ _ (ht0 n).ne']
    obtain ⟨M, hM⟩ := (hCcpt.image Φ.hom.continuous).bddAbove
    obtain ⟨n, hn⟩ := exists_nat_gt M
    have hmem : (n : ℝ) ∈ Φ '' C := ⟨ray n (ULift.up (t n)), htC n, hΦ_ray n⟩
    linarith [hM hmem]
  exact ⟨K, fun _ => hnot inferInstance, hnot⟩

end OMA.P_mo_261908

theorem OMA.solution : type_of% @OMA.S_mo_261908.main :=
  OMA.P_mo_261908.main
