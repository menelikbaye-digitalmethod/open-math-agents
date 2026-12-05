import OMAStatements.S_mo_370729

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace OMA.P_mo_370729

private structure SierpPt where
  val : Bool

private instance : TopologicalSpace SierpPt :=
  TopologicalSpace.generateFrom {{⟨true⟩}}

private def Sierp : TopCat.{0} := TopCat.of SierpPt

private lemma continuous_sierp {Y : Type*} [TopologicalSpace Y] {f : Y → SierpPt}
    (hf : IsOpen (f ⁻¹' {⟨true⟩})) : Continuous f :=
  continuous_generateFrom_iff.mpr fun _ h => h ▸ hf

private noncomputable def xi (n : ℕ) : ℝ := Real.sqrt 2 / (n + 1 : ℝ)

private lemma rat_sub_xi_ne_zero (n : ℕ) (x : ℚ) : (x : ℝ) - xi n ≠ 0 := by
  intro h
  have h1 : Real.sqrt 2 = ((x * (n + 1 : ℚ) : ℚ) : ℝ) := by
    have hn : (n + 1 : ℝ) ≠ 0 := by positivity
    have hx : (x : ℝ) = Real.sqrt 2 / (n + 1 : ℝ) := sub_eq_zero.mp h
    push_cast
    rw [hx, div_mul_cancel₀ _ hn]
  exact irrational_sqrt_two.ne_rat (x * (n + 1 : ℚ)) h1

private def slice (n : ℕ) : Set (ℚ × ℝ) :=
  {p | p.2 = (n + 1 : ℝ) + |(p.1 : ℝ) - xi n| ∧ |(p.1 : ℝ) - xi n| ≤ 1 / 2}

private def badSet : Set (ℚ × ℝ) := ⋃ n : ℕ, slice n

private lemma isClosed_badSet : IsClosed badSet := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro p₀ hp₀
  obtain ⟨N, hN⟩ := exists_nat_gt p₀.2
  have hcl : ∀ n, IsClosed (slice n) := fun n => by
    have h1 : Continuous fun p : ℚ × ℝ => |(p.1 : ℝ) - xi n| :=
      ((Rat.continuous_coe_real.comp continuous_fst).sub continuous_const).abs
    exact (isClosed_eq continuous_snd (continuous_const.add h1)).inter
      (isClosed_le h1 continuous_const)
  let U : Set (ℚ × ℝ) := ((Set.univ : Set ℚ) ×ˢ Set.Iio (N + 1 : ℝ)) \ ⋃ n ∈ Finset.range N, slice n
  refine ⟨U, ?_, (isOpen_univ.prod isOpen_Iio).sdiff (isClosed_biUnion_finset fun n _ => hcl n),
    ⟨⟨Set.mem_univ _, by rw [Set.mem_Iio]; linarith⟩, fun h => hp₀ ?_⟩⟩
  · rintro p ⟨⟨_, hpN⟩, hnot⟩ hbad
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hbad
    apply hnot
    refine Set.mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr ?_, hn⟩
    by_contra! hle
    have h1 : (N + 1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hle
    have h2 : 0 ≤ |(p.1 : ℝ) - xi n| := abs_nonneg _
    rw [Set.mem_Iio] at hpN
    linarith [hn.1]
  · obtain ⟨n, _, hn⟩ := Set.mem_iUnion₂.mp h
    exact Set.mem_iUnion.mpr ⟨n, hn⟩

private lemma int_notMem_badSet (q : ℚ) (m : ℤ) : (q, (m : ℝ)) ∉ badSet := by
  intro h
  obtain ⟨n, heq, hle⟩ := Set.mem_iUnion.mp h
  have hpos : 0 < |(q : ℝ) - xi n| := abs_pos.mpr (rat_sub_xi_ne_zero n q)
  have h1 : (n + 1 : ℤ) < m := by exact_mod_cast (show ((n + 1 : ℤ) : ℝ) < m by push_cast; linarith)
  have h2 : m < (n + 1 : ℤ) + 1 := by exact_mod_cast (show (m : ℝ) < ((n + 1 : ℤ) + 1 : ℤ) by push_cast; linarith)
  omega

private lemma not_preservesColimits_tensorLeft_rat :
    ¬ PreservesColimits (tensorLeft (TopCat.of ℚ)) := by
  classical
  intro hPres
  let A : TopCat.{0} := TopCat.of ℤ
  let B : TopCat.{0} := TopCat.of ℝ
  let f₀ : A ⟶ B := TopCat.ofHom ⟨((↑) : ℤ → ℝ), continuous_of_discreteTopology⟩
  let g₀ : A ⟶ B := TopCat.ofHom (ContinuousMap.const ℤ (0 : ℝ))
  let hc' := isColimitCoforkMapOfIsColimit (tensorLeft (TopCat.of ℚ)) (coequalizer.condition f₀ g₀)
    (coequalizerIsCoequalizer f₀ g₀)
  let φ : TopCat.of ℚ ⊗ B ⟶ Sierp := TopCat.ofHom
    ⟨fun p => ⟨decide (p ∉ badSet)⟩, continuous_sierp (by
      have hpre : (fun p : ℚ × ℝ => (⟨decide (p ∉ badSet)⟩ : SierpPt)) ⁻¹' {⟨true⟩} = badSetᶜ := by
        ext p; simp
      rw [hpre]; exact isClosed_badSet.isOpen_compl)⟩
  have heq : (TopCat.of ℚ ◁ f₀) ≫ φ = (TopCat.of ℚ ◁ g₀) ≫ φ := by
    ext ⟨q, m⟩
    have h1 : decide ((q, (m : ℝ)) ∉ badSet) = true := decide_eq_true (int_notMem_badSet q m)
    have h2 : decide ((q, (0 : ℝ)) ∉ badSet) = true := decide_eq_true (by simpa using int_notMem_badSet q 0)
    change (⟨decide ((q, (m : ℝ)) ∉ badSet)⟩ : SierpPt) = ⟨decide ((q, (0 : ℝ)) ∉ badSet)⟩
    rw [h1, h2]
  let ψ : TopCat.of ℚ ⊗ coequalizer f₀ g₀ ⟶ Sierp := hc'.desc (Cofork.ofπ φ heq)
  have hfac : (TopCat.of ℚ ◁ coequalizer.π f₀ g₀) ≫ ψ = φ :=
    hc'.fac (Cofork.ofπ φ heq) WalkingParallelPair.one
  have hψ_apply : ∀ (q : ℚ) (y : ℝ), ψ (q, coequalizer.π f₀ g₀ y) = ⟨decide ((q, y) ∉ badSet)⟩ :=
    fun q y => congrArg (fun k : TopCat.of ℚ ⊗ B ⟶ Sierp => k (q, y)) hfac
  have hopen : IsOpen (ψ ⁻¹' ({SierpPt.mk true} : Set Sierp)) :=
    (TopologicalSpace.isOpen_generateFrom_of_mem
      (Set.mem_singleton ({SierpPt.mk true} : Set SierpPt))).preimage ψ.hom.continuous
  have hψ0 : (0, coequalizer.π f₀ g₀ 0) ∈ ψ ⁻¹' ({⟨true⟩} : Set Sierp) := by
    change ψ (0, coequalizer.π f₀ g₀ 0) = ⟨true⟩
    rw [hψ_apply]
    exact congrArg SierpPt.mk (decide_eq_true (by simpa using int_notMem_badSet 0 0))
  obtain ⟨U, O, hU, hO, h0U, hπ0O, hUO⟩ := isOpen_prod_iff.mp hopen 0 (coequalizer.π f₀ g₀ 0) hψ0
  obtain ⟨δ, hδpos, hδ⟩ := Metric.isOpen_iff.mp hU 0 h0U
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * Real.sqrt 2 / δ)
  have hxi_lt : xi n < δ / 2 := by
    have hn1 : (0 : ℝ) < n + 1 := by positivity
    rw [xi, div_lt_div_iff₀ hn1 two_pos]
    have := (div_lt_iff₀ hδpos).mp hn
    nlinarith
  have hπn1 : coequalizer.π f₀ g₀ (n + 1 : ℝ) = coequalizer.π f₀ g₀ 0 := by
    have := congrArg (fun k : A ⟶ coequalizer f₀ g₀ => k ((n + 1 : ℕ) : ℤ))
      (coequalizer.condition f₀ g₀)
    simpa [f₀, g₀] using this
  have hpreO : IsOpen (coequalizer.π f₀ g₀ ⁻¹' O) := hO.preimage (coequalizer.π f₀ g₀).hom.continuous
  obtain ⟨r, hrpos, hr⟩ := Metric.isOpen_iff.mp hpreO (n + 1 : ℝ) (by rw [Set.mem_preimage, hπn1]; exact hπ0O)
  let ε : ℝ := min (min r (1 / 2)) (δ / 2)
  have hεpos : 0 < ε := lt_min (lt_min hrpos (by norm_num)) (half_pos hδpos)
  obtain ⟨_, ⟨q, rfl⟩, hx⟩ :=
    Metric.mem_closure_iff.mp ((Rat.denseRange_cast (𝕜 := ℝ)).closure_range ▸ Set.mem_univ (xi n)) ε hεpos
  have hq_dist : |(q : ℝ) - xi n| < ε := by simpa [Real.dist_eq, abs_sub_comm] using hx
  have hq_r : |(q : ℝ) - xi n| < r := hq_dist.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hq_half : |(q : ℝ) - xi n| ≤ 1 / 2 :=
    (hq_dist.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
  have hq_δ : |(q : ℝ) - xi n| < δ / 2 := hq_dist.trans_le (min_le_right _ _)
  have hqU : q ∈ U := hδ (by
    rw [Metric.mem_ball, dist_zero_right]
    have hnorm : ‖q‖ = |(q : ℝ)| := (Real.ext_cauchy rfl).symm
    have hxi0 : 0 ≤ xi n := by dsimp [xi]; positivity
    have habs : |(q : ℝ)| ≤ |(q : ℝ) - xi n| + |xi n| := by
      simpa [sub_add_cancel] using abs_add_le ((q : ℝ) - xi n) (xi n)
    rw [abs_of_nonneg hxi0] at habs
    linarith)
  let y : ℝ := (n + 1 : ℝ) + |(q : ℝ) - xi n|
  have hyO : coequalizer.π f₀ g₀ y ∈ O := hr (by
    rw [Metric.mem_ball, Real.dist_eq]
    simpa [y, abs_of_nonneg (abs_nonneg _)] using hq_r)
  have hmem : ψ (q, coequalizer.π f₀ g₀ y) = ⟨true⟩ := hUO (Set.mk_mem_prod hqU hyO)
  rw [hψ_apply] at hmem
  exact of_decide_eq_true (congrArg SierpPt.val hmem) (Set.mem_iUnion.mpr ⟨n, rfl, hq_half⟩)

private lemma unitInterval_closed : Nonempty (Closed (TopCat.of (Set.Icc (0 : ℝ) 1))) := by
  let I₀ : TopCat.{0} := TopCat.of (Set.Icc (0 : ℝ) 1)
  let R : TopCat.{0} ⥤ TopCat.{0} :=
    { obj := fun Y => TopCat.of C(I₀, Y)
      map := fun f => TopCat.ofHom ⟨f.hom.comp, ContinuousMap.continuous_postcomp f.hom⟩ }
  exact ⟨⟨R, Adjunction.mkOfHomEquiv
    { homEquiv := fun Z Y =>
        { toFun := fun f => TopCat.ofHom (ContinuousMap.curry (f.hom.comp ⟨Prod.swap, continuous_swap⟩))
          invFun := fun g => TopCat.ofHom ((ContinuousMap.uncurry g.hom).comp ⟨Prod.swap, continuous_swap⟩)
          left_inv := fun _ => by ext ⟨_, _⟩; rfl
          right_inv := fun _ => by ext _ _; rfl }
      homEquiv_naturality_left_symm := fun _ _ => by ext ⟨_, _⟩; rfl
      homEquiv_naturality_right := fun _ _ => by ext _ _; rfl }⟩⟩

private lemma over_punit_not_monoidalClosed
    [CartesianMonoidalCategory (Over (TopCat.of PUnit.{1}))] :
    IsEmpty (MonoidalClosed (Over (TopCat.of PUnit.{1}))) := by
  refine ⟨fun h => ?_⟩
  let e : Over (TopCat.of PUnit.{1}) ≌ TopCat.{0} :=
    Over.equivalenceOfIsTerminal TopCat.isTerminalPUnit.{0}
  let X₀ := e.inverse.obj (TopCat.of ℚ)
  have _ : PreservesColimits (tensorLeft X₀) :=
    Adjunction.leftAdjoint_preservesColimits (h.closed X₀).adj
  let _ : e.functor.Monoidal := Functor.Monoidal.ofChosenFiniteProducts e.functor
  have hiso : tensorLeft (TopCat.of ℚ) ≅ e.inverse ⋙ tensorLeft X₀ ⋙ e.functor :=
    NatIso.ofComponents
      (fun Y => tensorIso (e.counitIso.symm.app (TopCat.of ℚ)) (e.counitIso.symm.app Y) ≪≫
        Functor.Monoidal.μIso e.functor X₀ (e.inverse.obj Y))
      (fun {Y₁ Y₂} f => by
        simp only [Functor.comp_obj, Functor.comp_map, Iso.trans_hom, tensorIso_hom,
          Functor.Monoidal.μIso_hom]
        change (TopCat.of ℚ ◁ f) ≫ _ ≫ _ = (_ ≫ _) ≫ e.functor.map (X₀ ◁ e.inverse.map f)
        rw [Category.assoc, ← Functor.LaxMonoidal.μ_natural_right, ← Category.assoc,
          ← Category.assoc, ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom,
          tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id,
          show f ≫ (e.counitIso.symm.app Y₂).hom = _ from e.counitIso.symm.hom.naturality f]
        rfl)
  have _ : PreservesColimits (e.inverse ⋙ tensorLeft X₀ ⋙ e.functor) :=
    comp_preservesColimits e.inverse (tensorLeft X₀ ⋙ e.functor)
  exact not_preservesColimits_tensorLeft_rat (preservesColimits_of_natIso hiso.symm)

end OMA.P_mo_370729

open CategoryTheory MonoidalCategory CartesianMonoidalCategory OMA.P_mo_370729 in
theorem OMA.solution : type_of% @OMA.S_mo_370729.main := by
  refine ⟨⟨fun h => not_preservesColimits_tensorLeft_rat
      (Adjunction.leftAdjoint_preservesColimits (h.closed (TopCat.of ℚ)).adj)⟩,
    ⟨TopCat.of PUnit.{1}, @over_punit_not_monoidalClosed
      (CartesianMonoidalCategory.ofHasFiniteProducts (C := Over (TopCat.of PUnit.{1})))⟩,
    unitInterval_closed⟩
