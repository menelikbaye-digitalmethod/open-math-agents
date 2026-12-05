import OMAStatements.S_mo_372867

namespace OMA.P_mo_372867

open OMA.S_mo_372867 CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical

private abbrev X : TopCat.{0} := TopCat.of ℚ

private abbrev JIdx : Type := { p : ℚ × ℚ // p.1 < p.2 }

private noncomputable def beta (j : JIdx) : ℝ :=
  (j.1.1 : ℝ) + ((j.1.2 : ℝ) - (j.1.1 : ℝ)) / Real.sqrt 2

private lemma beta_irrational (j : JIdx) : Irrational (beta j) := by
  have hsub : ((j.1.2 - j.1.1 : ℚ) : ℝ) = (j.1.2 : ℝ) - (j.1.1 : ℝ) := by push_cast; rfl
  have hne : (j.1.2 - j.1.1 : ℚ) ≠ 0 := sub_ne_zero.mpr j.2.ne'
  have h1 : Irrational (((j.1.2 - j.1.1 : ℚ) : ℝ) / Real.sqrt 2) :=
    irrational_sqrt_two.ratCast_div hne
  have h2 : Irrational ((j.1.1 : ℝ) + ((j.1.2 - j.1.1 : ℚ) : ℝ) / Real.sqrt 2) :=
    h1.ratCast_add j.1.1
  simpa [beta, hsub] using h2

private lemma beta_mem_Ioo (j : JIdx) : (j.1.1 : ℝ) < beta j ∧ beta j < (j.1.2 : ℝ) := by
  have hlt : (j.1.1 : ℝ) < (j.1.2 : ℝ) := by exact_mod_cast j.2
  have hdiff : (0 : ℝ) < (j.1.2 : ℝ) - (j.1.1 : ℝ) := sub_pos.mpr hlt
  have hsqrt_gt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := by positivity
  unfold beta
  refine ⟨by linarith [div_pos hdiff hsqrt_pos], ?_⟩
  have hdiv_lt : ((j.1.2 : ℝ) - (j.1.1 : ℝ)) / Real.sqrt 2 < (j.1.2 : ℝ) - (j.1.1 : ℝ) := by
    rw [div_lt_iff₀ hsqrt_pos]
    nlinarith
  linarith

private def Kset (j : JIdx) (n : ℕ) : Set ℚ :=
  { q : ℚ | (q : ℝ) < beta j - 1 / ((n : ℝ) + 1) ∨ beta j + 1 / ((n : ℝ) + 1) < (q : ℝ) }

private lemma Kset_isOpen (j : JIdx) (n : ℕ) : IsOpen (Kset j n) := by
  have h1 : IsOpen (Set.Iio (beta j - 1 / ((n : ℝ) + 1)) ∪ Set.Ioi (beta j + 1 / ((n : ℝ) + 1))) :=
    isOpen_Iio.union isOpen_Ioi
  exact h1.preimage Rat.continuous_coe_real

private lemma Kset_mono (j : JIdx) {n m : ℕ} (h : n ≤ m) : Kset j n ⊆ Kset j m := by
  intro q hq
  have hle : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    have : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast h
    linarith
  rcases hq with hlt | hgt
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

private lemma Kset_iUnion (j : JIdx) : ⋃ n : ℕ, Kset j n = Set.univ := by
  ext q
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  have hne : (q : ℝ) ≠ beta j := (beta_irrational j).ne_rat q |>.symm
  have hpos : 0 < |(q : ℝ) - beta j| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / |(q : ℝ) - beta j|)
  refine ⟨n, ?_⟩
  have hinv : 1 / ((n : ℝ) + 1) < |(q : ℝ) - beta j| := by
    have hn1 : 1 / |(q : ℝ) - beta j| < (n : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have h1 := (div_lt_iff₀ hpos).mp hn1
    linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [abs_of_neg (sub_neg.mpr hlt)] at hinv
    exact Or.inl (by linarith)
  · rw [abs_of_pos (sub_pos.mpr hgt)] at hinv
    exact Or.inr (by linarith)

private lemma exists_notMem_Kset_of_open_nhds_zero {U : Set ℚ} (hU : IsOpen U)
    (h0 : (0 : ℚ) ∈ U) (α : JIdx → ℕ) :
    ∃ (j : JIdx) (q : ℚ), q ∈ U ∧ q ∉ Kset j (α j) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU 0 h0
  obtain ⟨b, hb0, hbε⟩ := exists_rat_btwn hε
  have hb_pos : (0 : ℚ) < b := by exact_mod_cast hb0
  set j : JIdx := ⟨(-b, b), by linarith⟩
  have hbeta := beta_mem_Ioo j
  have hlo_lt_hi : max ((-b : ℚ) : ℝ) (beta j - 1 / ((α j : ℝ) + 1)) <
      min (b : ℝ) (beta j + 1 / ((α j : ℝ) + 1)) := by
    have hr : (0 : ℝ) < 1 / ((α j : ℝ) + 1) := by positivity
    simp only [lt_min_iff, max_lt_iff]
    exact ⟨⟨by exact_mod_cast j.2, by linarith [hbeta.2]⟩,
      ⟨by linarith [hbeta.1], by linarith⟩⟩
  obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn hlo_lt_hi
  have hq_gt_negb : ((-b : ℚ) : ℝ) < (q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hq_lo
  have hq_lt_b : (q : ℝ) < (b : ℝ) := lt_of_lt_of_le hq_hi (min_le_left _ _)
  have hq_ball : q ∈ Metric.ball (0 : ℚ) ε := by
    rw [Metric.mem_ball, Rat.dist_eq, Rat.cast_zero, sub_zero, abs_lt]
    push_cast at hq_gt_negb
    exact ⟨by linarith, by linarith⟩
  have hq_notK : q ∉ Kset j (α j) := by
    have h1 : beta j - 1 / ((α j : ℝ) + 1) < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq_lo
    have h2 : (q : ℝ) < beta j + 1 / ((α j : ℝ) + 1) := lt_of_lt_of_le hq_hi (min_le_right _ _)
    intro hmem
    rcases hmem with hlt | hgt <;> linarith
  exact ⟨j, q, hball hq_ball, hq_notK⟩

/-- Subgroup of locally constant `ℤ`-valued functions on `U` vanishing outside `K`. -/
private def subGroup (K : Set ℚ) (U : Opens X) : AddSubgroup (LocallyConstant U ℤ) where
  carrier := { f | ∀ x : U, x.1 ∉ K → f x = 0 }
  zero_mem' _ _ := rfl
  add_mem' := fun {f g} hf hg x hx => by
    change f x + g x = 0
    rw [hf x hx, hg x hx, add_zero]
  neg_mem' := fun {f} hf x hx => by
    change -(f x) = 0
    rw [hf x hx, neg_zero]

private def restrictSubGroup (K : Set ℚ) {U V : Opens X} (h : V ≤ U) :
    subGroup K U →+ subGroup K V where
  toFun f :=
    ⟨⟨fun x => f.1 ⟨x.1, h x.2⟩, f.1.isLocallyConstant.comp_continuous (continuous_inclusion h)⟩,
      fun x hx => f.2 ⟨x.1, h x.2⟩ hx⟩
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl

private def subPresheaf (K : Set ℚ) : TopCat.Presheaf AddCommGrpCat.{0} X where
  obj U := AddCommGrpCat.of (subGroup K U.unop)
  map i := AddCommGrpCat.ofHom (restrictSubGroup K i.unop.le)
  map_id U := by ext f x; rfl
  map_comp f g := by ext s x; rfl

private lemma subPresheaf_isSheaf (K : Set ℚ) : (subPresheaf K).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hcomp
  have hagree : ∀ (i j : ι) (x : ℚ) (hi : x ∈ U i) (hj : x ∈ U j),
      (sf i).1 ⟨x, hi⟩ = (sf j).1 ⟨x, hj⟩ := by
    intro i j x hi hj
    exact congrArg (fun f : subGroup K (U i ⊓ U j) => f.1 ⟨x, ⟨hi, hj⟩⟩) (hcomp i j)
  let gfun : ↥(iSup U) → ℤ := fun x =>
    let i := (Opens.mem_iSup.mp x.2).choose
    (sf i).1 ⟨x.1, (Opens.mem_iSup.mp x.2).choose_spec⟩
  have hgfun_eq : ∀ (i : ι) (x : ↥(iSup U)) (hx : x.1 ∈ U i),
      gfun x = (sf i).1 ⟨x.1, hx⟩ := fun i x hx =>
    hagree _ i x.1 (Opens.mem_iSup.mp x.2).choose_spec hx
  have hg_lc : IsLocallyConstant gfun := by
    rw [IsLocallyConstant.iff_exists_open]
    intro x
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp x.2
    obtain ⟨W, hW_open, hxW, hW_const⟩ :=
      (IsLocallyConstant.iff_exists_open _).mp (sf i).1.isLocallyConstant ⟨x.1, hi⟩
    obtain ⟨V, hV_open, rfl⟩ := isOpen_induced_iff.mp hW_open
    refine ⟨((Subtype.val : ↥(iSup U) → ℚ) ⁻¹' (V ∩ (U i : Set ℚ))),
      (hV_open.inter (U i).isOpen).preimage continuous_subtype_val, ⟨hxW, hi⟩, ?_⟩
    intro y hy
    rw [hgfun_eq i y hy.2, hgfun_eq i x hi]
    exact hW_const ⟨y.1, hy.2⟩ hy.1
  have hg_mem : (⟨gfun, hg_lc⟩ : LocallyConstant ↥(iSup U) ℤ) ∈ subGroup K (iSup U) := by
    intro x hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp x.2
    change gfun x = 0
    rw [hgfun_eq i x hi]
    exact (sf i).2 ⟨x.1, hi⟩ hx
  let g : subGroup K (iSup U) := ⟨⟨gfun, hg_lc⟩, hg_mem⟩
  refine ⟨g, fun i => ?_, fun g' hg' => ?_⟩
  · apply Subtype.ext
    ext ⟨x, hx⟩
    exact hgfun_eq i ⟨x, (Opens.leSupr U i).le hx⟩ hx
  · apply Subtype.ext
    ext ⟨x, hx⟩
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    have h1 := congrArg (fun f : subGroup K (U i) => f.1 ⟨x, hi⟩) (hg' i)
    exact h1.trans (hgfun_eq i ⟨x, hx⟩ hi).symm

private noncomputable def subSheaf (K : Set ℚ) : TopCat.Sheaf AddCommGrpCat.{0} X :=
  ⟨subPresheaf K, subPresheaf_isSheaf K⟩

private noncomputable abbrev ZSheaf : TopCat.Sheaf AddCommGrpCat.{0} X :=
  subSheaf Set.univ

private noncomputable def subSheafIncl {K₁ K₂ : Set ℚ} (h : K₁ ⊆ K₂) :
    subSheaf K₁ ⟶ subSheaf K₂ where
  hom :=
    { app := fun U =>
        AddCommGrpCat.ofHom
          { toFun := fun f => ⟨f.1, fun x hx => f.2 x fun hx1 => hx (h hx1)⟩
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
      naturality := fun _ _ _ => by ext; rfl }

private lemma mono_subSheafIncl {K₁ K₂ : Set ℚ} (h : K₁ ⊆ K₂) : Mono (subSheafIncl h) where
  right_cancellation {Z} f g hfg := by
    apply Sheaf.hom_ext
    ext U s
    have hU := congrArg (fun k : Z ⟶ subSheaf K₂ => (k.hom.app U s).1) hfg
    exact Subtype.ext hU

private noncomputable def Fdiag (j : JIdx) : ℕ ⥤ TopCat.Sheaf AddCommGrpCat.{0} X where
  obj n := subSheaf (Kset j n)
  map h := subSheafIncl (Kset_mono j (leOfHom h))
  map_id _ := by apply Sheaf.hom_ext; ext; rfl
  map_comp _ _ := by apply Sheaf.hom_ext; ext; rfl

private noncomputable def coconeZ (j : JIdx) : Cocone (Fdiag j) where
  pt := ZSheaf
  ι :=
    { app := fun _ => subSheafIncl (Set.subset_univ _)
      naturality := fun _ _ _ => by apply Sheaf.hom_ext; ext; rfl }

private def restrictToKset (j : JIdx) (n : ℕ) (U : Opens X)
    (s : subGroup Set.univ U) : subGroup (Kset j n) (U ⊓ ⟨Kset j n, Kset_isOpen j n⟩) :=
  ⟨⟨fun x => s.1 ⟨x.1, x.2.1⟩,
      s.1.isLocallyConstant.comp_continuous (continuous_inclusion (Opens.infLELeft _ _).le)⟩,
    fun x hx => (hx x.2.2).elim⟩

private lemma restrictToKset_zero (j : JIdx) (n : ℕ) (U : Opens X) :
    restrictToKset j n U 0 = 0 := by
  ext; rfl

private lemma restrictToKset_add (j : JIdx) (n : ℕ) (U : Opens X)
    (s₁ s₂ : subGroup Set.univ U) :
    restrictToKset j n U (s₁ + s₂) = restrictToKset j n U s₁ + restrictToKset j n U s₂ := by
  ext; rfl

private noncomputable def isColimitCoconeZ (j : JIdx) : IsColimit (coconeZ j) := by
  let V : Opens X → ℕ → Opens X := fun U n => U ⊓ ⟨Kset j n, Kset_isOpen j n⟩
  have hcover : ∀ U : Opens X, U ≤ iSup (V U) := by
    intro U q hq
    have hmem : q ∈ ⋃ n : ℕ, Kset j n := by rw [Kset_iUnion]; trivial
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hmem
    exact Opens.mem_iSup.mpr ⟨n, ⟨hq, hn⟩⟩
  have hcomp_aux : ∀ (c : Cocone (Fdiag j)) (U : Opens X) (s : subGroup Set.univ U),
      TopCat.Presheaf.IsCompatible c.pt.1 (V U)
        (fun n => (c.ι.app n).hom.app (op (V U n)) (restrictToKset j n U s)) := by
    intro c U s n m
    set k := max n m
    have hnk : n ≤ k := le_max_left n m
    have hmk : m ≤ k := le_max_right n m
    have h1 : c.pt.1.map (Opens.infLELeft (V U n) (V U m)).op
        ((c.ι.app n).hom.app (op (V U n)) (restrictToKset j n U s)) =
        (c.ι.app k).hom.app (op (V U n ⊓ V U m))
          (((Fdiag j).map (homOfLE hnk)).hom.app (op (V U n ⊓ V U m))
            (((Fdiag j).obj n).1.map (Opens.infLELeft (V U n) (V U m)).op
              (restrictToKset j n U s))) := by
      have hnat := ConcreteCategory.congr_hom
        ((c.ι.app n).hom.naturality (Opens.infLELeft (V U n) (V U m)).op)
        (restrictToKset j n U s)
      have hw := ConcreteCategory.congr_hom
        (congrArg (fun f : (Fdiag j).obj n ⟶ c.pt => f.hom.app (op (V U n ⊓ V U m)))
          (c.w (homOfLE hnk)))
        (((Fdiag j).obj n).1.map (Opens.infLELeft (V U n) (V U m)).op (restrictToKset j n U s))
      exact hnat.symm.trans hw.symm
    have h2 : c.pt.1.map (Opens.infLERight (V U n) (V U m)).op
        ((c.ι.app m).hom.app (op (V U m)) (restrictToKset j m U s)) =
        (c.ι.app k).hom.app (op (V U n ⊓ V U m))
          (((Fdiag j).map (homOfLE hmk)).hom.app (op (V U n ⊓ V U m))
            (((Fdiag j).obj m).1.map (Opens.infLERight (V U n) (V U m)).op
              (restrictToKset j m U s))) := by
      have hnat := ConcreteCategory.congr_hom
        ((c.ι.app m).hom.naturality (Opens.infLERight (V U n) (V U m)).op)
        (restrictToKset j m U s)
      have hw := ConcreteCategory.congr_hom
        (congrArg (fun f : (Fdiag j).obj m ⟶ c.pt => f.hom.app (op (V U n ⊓ V U m)))
          (c.w (homOfLE hmk)))
        (((Fdiag j).obj m).1.map (Opens.infLERight (V U n) (V U m)).op (restrictToKset j m U s))
      exact hnat.symm.trans hw.symm
    rw [h1, h2]
    congr 1
  let descFun : (c : Cocone (Fdiag j)) → (U : Opens X) →
      subGroup Set.univ U → c.pt.1.obj (op U) :=
    fun c U s =>
      (c.pt.existsUnique_gluing' (V U) U (fun n => Opens.infLELeft _ _) (hcover U)
        (fun n => (c.ι.app n).hom.app (op (V U n)) (restrictToKset j n U s))
        (hcomp_aux c U s)).choose
  have hdesc_spec : ∀ (c : Cocone (Fdiag j)) (U : Opens X) (s : subGroup Set.univ U) (n : ℕ),
      c.pt.1.map (Opens.infLELeft U ⟨Kset j n, Kset_isOpen j n⟩).op (descFun c U s) =
        (c.ι.app n).hom.app (op (V U n)) (restrictToKset j n U s) :=
    fun c U s =>
      (c.pt.existsUnique_gluing' (V U) U (fun n => Opens.infLELeft _ _) (hcover U)
        (fun n => (c.ι.app n).hom.app (op (V U n)) (restrictToKset j n U s))
        (hcomp_aux c U s)).choose_spec.1
  let descHom : (c : Cocone (Fdiag j)) → ZSheaf ⟶ c.pt := fun c =>
    { hom :=
        { app := fun U =>
            AddCommGrpCat.ofHom
              { toFun := descFun c U.unop
                map_zero' := by
                  apply c.pt.eq_of_locally_eq' (V U.unop) U.unop
                    (fun n => Opens.infLELeft _ _) (hcover U.unop)
                  intro n
                  exact (hdesc_spec c U.unop 0 n).trans
                    ((congrArg ((c.ι.app n).hom.app (op (V U.unop n)))
                        (restrictToKset_zero j n U.unop)).trans
                      ((map_zero _).trans (map_zero _).symm))
                map_add' := fun s₁ s₂ => by
                  apply c.pt.eq_of_locally_eq' (V U.unop) U.unop
                    (fun n => Opens.infLELeft _ _) (hcover U.unop)
                  intro n
                  exact (hdesc_spec c U.unop (s₁ + s₂) n).trans
                    ((congrArg ((c.ι.app n).hom.app (op (V U.unop n)))
                        (restrictToKset_add j n U.unop s₁ s₂)).trans
                      ((map_add _ _ _).trans
                        ((congrArg₂ (· + ·) (hdesc_spec c U.unop s₁ n).symm
                            (hdesc_spec c U.unop s₂ n).symm).trans
                          (map_add _ _ _).symm))) }
          naturality := fun U U' i => by
            ext s
            change descFun c U'.unop (ZSheaf.1.map i s) =
              c.pt.1.map i (descFun c U.unop s)
            apply c.pt.eq_of_locally_eq' (V U'.unop) U'.unop
              (fun n => Opens.infLELeft _ _) (hcover U'.unop)
            intro n
            have hle : V U'.unop n ≤ V U.unop n :=
              fun q hq => ⟨i.unop.le hq.1, hq.2⟩
            have hfac : i ≫ (Opens.infLELeft U'.unop ⟨Kset j n, Kset_isOpen j n⟩).op =
                (Opens.infLELeft U.unop ⟨Kset j n, Kset_isOpen j n⟩).op ≫ (homOfLE hle).op := rfl
            symm
            calc c.pt.1.map (Opens.infLELeft U'.unop _).op (c.pt.1.map i (descFun c U.unop s))
                = c.pt.1.map (i ≫ (Opens.infLELeft U'.unop _).op) (descFun c U.unop s) := by
                    rw [Functor.map_comp]; rfl
              _ = c.pt.1.map (homOfLE hle).op
                    (c.pt.1.map (Opens.infLELeft U.unop _).op (descFun c U.unop s)) := by
                    rw [hfac, Functor.map_comp]; rfl
              _ = c.pt.1.map (homOfLE hle).op
                    ((c.ι.app n).hom.app (op (V U.unop n)) (restrictToKset j n U.unop s)) :=
                    congrArg (c.pt.1.map (homOfLE hle).op) (hdesc_spec c U.unop s n)
              _ = (c.ι.app n).hom.app (op (V U'.unop n))
                    (((Fdiag j).obj n).1.map (homOfLE hle).op (restrictToKset j n U.unop s)) := by
                    exact (ConcreteCategory.congr_hom ((c.ι.app n).hom.naturality (homOfLE hle).op)
                      (restrictToKset j n U.unop s)).symm
              _ = (c.ι.app n).hom.app (op (V U'.unop n))
                    (restrictToKset j n U'.unop (ZSheaf.1.map i s)) := by
                    congr 1
              _ = c.pt.1.map (Opens.infLELeft U'.unop _).op
                    (descFun c U'.unop (ZSheaf.1.map i s)) := (hdesc_spec _ _ _ _).symm } }
  refine
    { desc := descHom
      fac := fun c n => by
        apply Sheaf.hom_ext
        ext U s
        change descFun c U.unop ((subSheafIncl (Set.subset_univ _)).hom.app U s) =
          (c.ι.app n).hom.app U s
        apply c.pt.eq_of_locally_eq' (V U.unop) U.unop
          (fun m => Opens.infLELeft _ _) (hcover U.unop)
        intro m
        set k := max n m
        have hnk : n ≤ k := le_max_left n m
        have hmk : m ≤ k := le_max_right n m
        have hnat := ConcreteCategory.congr_hom
          ((c.ι.app n).hom.naturality (Opens.infLELeft U.unop ⟨Kset j m, Kset_isOpen j m⟩).op) s
        have hwn := ConcreteCategory.congr_hom
          (congrArg (fun f : (Fdiag j).obj n ⟶ c.pt => f.hom.app (op (V U.unop m)))
            (c.w (homOfLE hnk)))
          (((Fdiag j).obj n).1.map (Opens.infLELeft U.unop _).op s)
        have hwm := ConcreteCategory.congr_hom
          (congrArg (fun f : (Fdiag j).obj m ⟶ c.pt => f.hom.app (op (V U.unop m)))
            (c.w (homOfLE hmk)))
          (restrictToKset j m U.unop ((subSheafIncl (Set.subset_univ _)).hom.app U s))
        have hsec : ((Fdiag j).map (homOfLE hmk)).hom.app (op (V U.unop m))
              (restrictToKset j m U.unop ((subSheafIncl (Set.subset_univ _)).hom.app U s)) =
            ((Fdiag j).map (homOfLE hnk)).hom.app (op (V U.unop m))
              (((Fdiag j).obj n).1.map (Opens.infLELeft U.unop ⟨Kset j m, Kset_isOpen j m⟩).op s) := by
          apply Subtype.ext
          ext ⟨q, hq⟩
          rfl
        exact (hdesc_spec c U.unop _ m).trans
          (hwm.symm.trans ((congrArg ((c.ι.app k).hom.app (op (V U.unop m))) hsec).trans
            (hwn.trans hnat)))
      uniq := fun c g hg => by
        apply Sheaf.hom_ext
        ext U s
        change g.hom.app U s = descFun c U.unop s
        apply c.pt.eq_of_locally_eq' (V U.unop) U.unop
          (fun n => Opens.infLELeft _ _) (hcover U.unop)
        intro n
        have hnat := ConcreteCategory.congr_hom
          (g.hom.naturality (Opens.infLELeft U.unop ⟨Kset j n, Kset_isOpen j n⟩).op) s
        have hgn := ConcreteCategory.congr_hom
          (congrArg (fun f : (Fdiag j).obj n ⟶ c.pt => f.hom.app (op (V U.unop n))) (hg n))
          (restrictToKset j n U.unop s)
        have hsec : ZSheaf.1.map (Opens.infLELeft U.unop ⟨Kset j n, Kset_isOpen j n⟩).op s =
            ((coconeZ j).ι.app n).hom.app (op (V U.unop n)) (restrictToKset j n U.unop s) := by
          apply Subtype.ext
          ext ⟨q, hq⟩
          rfl
        have hstep1 : c.pt.1.map (Opens.infLELeft U.unop ⟨Kset j n, Kset_isOpen j n⟩).op
              (g.hom.app U s) =
            g.hom.app (op (V U.unop n))
              (ZSheaf.1.map (Opens.infLELeft U.unop ⟨Kset j n, Kset_isOpen j n⟩).op s) :=
          hnat.symm
        have hstep2 : g.hom.app (op (V U.unop n))
              (ZSheaf.1.map (Opens.infLELeft U.unop ⟨Kset j n, Kset_isOpen j n⟩).op s) =
            g.hom.app (op (V U.unop n))
              (((coconeZ j).ι.app n).hom.app (op (V U.unop n)) (restrictToKset j n U.unop s)) :=
          congrArg (g.hom.app (op (V U.unop n))) hsec
        exact (hstep1.trans (hstep2.trans hgn)).trans (hdesc_spec c U.unop s n).symm }

private noncomputable def colimitIsoZ (j : JIdx) : colimit (Fdiag j) ≅ ZSheaf :=
  colimit.isoColimitCocone ⟨coconeZ j, isColimitCoconeZ j⟩

private lemma colimit_ι_comp_colimitIsoZ (j : JIdx) (n : ℕ) :
    colimit.ι (Fdiag j) n ≫ (colimitIsoZ j).hom = subSheafIncl (Set.subset_univ _) :=
  colimit.isoColimitCocone_ι_hom ⟨coconeZ j, isColimitCoconeZ j⟩ n

/-- The subgroup of functions `ℚ → JIdx → ℤ` vanishing outside `Kset j (α j)` on some open
neighborhood of `0` for some `α : JIdx → ℕ`. -/
private def vanishSubgroup : AddSubgroup (ℚ → JIdx → ℤ) where
  carrier :=
    { f | ∃ (U : Set ℚ) (α : JIdx → ℕ), IsOpen U ∧ (0 : ℚ) ∈ U ∧
      ∀ (q : ℚ), q ∈ U → ∀ (j : JIdx), q ∉ Kset j (α j) → f q j = 0 }
  zero_mem' := ⟨Set.univ, fun _ => 0, isOpen_univ, trivial, fun _ _ _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨U₁, α₁, hU₁, h0₁, hf⟩ ⟨U₂, α₂, hU₂, h0₂, hg⟩
    refine ⟨U₁ ∩ U₂, fun j => max (α₁ j) (α₂ j), hU₁.inter hU₂, ⟨h0₁, h0₂⟩, ?_⟩
    intro q hq j hnotK
    have hnot1 : q ∉ Kset j (α₁ j) := fun h => hnotK (Kset_mono j (le_max_left _ _) h)
    have hnot2 : q ∉ Kset j (α₂ j) := fun h => hnotK (Kset_mono j (le_max_right _ _) h)
    change f q j + g q j = 0
    rw [hf q hq.1 j hnot1, hg q hq.2 j hnot2, add_zero]
  neg_mem' := by
    rintro f ⟨U, α, hU, h0, hf⟩
    refine ⟨U, α, hU, h0, fun q hq j hnotK => ?_⟩
    change -(f q j) = 0
    rw [hf q hq j hnotK, neg_zero]

private lemma const_one_notMem_vanishSubgroup :
    (fun (_ : ℚ) (_ : JIdx) => (1 : ℤ)) ∉ vanishSubgroup := by
  rintro ⟨U, α, hU, h0, hvan⟩
  obtain ⟨j, q, hqU, hqNotK⟩ := exists_notMem_Kset_of_open_nhds_zero hU h0 α
  have h10 : (1 : ℤ) = 0 := hvan q hqU j hqNotK
  omega

/-- Direct skyscraper sheaf at `0 : ℚ` sending `U ↦ (PLift ((0 : ℚ) ∈ U) → A)`. -/
private noncomputable def skyZeroPresheaf (A : Type) [AddCommGroup A] :
    TopCat.Presheaf AddCommGrpCat.{0} X where
  obj U := AddCommGrpCat.of (PLift ((0 : ℚ) ∈ U.unop) → A)
  map i := AddCommGrpCat.ofHom
    { toFun := fun f hV => f ⟨i.unop.le hV.down⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

private lemma skyZeroPresheaf_isSheaf (A : Type) [AddCommGroup A] :
    (skyZeroPresheaf A).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hcomp
  let g : PLift ((0 : ℚ) ∈ (iSup U : Opens X)) → A := fun h0 =>
    let i := (Opens.mem_iSup.mp h0.down).choose
    sf i ⟨(Opens.mem_iSup.mp h0.down).choose_spec⟩
  have hg_eq : ∀ (i : ι) (hi : (0 : ℚ) ∈ U i),
      g ⟨(Opens.leSupr U i).le hi⟩ = sf i ⟨hi⟩ := by
    intro i hi
    have h0 : (0 : ℚ) ∈ (iSup U : Opens X) := (Opens.leSupr U i).le hi
    have h := congrFun (hcomp (Opens.mem_iSup.mp h0).choose i)
      ⟨⟨(Opens.mem_iSup.mp h0).choose_spec, hi⟩⟩
    exact h
  refine ⟨g, fun i => funext fun hi => hg_eq i hi.down, fun g' hg' => funext fun h0 => ?_⟩
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp h0.down
  exact (congrFun (hg' i) ⟨hi⟩).trans (hg_eq i hi).symm

private noncomputable def skyZeroSheaf (A : Type) [AddCommGroup A] :
    TopCat.Sheaf AddCommGrpCat.{0} X :=
  ⟨skyZeroPresheaf A, skyZeroPresheaf_isSheaf A⟩

private noncomputable abbrev prodZ : TopCat.Sheaf AddCommGrpCat.{0} X :=
  ∏ᶜ fun _ : JIdx => ZSheaf

private noncomputable def evalSec (U : Opens X) :
    prodZ.1.obj (op U) →+ (ℚ → JIdx → ℤ) where
  toFun s q j :=
    if hq : q ∈ U then
      ((Limits.Pi.π (fun _ : JIdx => ZSheaf) j).hom.app (op U) s).1 ⟨q, hq⟩
    else 0
  map_zero' := by
    funext q j
    by_cases hq : q ∈ U
    · simp only [dif_pos hq, map_zero]
      rfl
    · simp only [dif_neg hq]
      rfl
  map_add' s₁ s₂ := by
    funext q j
    dsimp only [Pi.add_apply]
    by_cases hq : q ∈ U
    · simp only [dif_pos hq, map_add]
      rfl
    · simp only [dif_neg hq, add_zero]

private noncomputable def testMorphism :
    prodZ ⟶ skyZeroSheaf ((ℚ → JIdx → ℤ) ⧸ vanishSubgroup) where
  hom :=
    { app := fun U =>
        AddCommGrpCat.ofHom
          { toFun := fun s _h0 => QuotientAddGroup.mk (evalSec U.unop s)
            map_zero' := by funext _; simp
            map_add' := fun s₁ s₂ => by funext _; simp }
      naturality := fun U V i => by
        ext s
        funext hV
        change QuotientAddGroup.mk (evalSec V.unop (prodZ.1.map i s)) =
          QuotientAddGroup.mk (evalSec U.unop s)
        rw [QuotientAddGroup.eq]
        refine ⟨V.unop.1, fun _ => 0, V.unop.isOpen, hV.down, fun q hq j _ => ?_⟩
        have hqV : q ∈ V.unop := hq
        have hqU : q ∈ U.unop := i.unop.le hqV
        change -(evalSec V.unop (prodZ.1.map i s) q j) + evalSec U.unop s q j = 0
        have hevV : evalSec V.unop (prodZ.1.map i s) q j =
            ((Limits.Pi.π (fun _ : JIdx => ZSheaf) j).hom.app V (prodZ.1.map i s)).1 ⟨q, hqV⟩ :=
          dif_pos hqV
        have hevU : evalSec U.unop s q j =
            ((Limits.Pi.π (fun _ : JIdx => ZSheaf) j).hom.app U s).1 ⟨q, hqU⟩ :=
          dif_pos hqU
        rw [hevV, hevU]
        have hnat := ConcreteCategory.congr_hom
          ((Limits.Pi.π (fun _ : JIdx => ZSheaf) j).hom.naturality i) s
        have hpt : ((Limits.Pi.π (fun _ : JIdx => ZSheaf) j).hom.app V (prodZ.1.map i s)).1
              ⟨q, hqV⟩ =
            ((Limits.Pi.π (fun _ : JIdx => ZSheaf) j).hom.app U s).1 ⟨q, hqU⟩ :=
          congrArg (fun f : subGroup Set.univ V.unop => f.1 ⟨q, hqV⟩) hnat
        exact (congrArg (fun z : ℤ =>
            -z + ((Limits.Pi.π (fun _ : JIdx => ZSheaf) j).hom.app U s).1 ⟨q, hqU⟩) hpt).trans
          (neg_add_cancel _) }

private lemma testMorphism_ne_zero : testMorphism ≠ 0 := by
  intro hzero
  let diag : ZSheaf ⟶ prodZ := Limits.Pi.lift fun _ : JIdx => 𝟙 ZSheaf
  let oneZ : ZSheaf.1.obj (op (⊤ : Opens X)) :=
    ⟨LocallyConstant.const _ (1 : ℤ), fun _ h => (h trivial).elim⟩
  let oneDiag : prodZ.1.obj (op (⊤ : Opens X)) := diag.hom.app (op ⊤) oneZ
  have heval : evalSec ⊤ oneDiag = fun (_ : ℚ) (_ : JIdx) => (1 : ℤ) := by
    funext q j
    have hqt : q ∈ (⊤ : Opens X) := trivial
    have hev : evalSec ⊤ oneDiag q j =
        ((Limits.Pi.π (fun _ : JIdx => ZSheaf) j).hom.app (op ⊤) oneDiag).1 ⟨q, hqt⟩ :=
      dif_pos hqt
    rw [hev]
    have hπ : diag ≫ Limits.Pi.π (fun _ : JIdx => ZSheaf) j = 𝟙 ZSheaf :=
      Limits.Pi.lift_π (fun _ : JIdx => 𝟙 ZSheaf) j
    have hπ_app := ConcreteCategory.congr_hom
      (congrArg (fun k : ZSheaf ⟶ ZSheaf => k.hom.app (op (⊤ : Opens X))) hπ) oneZ
    exact congrArg (fun f : subGroup Set.univ (⊤ : Opens X) => f.1 ⟨q, trivial⟩) hπ_app
  have happ : testMorphism.hom.app (op (⊤ : Opens X)) oneDiag ⟨trivial⟩ =
      (0 : (ℚ → JIdx → ℤ) ⧸ vanishSubgroup) := by
    rw [hzero]
    rfl
  change QuotientAddGroup.mk (evalSec ⊤ oneDiag) = 0 at happ
  rw [heval, QuotientAddGroup.eq_zero_iff] at happ
  exact const_one_notMem_vanishSubgroup happ

private lemma piMap_incl_comp_testMorphism (α : JIdx → ℕ) :
    (Limits.Pi.map fun j : JIdx =>
      (subSheafIncl (Set.subset_univ (Kset j (α j))) : (Fdiag j).obj (α j) ⟶ ZSheaf)) ≫
      testMorphism = 0 := by
  apply Sheaf.hom_ext
  ext U t
  funext h0
  change QuotientAddGroup.mk (evalSec U.unop
      ((Limits.Pi.map fun j : JIdx =>
        (subSheafIncl (Set.subset_univ (Kset j (α j))) :
          (Fdiag j).obj (α j) ⟶ ZSheaf)).hom.app U t)) = 0
  rw [QuotientAddGroup.eq_zero_iff]
  refine ⟨U.unop.1, α, U.unop.isOpen, h0.down, fun q hq j hnotK => ?_⟩
  have hq' : q ∈ U.unop := hq
  have hev : evalSec U.unop
      ((Limits.Pi.map fun j : JIdx =>
        (subSheafIncl (Set.subset_univ (Kset j (α j))) :
          (Fdiag j).obj (α j) ⟶ ZSheaf)).hom.app U t) q j =
      ((Limits.Pi.π (fun _ : JIdx => ZSheaf) j).hom.app (op U.unop)
        ((Limits.Pi.map fun j : JIdx =>
          (subSheafIncl (Set.subset_univ (Kset j (α j))) :
            (Fdiag j).obj (α j) ⟶ ZSheaf)).hom.app U t)).1 ⟨q, hq'⟩ :=
    dif_pos hq'
  rw [hev]
  have hπ : (Limits.Pi.map fun j : JIdx =>
        (subSheafIncl (Set.subset_univ (Kset j (α j))) : (Fdiag j).obj (α j) ⟶ ZSheaf)) ≫
      Limits.Pi.π (fun _ : JIdx => ZSheaf) j =
      Limits.Pi.π (fun j : JIdx => (Fdiag j).obj (α j)) j ≫
        (subSheafIncl (Set.subset_univ (Kset j (α j))) : (Fdiag j).obj (α j) ⟶ ZSheaf) :=
    Limits.Pi.map_π _ _
  have hπ_app := ConcreteCategory.congr_hom
    (congrArg (fun k : (∏ᶜ fun j : JIdx => (Fdiag j).obj (α j)) ⟶ ZSheaf =>
      k.hom.app U) hπ) t
  have hval := congrArg (fun f : subGroup Set.univ U.unop => f.1 ⟨q, hq'⟩) hπ_app
  exact hval.trans
    (((Limits.Pi.π (fun j : JIdx => (Fdiag j).obj (α j)) j).hom.app U t).2 ⟨q, hq'⟩ hnotK)

private lemma not_epi_ab6Comparison_Fdiag :
    ¬ Epi (ab6Comparison JIdx (fun _ => ℕ) Fdiag) := by
  intro hepi
  let prodIso : (∏ᶜ fun j : JIdx => colimit (Fdiag j)) ≅ prodZ :=
    Limits.Pi.mapIso colimitIsoZ
  have hcomp_zero :
      (ab6Comparison JIdx (fun _ => ℕ) Fdiag ≫ prodIso.hom) ≫ testMorphism = 0 := by
    apply colimit.hom_ext
    intro α
    rw [Category.assoc, ← Category.assoc (colimit.ι _ α), ab6Comparison, colimit.ι_desc]
    have hpi : (Limits.Pi.map fun j : JIdx => colimit.ι (Fdiag j) (α j)) ≫ prodIso.hom =
        Limits.Pi.map fun j : JIdx =>
          (subSheafIncl (Set.subset_univ (Kset j (α j))) : (Fdiag j).obj (α j) ⟶ ZSheaf) := by
      apply Limits.Pi.hom_ext
      intro j
      change ((Limits.Pi.map fun j : JIdx => colimit.ι (Fdiag j) (α j)) ≫
          (Limits.Pi.map fun j : JIdx => (colimitIsoZ j).hom)) ≫
          Limits.Pi.π (fun _ : JIdx => ZSheaf) j =
        (Limits.Pi.map fun j : JIdx =>
          (subSheafIncl (Set.subset_univ (Kset j (α j))) : (Fdiag j).obj (α j) ⟶ ZSheaf)) ≫
          Limits.Pi.π (fun _ : JIdx => ZSheaf) j
      rw [Category.assoc, Limits.Pi.map_π, ← Category.assoc, Limits.Pi.map_π,
        Category.assoc, colimit_ι_comp_colimitIsoZ]
      exact (Limits.Pi.map_π
        (fun j : JIdx =>
          (subSheafIncl (Set.subset_univ (Kset j (α j))) : (Fdiag j).obj (α j) ⟶ ZSheaf)) j).symm
    have h1 : (Limits.Pi.map fun j : JIdx => colimit.ι (Fdiag j) (α j)) ≫
          (prodIso.hom ≫ testMorphism) =
        ((Limits.Pi.map fun j : JIdx => colimit.ι (Fdiag j) (α j)) ≫ prodIso.hom) ≫
          testMorphism := (Category.assoc _ _ _).symm
    have h2 : ((Limits.Pi.map fun j : JIdx => colimit.ι (Fdiag j) (α j)) ≫ prodIso.hom) ≫
          testMorphism = 0 :=
      (congrArg (· ≫ testMorphism) hpi).trans (piMap_incl_comp_testMorphism α)
    exact (h1.trans h2).trans comp_zero.symm
  have hepi_comp : Epi (ab6Comparison JIdx (fun _ => ℕ) Fdiag ≫ prodIso.hom) :=
    epi_comp _ _
  have hθ0 : testMorphism = 0 := by
    apply (cancel_epi (ab6Comparison JIdx (fun _ => ℕ) Fdiag ≫ prodIso.hom)).mp
    rw [hcomp_zero, comp_zero]
  exact testMorphism_ne_zero hθ0

theorem main_aux : type_of% @OMA.S_mo_372867.main := by
  have hpart2 :
      ∃ (J : Type) (F : J → (ℕ ⥤ TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of ℚ))),
        (∀ (j : J) (n m : ℕ) (h : n ≤ m), Mono ((F j).map (homOfLE h))) ∧
        ¬ Epi (ab6Comparison J (fun _ => ℕ) F) :=
    ⟨JIdx, Fdiag, fun j _ _ h => mono_subSheafIncl (Kset_mono j h), not_epi_ab6Comparison_Fdiag⟩
  refine ⟨?_, hpart2⟩
  intro hall
  have hab6 : SatisfiesAB6 (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) :=
    hall (Opens X) (Opens.grothendieckTopology X)
  have hiso : IsIso (ab6Comparison JIdx (fun _ => ℕ) Fdiag) :=
    hab6 JIdx (fun _ => ℕ) Fdiag
  exact not_epi_ab6Comparison_Fdiag inferInstance

end OMA.P_mo_372867

theorem OMA.solution : type_of% @OMA.S_mo_372867.main :=
  OMA.P_mo_372867.main_aux
