import OMAStatements.S_mo_68470
import Mathlib
open CategoryTheory
private noncomputable def label (x : ℚ) : Bool := decide (x = 0)
private abbrev Q := TopCat.of ℚ
private abbrev B := TopCat.of Bool
private noncomputable def labMap : TopCat.toSSet.obj Q ⟶ TopCat.toSSet.obj B where
  app n := ↾fun s => by
    let u : SimplexCategory.toTop.obj n.unop ⟶ Q := s.down
    let v : C(ULift (stdSimplex ℝ (Fin (n.unop.len+1))), ℚ) := u.hom
    letI : PreconnectedSpace (stdSimplex ℝ (Fin (n.unop.len+1))) := isPreconnected_iff_preconnectedSpace.mp (Convex.isPreconnected (convex_stdSimplex ℝ _))
    have hc := isPreconnected_range (v.continuous.comp Homeomorph.ulift.symm.continuous)
    have he (a b : ULift (stdSimplex ℝ (Fin (n.unop.len+1)))) : v a = v b := hc.subsingleton ⟨a.down,rfl⟩ ⟨b.down,rfl⟩
    refine ULift.up (TopCat.ofHom (Y := Bool) ⟨fun t => label (v t), ?_⟩)
    let a : ULift (stdSimplex ℝ (Fin (n.unop.len+1))) := ⟨stdSimplex.vertex (S := ℝ) 0⟩
    exact continuous_const.congr (fun t => congrArg label (he a t))
  naturality _ _ _ := rfl

theorem OMA.solution : type_of% @OMA.S_mo_68470.main := by
  refine ⟨Q, labMap, ?_⟩
  rintro ⟨g, ⟨H⟩⟩
  let e := sSetTopAdj.counit.app B
  have eq : SSet.toTop.map labMap ≫ e = sSetTopAdj.counit.app Q ≫ (g ≫ e) := by
    ext x
    letI : TotallyDisconnectedSpace ((𝟭 TopCat).obj B) := inferInstanceAs (TotallyDisconnectedSpace Bool)
    have h := isPreconnected_range (e.hom.continuous.comp (H.continuous.comp (continuous_id.prodMk continuous_const : Continuous (fun t : unitInterval => (t,x)))))
    exact h.subsingleton ⟨0, congrArg e.hom (H.apply_zero x)⟩ ⟨1, congrArg e.hom (H.apply_one x)⟩
  have hh : labMap = TopCat.toSSet.map (g ≫ e) := by
    apply (sSetTopAdj.homEquiv _ _).symm.injective
    simpa [Adjunction.homEquiv_counit, e] using eq
  have vals (x : ℚ) : label x = (g ≫ e) x := by
    let n := Opposite.op (SimplexCategory.mk 0)
    let s : (TopCat.toSSet.obj Q).obj n := ULift.up (TopCat.ofHom (ContinuousMap.const _ x))
    let a : SimplexCategory.toTop.obj n.unop := ULift.up (stdSimplex.vertex (S := ℝ) (0 : Fin 1))
    exact congrArg (fun k : TopCat.toSSet.obj Q ⟶ TopCat.toSSet.obj B => ((k.app n s).down : SimplexCategory.toTop.obj n.unop ⟶ B).hom a) hh
  have hc : Continuous label := by rw [funext vals]; exact (g ≫ e).hom.continuous
  have ho := (isOpen_discrete ({true} : Set Bool)).preimage hc
  have hz : label ⁻¹' {true} = ({0} : Set ℚ) := by ext; simp [label]
  rw [hz] at ho
  exact (not_isOpen_singleton (x := (0 : ℚ))) ho
