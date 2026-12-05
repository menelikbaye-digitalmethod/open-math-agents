import OMAStatements.S_mo_286584
import Mathlib

open CategoryTheory Limits

universe w u v

namespace OMAmo286584

lemma inj_pi {C : Type*} [Category C] {β : Type*} (c : β → C) [HasProduct c]
    [∀ b, Injective (c b)] : Injective (∏ᶜ c) where
  factors g f _ := by
    refine ⟨Pi.lift fun b => Injective.factorThru (g ≫ Pi.π c _) f, ?_⟩
    ext b
    simp only [Category.assoc, limit.lift_π, Fan.mk_π_app, Injective.comp_factorThru]

lemma proj_sigma {C : Type*} [Category C] {β : Type*} (c : β → C) [HasCoproduct c]
    [∀ b, Projective (c b)] : Projective (∐ c) where
  factors g f _ := by
    refine ⟨Sigma.desc fun b => Projective.factorThru (Sigma.ι c _ ≫ g) f, ?_⟩
    ext b
    simp only [colimit.ι_desc_assoc, Cofan.mk_ι_app, Projective.factorThru_comp]

variable {J : Type w} [SmallCategory J] {D : Type u} [Category.{v} D] [Abelian D]
  [IsGrothendieckAbelian.{w} D]

instance evPM (k : J) : ((evaluation J D).obj k).PreservesMonomorphisms :=
  ⟨fun f hf => (NatTrans.mono_iff_mono_app' D f).1 hf k⟩

instance evPE (k : J) : ((evaluation J D).obj k).PreservesEpimorphisms :=
  ⟨fun f hf => (NatTrans.epi_iff_epi_app' D f).1 hf k⟩

instance constPE : (Functor.const J : D ⥤ J ⥤ D).PreservesEpimorphisms :=
  ⟨fun f hf => by
    apply NatTrans.epi_of_epi_app⟩

lemma enoughInj : EnoughInjectives (J ⥤ D) := by
  constructor
  intro F
  let I : J → D := fun j => Injective.under (F.obj j)
  let G : J → (J ⥤ D) := fun j => (evaluationRightAdjoint D j).obj (I j)
  have hG : ∀ j, Injective (G j) := fun j =>
    (evaluationAdjunctionLeft D j).map_injective (I j) inferInstance
  let φ : ∀ j, F ⟶ G j := fun j =>
    ((evaluationAdjunctionLeft D j).homEquiv F (I j)) (Injective.ι (F.obj j))
  let μ : F ⟶ ∏ᶜ G := Pi.lift φ
  have hμ : Mono μ := by
    rw [NatTrans.mono_iff_mono_app' D]
    intro k
    have e : ((evaluationAdjunctionLeft D k).homEquiv F (I k)).symm (μ ≫ Pi.π G k)
        = Injective.ι (F.obj k) := by
      simp only [μ, φ, Pi.lift_π, Equiv.symm_apply_apply]
    rw [Adjunction.homEquiv_counit] at e
    have h : μ.app k ≫ ((Pi.π G k).app k ≫ (evaluationAdjunctionLeft D k).counit.app (I k))
        = Injective.ι (F.obj k) := by
      rw [← Category.assoc]; exact e
    have : Mono (μ.app k ≫ ((Pi.π G k).app k ≫
        (evaluationAdjunctionLeft D k).counit.app (I k))) := by
      rw [h]; infer_instance
    exact mono_of_mono _ ((Pi.π G k).app k ≫ (evaluationAdjunctionLeft D k).counit.app (I k))
  exact ⟨{ J := ∏ᶜ G, injective := inj_pi G, f := μ, mono := hμ }⟩

lemma enoughProj_functor [EnoughProjectives D] : EnoughProjectives (J ⥤ D) := by
  constructor
  intro F
  let P : J → D := fun j => Projective.over (F.obj j)
  let G : J → (J ⥤ D) := fun j => (evaluationLeftAdjoint D j).obj (P j)
  have hG : ∀ j, Projective (G j) := fun j =>
    (evaluationAdjunctionRight D j).map_projective (P j) inferInstance
  let φ : ∀ j, G j ⟶ F := fun j =>
    ((evaluationAdjunctionRight D j).homEquiv (P j) F).symm (Projective.π (F.obj j))
  let μ : ∐ G ⟶ F := Sigma.desc φ
  have hμ : Epi μ := by
    rw [NatTrans.epi_iff_epi_app' D]
    intro k
    have e : ((evaluationAdjunctionRight D k).homEquiv (P k) F) (Sigma.ι G k ≫ μ)
        = Projective.π (F.obj k) := by
      simp only [μ, φ, Sigma.ι_desc, Equiv.apply_symm_apply]
    rw [Adjunction.homEquiv_unit] at e
    have h : ((evaluationAdjunctionRight D k).unit.app (P k) ≫ (Sigma.ι G k).app k) ≫ μ.app k
        = Projective.π (F.obj k) := by
      rw [Category.assoc]; exact e
    have : Epi (((evaluationAdjunctionRight D k).unit.app (P k) ≫ (Sigma.ι G k).app k)
        ≫ μ.app k) := by
      rw [h]; infer_instance
    exact epi_of_epi ((evaluationAdjunctionRight D k).unit.app (P k) ≫ (Sigma.ι G k).app k) (μ.app k)
  exact ⟨{ p := ∐ G, projective := proj_sigma G, f := μ, epi := hμ }⟩

lemma enoughProj_base [Nonempty J] [EnoughProjectives (J ⥤ D)] : EnoughProjectives D := by
  constructor
  intro X
  obtain ⟨j⟩ := (inferInstance : Nonempty J)
  let adj := (evaluationAdjunctionRight D j).comp (colimConstAdj (J := J) (C := D))
  let Q : J ⥤ D := Projective.over ((evaluationLeftAdjoint D j).obj X)
  let pr : Q ⟶ (evaluationLeftAdjoint D j).obj X := Projective.π _
  have hQ : Projective (colim.obj Q) := colimConstAdj.map_projective Q inferInstance
  have tri := adj.right_triangle_components X
  have : IsSplitEpi (adj.counit.app X) := IsSplitEpi.mk' ⟨adj.unit.app X, by exact tri⟩
  exact ⟨{ p := colim.obj Q, projective := hQ, f := colim.map pr ≫ adj.counit.app X, epi := epi_comp _ _ }⟩

theorem main_thm : ∀ (J : Type w) [SmallCategory J] [Nonempty J]
    (D : Type u) [Category.{v} D] [Abelian D] [IsGrothendieckAbelian.{w} D],
    EnoughInjectives (J ⥤ D) ∧ (EnoughProjectives (J ⥤ D) ↔ EnoughProjectives D) := by
  intro J _ _ D _ _ _
  exact ⟨enoughInj, fun _ => enoughProj_base (J := J), fun _ => enoughProj_functor (J := J)⟩

end OMAmo286584

theorem OMA.solution : type_of% @OMA.S_mo_286584.main := by
  intro J _ _ D _ _ _
  exact OMAmo286584.main_thm J D
