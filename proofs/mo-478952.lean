import OMAStatements.S_mo_478952
import Mathlib

open CategoryTheory
open OMA.S_mo_478952

namespace OMA.P_mo_478952

/-- Every functor to a discrete category is a fibration. -/
theorem isFibered_discrete {X : Type} [Category.{0} X] (p : X ⥤ Discrete Bool) :
    p.IsFibered := by
  apply Functor.IsFibered.of_exists_isStronglyCartesian
  intro a R f
  obtain rfl : R = p.obj a := Discrete.ext (Discrete.eq_of_hom f)
  obtain rfl : f = p.map (𝟙 a) := Subsingleton.elim _ _
  exact ⟨a, 𝟙 a, inferInstance⟩

/-- The base category. -/
abbrev B0 := Discrete Bool

/-- The total category of `P`. -/
abbrev E0 := Discrete Bool × Fin 2

/-- The projection `P`. -/
abbrev P0 : E0 ⥤ B0 := CategoryTheory.Prod.fst B0 (Fin 2)

/-- The section `F`, picking the top object of each fiber. -/
def F0 : B0 ⥤ E0 := Functor.prod' (𝟭 B0) ((Functor.const B0).obj (1 : Fin 2))

/-- `F0` is a cartesian functor. -/
theorem F0_cart : IsCartesianFunctor P0 (𝟭 B0) F0 := by
  intro R S f a b φ hφ
  have ha : (𝟭 B0).obj a = R := IsHomLift.domain_eq (𝟭 B0) f φ
  have hb : (𝟭 B0).obj b = S := IsHomLift.codomain_eq (𝟭 B0) f φ
  have : P0.IsHomLift f (F0.map φ) :=
    IsHomLift.of_fac P0 f (F0.map φ) ha hb (Subsingleton.elim _ _)
  have : IsIso (F0.map φ) := inferInstance
  infer_instance

/-- `F0` is not a fibration. -/
theorem F0_not : ¬ F0.IsFibered := by
  intro h
  let f : ((⟨true⟩ : B0), (0 : Fin 2)) ⟶ F0.obj ⟨true⟩ :=
    (𝟙 _, homOfLE (by decide))
  obtain ⟨c, φ, hφ⟩ := Functor.IsPreFibered.exists_isCartesian' (p := F0) f
  have := IsHomLift.domain_eq F0 f φ
  have h2 := congrArg Prod.snd this
  simp [F0] at h2

/-- `P0` is not a discrete fibration. -/
theorem P0_not_discrete : ¬ IsDiscreteFibration P0 := by
  intro h
  let b : E0 := ((⟨true⟩ : B0), (1 : Fin 2))
  let g0 : ((⟨true⟩ : B0), (0 : Fin 2)) ⟶ b := (𝟙 _, homOfLE (by decide))
  have l0 : P0.IsHomLift (𝟙 (P0.obj b)) g0 :=
    IsHomLift.of_fac P0 _ g0 rfl rfl (Subsingleton.elim _ _)
  have l1 : P0.IsHomLift (𝟙 (P0.obj b)) (𝟙 b) :=
    IsHomLift.of_fac P0 _ (𝟙 b) rfl rfl (Subsingleton.elim _ _)
  obtain ⟨x, _, hu⟩ := h (𝟙 (P0.obj b))
  have e0 := hu ⟨_, g0⟩ l0
  have e1 := hu ⟨_, 𝟙 b⟩ l1
  have := congrArg (fun y => y.1.2) (e0.trans e1.symm)
  exact absurd this (by decide)

/-- `F0` picks a terminal object in each fiber. -/
theorem F0_term (R : B0) : IsFiberTerminal P0 R (F0.obj R) := by
  refine ⟨rfl, fun x hx => ?_⟩
  subst hx
  refine ⟨(𝟙 _, homOfLE (Fin.le_last _)), ?_, fun g _ => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  exact IsHomLift.of_fac P0 _ _ rfl rfl (Subsingleton.elim _ _)

end OMA.P_mo_478952

open OMA.P_mo_478952 in
theorem OMA.solution : type_of% @OMA.S_mo_478952.main := by
  intro h
  exact F0_not (h B0 E0 P0 F0 ⟨⟨⟨true⟩, ⟨false⟩, by simp⟩⟩ (isFibered_discrete _)
    P0_not_discrete
    (CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _)) F0_cart
    F0_term)
