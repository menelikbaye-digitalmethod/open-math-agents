import OMAStatements.S_mo_343614
import Mathlib
open OMA.S_mo_343614 TopologicalSpace
private theorem value {Y : Type*} [TopologicalSpace Y] (m : MapToLine Y) (V : Opens ℝ) (f : SmoothOn V) (y : {y : Y // m.base y ∈ V}) : m.pull V f y = f.val (m.base y.val) := by
  let c := f.val (m.base y.val)
  let g : SmoothOn V := ⟨fun _ => c, contDiffOn_const⟩
  have h := (m.local_eq V ⟨f.val - g.val, f.property.sub g.property⟩ y).2 (sub_self c)
  rw [m.sub_eq] at h
  exact (sub_eq_zero.mp h).trans (m.const_eq V c y)
private theorem coord {Y : Type*} [TopologicalSpace Y] (m : MapToLine Y) : coordinate m = m.base := by
  ext y
  exact value m ⊤ ⟨id, contDiffOn_id⟩ ⟨y,trivial⟩
theorem OMA.solution : type_of% @OMA.S_mo_343614.main := by
  intro X _ U
  constructor
  · intro m n h
    rw [coord, coord] at h
    cases m with | mk b p r c s t l =>
      cases n with | mk d q R C S T L =>
        change b = d at h
        subst d
        have hp : p = q := by
          funext V f
          ext y
          exact (value (⟨b,p,r,c,s,t,l⟩ : MapToLine U) V f y).trans (value (⟨b,q,R,C,S,T,L⟩ : MapToLine U) V f y).symm
        subst q
        rfl
  · intro b
    let m : MapToLine U := {
      base := b
      pull := fun V f => ⟨fun y => f.val (b y.val), f.property.continuousOn.comp_continuous (b.continuous.comp continuous_subtype_val) (fun y => y.property)⟩
      restrict_eq := fun _ _ _ _ _ e y hy => e (b y) hy
      const_eq := fun _ _ _ => rfl
      sub_eq := fun _ _ _ _ => rfl
      mul_eq := fun _ _ _ _ => rfl
      local_eq := fun _ _ _ => Iff.rfl }
    exact ⟨m, coord m⟩
