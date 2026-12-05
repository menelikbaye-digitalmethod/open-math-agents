import OMAStatements.S_mo_509747
import Mathlib
namespace CE
abbrev M (t : unitInterval) : Type := {x : Bool // x = false ∨ (1/2:ℝ) < t.1}

noncomputable def cA (t : unitInterval) : OpenPartialHomeomorph (M t) (Fin 0 → ℝ) where
  toFun _ := fun i => i.elim0
  invFun _ := ⟨false, Or.inl rfl⟩
  source := {x | x.1 = false}
  target := Set.univ
  map_source' := by intro x _; trivial
  map_target' := by intro x _; rfl
  left_inv' := by intro x hx; exact Subtype.ext hx.symm
  right_inv' := by intro y _; exact Subsingleton.elim _ _
  open_source := isOpen_discrete _
  open_target := isOpen_univ
  continuousOn_toFun := continuousOn_const
  continuousOn_invFun := continuousOn_const

noncomputable def cB (t : unitInterval) : OpenPartialHomeomorph (M t) (Fin 0 → ℝ) where
  toFun _ := fun i => i.elim0
  invFun _ := if h : (1/2:ℝ) < t.1 then ⟨true, Or.inr h⟩ else ⟨false, Or.inl rfl⟩
  source := {x | x.1 = true}
  target := {x | (1/2:ℝ) < t.1}
  map_source' := by
    intro x hx
    have hx : x.1 = true := hx
    rcases x.2 with h | h
    · rw [h] at hx; exact absurd hx (by simp)
    · exact h
  map_target' := by intro x hx; have h : (1/2:ℝ) < t.1 := hx; change (dite _ _ _ : M t).1 = true; rw [dif_pos h]
  left_inv' := by
    intro x hx
    have hx : x.1 = true := hx
    have : (1/2:ℝ) < t.1 := by
      rcases x.2 with h | h
      · rw [h] at hx; exact absurd hx (by simp)
      · exact h
    simp only [this, dif_pos]; exact Subtype.ext hx.symm
  right_inv' := by intro y _; exact Subsingleton.elim _ _
  open_source := isOpen_discrete _
  open_target := isOpen_const
  continuousOn_toFun := continuousOn_const
  continuousOn_invFun := continuousOn_const

noncomputable def ph (t : unitInterval) (j : Bool) : OpenPartialHomeomorph (M t) (Fin 0 → ℝ) :=
  if j then cB t else cA t

end CE

theorem CE.h1 : ∀ t (x : CE.M t), ∃ j, x ∈ (CE.ph t j).source := by
  intro t x
  by_cases hx : x.1 = false
  · exact ⟨false, by simp [CE.ph, CE.cA, hx]⟩
  · exact ⟨true, by simp [CE.ph, CE.cB] <;> simpa using hx⟩
@[simp] theorem CE.symmA (t : unitInterval) (y : Fin 0 → ℝ) : (CE.cA t).symm y = ⟨false, Or.inl rfl⟩ := rfl
@[simp] theorem CE.symmB (t : unitInterval) (y : Fin 0 → ℝ) : (CE.cB t).symm y =
    if h : (1/2:ℝ) < t.1 then ⟨true, Or.inr h⟩ else ⟨false, Or.inl rfl⟩ := rfl
@[simp] theorem CE.srcA (t : unitInterval) : (CE.cA t).source = {x | x.1 = false} := rfl
@[simp] theorem CE.srcB (t : unitInterval) : (CE.cB t).source = {x | x.1 = true} := rfl
@[simp] theorem CE.tgtA (t : unitInterval) : (CE.cA t).target = Set.univ := rfl
@[simp] theorem CE.tgtB (t : unitInterval) : (CE.cB t).target = {x | (1/2:ℝ) < t.1} := rfl
theorem CE.h2 : ∀ i j : Bool,
    let S : Set ((Fin 0 → ℝ) × unitInterval) := {q | q.1 ∈ (CE.ph q.2 j).target ∧
          (CE.ph q.2 j).symm q.1 ∈ (CE.ph q.2 i).source}
    IsOpen S ∧ ContinuousOn
      (fun q : (Fin 0 → ℝ) × unitInterval =>
        ((CE.ph q.2 i) ((CE.ph q.2 j).symm q.1), q.2)) S := by
  intro i j
  dsimp only
  refine ⟨?_, ?_⟩
  · have hT : IsOpen {q : (Fin 0 → ℝ) × unitInterval | (1/2:ℝ) < q.2.1} :=
      isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)
    cases i <;> cases j
    · convert (isOpen_univ : IsOpen (Set.univ : Set ((Fin 0 → ℝ) × unitInterval))) using 1
      ext q; simp [CE.ph]
    · convert (isOpen_empty : IsOpen (∅ : Set ((Fin 0 → ℝ) × unitInterval))) using 1
      ext q; by_cases h : (2⁻¹:ℝ) < q.2.1 <;> simp [CE.ph, h]
    · convert (isOpen_empty : IsOpen (∅ : Set ((Fin 0 → ℝ) × unitInterval))) using 1
      ext q; simp [CE.ph]
    · convert hT using 1
      ext q; by_cases h : (2⁻¹:ℝ) < q.2.1 <;> simp [CE.ph, h]
  · have : (fun q : (Fin 0 → ℝ) × unitInterval => ((CE.ph q.2 i) ((CE.ph q.2 j).symm q.1), q.2)) = fun q => ((fun i => i.elim0 : Fin 0 → ℝ), q.2) := by
      funext q; exact Prod.ext (Subsingleton.elim _ _) rfl
    rw [this]
    exact (continuous_const.prodMk continuous_snd).continuousOn

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_509747.main) := by
  intro H
  have h1 := CE.h1
  have h2 := CE.h2
  obtain ⟨e⟩ := H 0 CE.M Bool CE.ph h1 h2
  have z : ((0:unitInterval):ℝ) = 0 := rfl
  have h0 : Subsingleton (CE.M 0) := ⟨fun a b => by
    apply Subtype.ext
    rcases a.2 with h | h <;> rcases b.2 with h' | h'
    · rw [h, h']
    · exfalso; rw [z] at h'; norm_num at h'
    · exfalso; rw [z] at h; norm_num at h
    · exfalso; rw [z] at h; norm_num at h⟩
  have := e.symm.injective (Subsingleton.elim (e.symm (⟨false, Or.inl rfl⟩ : CE.M 1)) (e.symm (⟨true, Or.inr (by norm_num)⟩ : CE.M 1)))
  exact absurd (congrArg (fun z : CE.M 1 => z.1) this) (by simp)
