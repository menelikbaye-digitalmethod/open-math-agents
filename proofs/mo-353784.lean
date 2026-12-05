import OMAStatements.S_mo_353784
import Mathlib
open OMA.S_mo_353784
private theorem negzero (p : piece (-1) (-1)) : p.val = 0 := by
  ext m
  by_contra h
  have H := (p.property m h).1
  omega
private theorem con (p : piece 0 0) : p.val = Finsupp.single 0 (p.val 0) := by
  ext m
  by_cases h : m = 0
  · simp [h]
  · rw [Finsupp.single_eq_of_ne h]
    by_contra hn
    obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := m
    obtain ⟨h₁,h₂⟩ := p.property _ hn
    simp at h₁ h₂
    apply h
    have : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by omega
    obtain ⟨rfl,rfl,rfl,rfl⟩ := this
    rfl
private noncomputable def iso (r) : Maps r ≃ₗ[ℂ] ℂ where
  toFun s := s.1.val 0
  invFun c := (⟨Finsupp.single 0 c, by
    intro m hm
    by_cases h : m = 0
    · simp [h]
    · simp [Finsupp.single_eq_of_ne h] at hm⟩,0)
  left_inv s := by
    apply Prod.ext
    · exact Subtype.ext (con s.1).symm
    · funext i; exact Subtype.ext (negzero (s.2 i)).symm
  right_inv c := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
private theorem calcF {r} (s : Maps r) (x y : Lift) (z) : fiber s x y z = (z * iso r s,0) := by
  apply Prod.ext
  · change z * value s.1.val x y = z * s.1.val 0
    conv_lhs => rw [con s.1]
    simp [value,Finsupp.sum_single_index]
  · funext i
    change z * value (s.2 i).val x y = 0
    simp [negzero,value]
theorem OMA.solution : type_of% @OMA.S_mo_353784.main := by
  intro r hr
  refine ⟨iso r, ?_, ?_, ?_⟩
  · intro s
    constructor
    · rintro ⟨x,y,h⟩
      contrapose! h
      intro a b hab
      have hh := congrArg Prod.fst hab
      simpa [calcF,h] using hh
    · intro h
      let x : Lift := ⟨(1,0),by simp⟩
      refine ⟨x,x,fun hi => zero_ne_one (hi (a₁ := 0) (a₂ := 1) ?_)⟩
      simp [calcF,h]
  · refine ⟨(iso r).symm 1, fun x y a b h => ?_⟩
    simpa [calcF] using congrArg Prod.fst h
  · intro x y h
    obtain ⟨s,hs⟩ := h (0,fun _ => 1)
    have hh := congrArg (fun t : ℂ × (Fin r → ℂ) => t.2 ⟨0,by omega⟩) hs
    simp [calcF] at hh
