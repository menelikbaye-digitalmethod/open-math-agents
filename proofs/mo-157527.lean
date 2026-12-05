import OMAStatements.S_mo_157527
import Mathlib
open OMA.S_mo_157527
private theorem mid (S T : Submodule ℂ V) (h : S ≤ T) (n : ℕ)
    (hs : Module.finrank ℂ S ≤ n) (ht : n ≤ Module.finrank ℂ T) :
    ∃ P : Submodule ℂ V, S ≤ P ∧ P ≤ T ∧ Module.finrank ℂ P = n := by
  induction n with
  | zero => exact ⟨S, le_rfl, h, by omega⟩
  | succ n ih =>
    by_cases e : Module.finrank ℂ S = n+1
    · exact ⟨S,le_rfl,h,e⟩
    obtain ⟨P,hP,pT,dp⟩ := ih (by omega) (by omega)
    have lt : P < T := lt_of_le_of_ne pT (by rintro rfl; omega)
    obtain ⟨x,hx,hx'⟩ := SetLike.exists_of_lt lt
    let D := Submodule.span ℂ ({x} : Set V)
    have dD : Module.finrank ℂ D = 1 := finrank_span_singleton (by rintro rfl; exact hx' P.zero_mem)
    have dx : x ∈ D := Submodule.mem_span_singleton_self x
    have lt' : P < P ⊔ D := lt_iff_le_not_ge.mpr ⟨le_sup_left, fun hh => hx' (hh ((le_sup_right : D ≤ P ⊔ D) dx))⟩
    have hi := Submodule.finrank_lt_finrank_of_lt lt'
    have hi' := Submodule.finrank_sup_add_finrank_inf_eq P D
    exact ⟨P ⊔ D,hP.trans le_sup_left,sup_le pT ((Submodule.span_singleton_le_iff_mem x T).2 hx),by omega⟩
private theorem lineOf (U : Plane) : ∃ A : Submodule ℂ V, A ≤ U.val ∧ Module.finrank ℂ A = 1 := by
  obtain ⟨A,-,ha,hd⟩ := mid ⊥ U.val bot_le 1 (by simp) (by rw [U.property]; decide)
  exact ⟨A,ha,hd⟩
private theorem pencil (U W : Plane) (A : Submodule ℂ V) (ha : Module.finrank ℂ A = 1) (hu : A ≤ U.val) (hw : A ≤ W.val) : OnPencil U W := by
  have h := Submodule.finrank_mono (le_inf hu hw)
  have d := Submodule.finrank_sup_add_finrank_inf_eq U.val W.val
  rw [ha] at h
  rw [U.property, W.property] at d
  obtain ⟨B, hB,-,db⟩ := mid (U.val ⊔ W.val) ⊤ le_top 3 (by omega) (by simp [V])
  exact ⟨A,B,ha,db,hu,le_sup_left.trans hB,hw,le_sup_right.trans hB⟩
theorem OMA.solution : type_of% @OMA.S_mo_157527.main := by
  intro U W
  obtain ⟨A,hu,ha⟩ := lineOf U
  obtain ⟨B,hw,hb⟩ := lineOf W
  have h := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [ha,hb] at h
  obtain ⟨M,hm,-,hd⟩ := mid (A ⊔ B) ⊤ le_top 2 (by omega) (by simp [V])
  exact ⟨⟨M,hd⟩,pencil U ⟨M,hd⟩ A ha hu (le_sup_left.trans hm),pencil ⟨M,hd⟩ W B hb (le_sup_right.trans hm) hw⟩
