import OMAStatements.S_mo_73518
import Mathlib
open OMA.S_mo_73518
private def v : Fin 6 → Fin 3 → ℤ := ![![1,0,0], ![0,1,0], ![-1,-1,0], ![1,0,1], ![0,1,1], ![-1,-1,1]]
private def C (s : Finset (Fin 6)) := s = {0,1,4} ∨ s = {1,2,5} ∨ s = {2,0,3}
private def a : Fin 6 → ℤ := ![0,0,0,1,0,0]
set_option maxHeartbeats 4000000 in
private lemma ok : FanOK v C := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> first | exact ⟨{0,1,4}, Or.inl rfl, by decide⟩ | exact ⟨{1,2,5}, Or.inr (Or.inl rfl), by decide⟩ | exact ⟨{2,0,3}, Or.inr (Or.inr rfl), by decide⟩
  · intro i
    fin_cases i <;> first | exact ⟨![1,0,0], by decide⟩ | exact ⟨![0,1,0], by decide⟩ | exact ⟨![-1,0,0], by decide⟩
  · intro s t hs ht x y hx hy h
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    simp [Fin.sum_univ_succ,v] at h0 h1 h2
    rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;>
      simp [Fin.forall_fin_succ] at hx hy <;> obtain ⟨_,_⟩ := hx <;> funext i <;> fin_cases i <;> dsimp <;> linarith
private lemma ca : Cartier v C a := by
  intro s h
  rcases h with rfl | rfl | rfl
  all_goals first | exact ⟨![0,0,0], by decide⟩ | exact ⟨![0,0,-1], by decide⟩
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_73518.main) := by
  intro H
  obtain ⟨b, _, h⟩ := H 3 6 2 (by decide) v C ok a ca
  obtain ⟨p,hp,jp⟩ := h {0,1,4} (Or.inl rfl)
  obtain ⟨q,hq,jq⟩ := h {1,2,5} (Or.inr (Or.inl rfl))
  obtain ⟨u,hu,ju⟩ := h {2,0,3} (Or.inr (Or.inr rfl))
  have A := jp 3; have B := jq 4; have D := ju 5
  simp [Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp, Fin.sum_univ_succ,v,a] at hp hq hu A B D
  omega
