import OMAStatements.S_mo_98511
import Mathlib
open OMA.S_mo_98511
private def H (v : V) : ℤ := if v.2.2 < 0 then 0 else -3*(1+v.2.2)
private theorem witness (s : List V) (m : V) (e : ∀ v ∈ s, ev m v = H v) : linearOn H s := ⟨m,e⟩
theorem OMA.solution : type_of% @OMA.S_mo_98511.main := by
  constructor
  · refine ⟨H, ?_, ?_⟩
    · intro s hs
      simp [unchanged] at hs
      rcases hs with rfl|rfl|rfl|rfl|rfl
      · exact witness _ (0,0,0) (by decide)
      · exact witness _ (0,-3,-3) (by decide)
      · exact witness _ (3,0,-3) (by decide)
      · exact witness _ (0,3,-3) (by decide)
      · exact witness _ (-3,0,-3) (by decide)
    · refine ⟨(1,0,-5), (0,1,-5), ?_⟩
      decide
  · rintro ⟨h, hs, ht⟩
    have L (s) (e : s ∈ unchanged) : linearOn h s := by
      obtain ⟨G,_,p,_⟩ := hs s e
      obtain ⟨m,_,hm⟩ := p s (by simp)
      exact ⟨m,hm⟩
    obtain ⟨m0,h0⟩ := L _ (show [a,b,c,d] ∈ unchanged by decide)
    obtain ⟨m1,h1⟩ := L _ (show [a,b,A,B] ∈ unchanged by decide)
    obtain ⟨m2,h2⟩ := L _ (show [b,c,B,C] ∈ unchanged by decide)
    obtain ⟨m3,h3⟩ := L _ (show [c,d,C,D] ∈ unchanged by decide)
    obtain ⟨m4,h4⟩ := L _ (show [d,a,D,A] ∈ unchanged by decide)
    obtain ⟨G,g,p,q⟩ := ht
    obtain ⟨m,hm,e⟩ := p [A,B,C] (by simp)
    have strict : h D < ev m D := by
      apply lt_of_le_of_ne (g m hm D (by simp)).2
      intro he
      apply q (by decide)
      exact ⟨m,hm, by
        intro v hv
        simp at hv
        rcases hv with rfl|rfl|rfl|rfl
        · exact e A (by simp)
        · exact e B (by simp)
        · exact e C (by simp)
        · exact he.symm⟩
    have pos := (g m hm C (by simp)).1
    obtain ⟨J,j,k,qj⟩ := hs [a,b,c,d] (by decide)
    obtain ⟨n,hn,en⟩ := k [a,b,c,d] (by simp)
    have pos' := (j n hn a (by simp)).1
    have ea := en a (by simp)
    simp only [List.forall_mem_cons,List.not_mem_nil, false_implies, implies_true, and_true] at h0 h1 h2 h3 h4 e
    simp only [ev,A,B,C,D,a,b,c,d] at *
    obtain ⟨h01,h02,h03,h04⟩ := h0
    obtain ⟨h11,h12,h13,h14⟩ := h1
    obtain ⟨h21,h22,h23,h24⟩ := h2
    obtain ⟨h31,h32,h33,h34⟩ := h3
    obtain ⟨h41,h42,h43,h44⟩ := h4
    obtain ⟨e1,e2,e3⟩ := e
    linarith only [strict,pos,pos',ea,h01,h02,h03,h04,h11,h12,h13,h14,h21,h22,h23,h24,h31,h32,h33,h34,h41,h42,h43,h44,e1,e2,e3]
