import OMAStatements.S_mo_149409
import Mathlib
open OMA.S_mo_149409
private theorem pt (t y w : ℂ) : (![t*y,y,w,0] : V) ∈ line t := by simp [line]
private theorem cp (x w : ℂ) : (![x,0,w,0] : V) ∈ fixedLine := by simp [fixedLine]
theorem OMA.solution : type_of% @OMA.S_mo_149409.main := by
  constructor
  · intro t
    refine ⟨fun p hp => hp.1, ?_, by norm_num, ![0,1,-t,0,0,0,0,0,1,0], ?_, ?_⟩
    · simp [line, fixedLine]
    · intro x y w z hx hy hw hz
      simp at hx hy hw hz
      exact ⟨by linear_combination hy + 2*t*hx, hx, hz, hw⟩
    · intro p hp
      rcases hp with hp|hp
      · obtain ⟨hz,hx⟩ := hp
        simp [quad, hz, hx]; ring
      · obtain ⟨hz,hy⟩ := hp
        simp [quad, hz, hy]
  · intro U hU
    have hi : U.Infinite := by simpa using hU.infinite_compl
    haveI : Infinite U := hi.to_subtype
    obtain ⟨s, t, hn'⟩ := exists_pair_ne U
    have hs := s.property
    have ht := t.property
    have hn : (t:ℂ) ≠ (s:ℂ) := fun h => hn' (Subtype.ext h.symm)
    constructor
    · intro l hl
      have A := hl s hs _ (pt s 1 0)
      have B := hl t ht _ (pt t 1 0)
      have C := hl t ht _ (pt t 0 1)
      simp [lin] at A B C
      have E : l 0 * ((t:ℂ)-s) = 0 := by linear_combination B-A
      have D := (mul_eq_zero.mp E).resolve_right (sub_ne_zero.mpr hn)
      exact ⟨D, by simpa [D] using A, C⟩
    · rintro ⟨q,hq,h⟩
      have A := h s hs _ (Or.inr (cp 1 0))
      have G := h s hs _ (Or.inr (cp 0 1))
      have E := h s hs _ (Or.inr (cp 1 1))
      simp [quad] at A G
      simp [quad,A,G] at E
      have B := h s hs _ (Or.inl (pt s 1 0))
      have D := h t ht _ (Or.inl (pt t 1 0))
      simp [quad,A,G,E] at B D
      have K : q 1 * ((t:ℂ)-s) = 0 := by linear_combination D-B
      have H := (mul_eq_zero.mp K).resolve_right (sub_ne_zero.mpr hn)
      have J : q 2 = 0 := by simpa [H] using B
      have F := h s hs _ (Or.inl (pt s 1 1))
      simp [quad,A,G,E,H,J] at F
      have M := hq (q 7) (-q 6) 0 0 (by simp [A,H,E]) (by simp [H,J,F]) (by simp [E,F,G]) (by ring)
      have N : q 6 = 0 := by simpa using M.2.1
      have Z := hq 1 0 0 0 (by simp [A]) (by simp [H]) (by simp [E]) (by simp [N])
      exact one_ne_zero Z.1
