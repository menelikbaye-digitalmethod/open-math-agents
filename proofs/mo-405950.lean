import OMAStatements.S_mo_405950
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_405950.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro K inst q π N
    constructor
    · rintro ⟨P, h⟩ i j e
      rw [← h i, ← h j, e]
    · intro h
      let x : Fin (N+1) → K := fun i => (q / π) ^ (i : ℕ)
      let s := Finset.univ.image x
      let r : K → K := fun a => if e : ∃ i, x i = a then π ^ (e.choose : ℕ) else 0
      refine ⟨Lagrange.interpolate s id r, ?_⟩
      intro i
      have hi : x i ∈ s := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      have e : ∃ j, x j = x i := ⟨i, rfl⟩
      change Polynomial.eval (id (x i)) _ = _
      rw [Lagrange.eval_interpolate_at_node r (Set.injOn_id _) hi]
      dsimp only [r]
      rw [dif_pos e]
      exact h _ _ e.choose_spec
  · rintro ⟨f, h⟩
    have a := h 0
    have b := h 1
    norm_num at a b
    rw [a] at b
    norm_num at b
  · intro N hn
    rintro ⟨P, h⟩
    have a := h ⟨0, by omega⟩
    have b := h ⟨1, by omega⟩
    norm_num at a b
    rw [a] at b
    norm_num at b