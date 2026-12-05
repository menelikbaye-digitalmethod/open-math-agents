import OMAStatements.S_mo_387494
import Mathlib

namespace OMA.P_mo_387494

open OMA.S_mo_387494

/-- Faces of the counterexample on `Fin 8`: the vertices `0, ..., 5` (the set X) and `6, 7` (the
cone points u, v); the faces are the singletons and the edges joining a point of X to u or v. -/
def P (s : Finset (Fin 8)) : Prop :=
  s.card = 1 ∨ (s.card = 2 ∧ (s.filter (· < 6)).card = 1)

instance : DecidablePred P := fun s => by unfold P; infer_instance

/-- The complex: the graph K_{2,6} as a 1-dimensional simplicial complex. -/
def K : SComplex (Fin 8) where
  faces := Finset.univ.filter P
  nonempty_of_mem s hs := by
    rw [Finset.mem_filter] at hs
    rcases hs.2 with h | h
    · exact Finset.card_pos.mp (by omega)
    · exact Finset.card_pos.mp (by omega)
  down_closed s hs t ht hts := by
    rw [Finset.mem_filter] at hs ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hle := Finset.card_le_card hts
    have hpos := ht.card_pos
    rcases hs.2 with h | h
    · left; omega
    · rcases Nat.lt_or_ge t.card 2 with h' | h'
      · left; omega
      · have : t = s := Finset.eq_of_subset_of_card_le hts (by omega)
        subst this; right; exact h
  singleton_mem v := by
    rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, Or.inl (Finset.card_singleton v)⟩

def φ : Fin 8 → Fin 8 := ![1, 0, 3, 2, 5, 4, 7, 6]
def ψ : Fin 8 → Fin 8 := ![5, 2, 1, 4, 3, 0, 7, 6]

theorem mem_faces (s : Finset (Fin 8)) : s ∈ K.faces ↔ P s := by
  simp [K]

theorem inv_of (f : Fin 8 → Fin 8)
    (h1 : ∀ s : Finset (Fin 8), P s → P (s.image f)) (h2 : ∀ v, f (f v) = v)
    (h3 : ∀ s : Finset (Fin 8), P s → s.image f ≠ s) : K.IsInversion f :=
  ⟨fun s hs => (mem_faces _).2 (h1 s ((mem_faces s).1 hs)), h2,
    fun s hs _ => h3 s ((mem_faces s).1 hs)⟩

theorem adj (x : Fin 8) (hx : x < 6) : K.skeleton.Adj 6 x := by
  rw [SComplex.skeleton, SimpleGraph.fromRel_adj, mem_faces, mem_faces]
  revert x; decide

theorem adj7 (x : Fin 8) (hx : x < 6) : K.skeleton.Adj 7 x := by
  rw [SComplex.skeleton, SimpleGraph.fromRel_adj, mem_faces, mem_faces]
  revert x; decide

theorem conn : K.Connected := by
  have r6 : ∀ x : Fin 8, K.skeleton.Reachable 6 x := by
    intro x
    by_cases hx : x < 6
    · exact (adj x hx).reachable
    · by_cases h6 : x = 6
      · subst h6; rfl
      · have h7 : x = 7 := by omega
        subst h7
        exact (adj 0 (by decide)).reachable.trans (adj7 0 (by decide)).symm.reachable
  exact SimpleGraph.Connected.mk (fun u v => (r6 u).symm.trans (r6 v))

end OMA.P_mo_387494

open OMA.P_mo_387494 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_387494.main) := fun h => by
  have e := congrFun (h (Fin 8) K conn φ ψ
    (inv_of φ (by decide +kernel) (by decide) (by decide +kernel))
    (inv_of ψ (by decide +kernel) (by decide) (by decide +kernel))) 0
  revert e; decide
