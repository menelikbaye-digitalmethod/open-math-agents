import OMAReductions.R_mse_23945_R1
import Mathlib
-- Credit: @LordMike

/-! Kelly's argument for regular graphs: in `G - v` the neighbours of `v` are exactly the vertices
of degree `r - 1`, so an isomorphism `G - v ≃ H - σ v` extends by `v ↦ σ v`. The proof is the one
of oeis-a124002.R1.H1 (also by @LordMike), moved from `Fin n` to a finite type. -/

open Classical in
lemma mse23945_ncard_induce {V : Type} [Finite V] (G : SimpleGraph V) (v : V)
    (u : {u : V | u ≠ v}) :
    ((G.induce {u : V | u ≠ v}).neighborSet u).ncard + (if G.Adj u v then 1 else 0) =
      (G.neighborSet u).ncard := by
  have himg : Subtype.val '' ((G.induce {u : V | u ≠ v}).neighborSet u) =
      G.neighborSet u \ {v} := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hw, w.2⟩
    · rintro ⟨hy, hyv⟩
      exact ⟨⟨y, hyv⟩, hy, rfl⟩
  have h1 := Set.ncard_image_of_injective ((G.induce {u : V | u ≠ v}).neighborSet u)
    Subtype.val_injective
  rw [himg] at h1
  rw [← h1]
  split_ifs with h
  · exact Set.ncard_sdiff_singleton_add_one h (Set.toFinite _)
  · simp [Set.sdiff_singleton_eq_self (show v ∉ G.neighborSet u from h)]

lemma mse23945_ncard_iso {α β : Type} {G : SimpleGraph α} {H : SimpleGraph β} (φ : G ≃g H)
    (u : α) : (H.neighborSet (φ u)).ncard = (G.neighborSet u).ncard := by
  have : φ '' G.neighborSet u = H.neighborSet (φ u) := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (φ.map_adj_iff).2 hw
    · intro hy
      refine ⟨φ.symm y, ?_, by simp⟩
      have : H.Adj (φ u) (φ (φ.symm y)) := by simpa using hy
      exact (φ.map_adj_iff).1 this
  rw [← this, Set.ncard_image_of_injective _ φ.injective]

theorem OMA.solution : OMA.R_mse_23945_R1.H1 := by
  intro V _ hV G₁ G₂ r h₁ h₂ ⟨σ, hσ⟩
  classical
  have hne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  let v : V := Classical.arbitrary V
  obtain ⟨φ⟩ := hσ v
  have key : ∀ u : {u : V | u ≠ v}, G₁.Adj u v ↔ G₂.Adj (φ u) (σ v) := by
    intro u
    have a := mse23945_ncard_induce G₁ v u
    have b := mse23945_ncard_induce G₂ (σ v) (φ u)
    have c := mse23945_ncard_iso φ u
    rw [h₁] at a
    rw [h₂, c] at b
    by_cases hu : G₁.Adj u v <;> by_cases hv : G₂.Adj (φ u) (σ v) <;> simp_all
  let f : V → V := fun x => if h : x = v then σ v else (φ ⟨x, h⟩).1
  let g : V → V := fun y => if h : y = σ v then v else (φ.symm ⟨y, h⟩).1
  have fne : ∀ x (h : x ≠ v), f x = (φ ⟨x, h⟩).1 := fun x h => dif_neg h
  have gne : ∀ y (h : y ≠ σ v), g y = (φ.symm ⟨y, h⟩).1 := fun y h => dif_neg h
  have fv : f v = σ v := dif_pos rfl
  have gv : g (σ v) = v := dif_pos rfl
  have hl : Function.LeftInverse g f := by
    intro x
    by_cases hx : x = v
    · subst hx
      rw [fv, gv]
    · rw [fne x hx, gne _ (φ ⟨x, hx⟩).2]
      simp
  have hr : Function.RightInverse g f := by
    intro y
    by_cases hy : y = σ v
    · subst hy
      rw [gv, fv]
    · rw [gne y hy, fne _ (φ.symm ⟨y, hy⟩).2]
      simp
  refine ⟨⟨⟨f, g, hl, hr⟩, ?_⟩⟩
  intro a b
  show G₂.Adj (f a) (f b) ↔ G₁.Adj a b
  by_cases ha : a = v <;> by_cases hb : b = v
  · subst ha; subst hb
    simp
  · subst ha
    rw [fv, fne b hb, G₂.adj_comm, ← key ⟨b, hb⟩, G₁.adj_comm]
  · subst hb
    rw [fv, fne a ha, ← key ⟨a, ha⟩]
  · rw [fne a ha, fne b hb]
    have := φ.map_adj_iff (v := ⟨a, ha⟩) (w := ⟨b, hb⟩)
    simpa using this
