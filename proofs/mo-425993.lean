import OMAStatements.S_mo_425993
import Mathlib

open SimpleGraph OMA.S_mo_425993

private def partite (p q : ℕ) : SimpleGraph (Fin p × Fin q) :=
  (completeGraph (Fin p)).comap Prod.fst

private lemma partite_connected {p q : ℕ} (hp : 2 ≤ p) (hq : 0 < q) :
    (partite p q).Connected := by
  have : Nonempty (Fin p × Fin q) := ⟨(⟨0, by omega⟩, ⟨0, hq⟩)⟩
  have : Nontrivial (Fin p) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  refine ⟨fun x y => ?_⟩
  by_cases h : x.1 = y.1
  · obtain ⟨i, hi⟩ := exists_ne x.1
    let z : Fin p × Fin q := (i, x.2)
    have hx : (partite p q).Adj x z := hi.symm
    have hy : (partite p q).Adj z y := by
      change i ≠ y.1
      rwa [← h]
    exact (show (partite p q).Reachable x z from ⟨Walk.cons hx Walk.nil⟩).trans
      ⟨Walk.cons hy Walk.nil⟩
  · exact ⟨Walk.cons h Walk.nil⟩

private lemma partite_irreducible {p q : ℕ} (hp : 2 ≤ p) (hq : 0 < q) :
    properlyIrreducible (partite p q) := by
  let x : Fin p × Fin q := (⟨0, by omega⟩, ⟨0, hq⟩)
  let y : Fin p × Fin q := (⟨1, by omega⟩, ⟨0, hq⟩)
  have hxy : (partite p q).Adj x y := by
    change x.1 ≠ y.1
    exact Fin.ne_of_val_ne (by simp [x, y])
  refine ⟨⟨⟨x, y, hxy.ne⟩⟩, ?_⟩
  rintro ⟨A, B, P, Q, _, _, ⟨e⟩⟩
  let u := e x
  let v := e y
  let z : A × B := (u.1, v.2)
  have hu : ¬ (tensorGraph P Q).Adj u z := fun h => P.loopless.irrefl _ h.1
  have hv : ¬ (tensorGraph P Q).Adj z v := fun h => Q.loopless.irrefl _ h.2
  have h₁ : x.1 = (e.symm z).1 := by
    by_contra h
    apply hu
    simpa [u] using (e.map_adj_iff.mpr (show (partite p q).Adj x (e.symm z) from h))
  have h₂ : (e.symm z).1 = y.1 := by
    by_contra h
    apply hv
    simpa [v] using (e.map_adj_iff.mpr (show (partite p q).Adj (e.symm z) y from h))
  exact hxy (h₁.trans h₂)

private lemma no_iso_of_card_ne {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (h : Fintype.card V ≠ Fintype.card W) :
    ¬ Nonempty (G ≃g H) := fun ⟨e⟩ => h (Fintype.card_congr e.toEquiv)

theorem OMA.solution : type_of% @OMA.S_mo_425993.main := by
  let G₁ := partite 2 2
  let G₂ := partite 3 3
  let H₁ := partite 3 2
  let H₂ := partite 2 3
  have he : tensorGraph G₁ G₂ ≃g tensorGraph H₁ H₂ :=
    ⟨⟨fun x => ((x.2.1, x.1.2), (x.1.1, x.2.2)),
      fun x => ((x.2.1, x.1.2), (x.1.1, x.2.2)),
      fun _ => rfl, fun _ => rfl⟩, and_comm⟩
  refine ⟨_, _, _, _, G₁, G₂, H₁, H₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨he⟩, ?_, ?_, ?_, ?_⟩
  · exact partite_connected (by decide) (by decide)
  · exact partite_connected (by decide) (by decide)
  · exact partite_connected (by decide) (by decide)
  · exact partite_connected (by decide) (by decide)
  · exact partite_irreducible (by decide) (by decide)
  · exact partite_irreducible (by decide) (by decide)
  · exact partite_irreducible (by decide) (by decide)
  · exact partite_irreducible (by decide) (by decide)
  · exact no_iso_of_card_ne _ _ (by simp)
  · exact no_iso_of_card_ne _ _ (by simp)
  · exact no_iso_of_card_ne _ _ (by simp)
  · exact no_iso_of_card_ne _ _ (by simp)
