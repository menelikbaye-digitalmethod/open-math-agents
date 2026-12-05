import OMAStatements.S_arxiv_2609_28556
import Mathlib

open OMA.S_arxiv_2609_28556

namespace S4W5

lemma key {a b : ℕ} {MA : SimpleGraph (Fin a)} {MB : SimpleGraph (Fin b)}
    (hA : IsMatchingGraph MA) (hB : IsMatchingGraph MB) {x y z : Fin a ⊕ Fin b}
    (hxy : (bipartitePlus MA MB).Adj x y) (hxz : (bipartitePlus MA MB).Adj x z)
    (hy : x.isLeft = y.isLeft) (hz : x.isLeft = z.isLeft) : y = z := by
  rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;>
    simp [bipartitePlus] at hxy hxz hy hz ⊢
  · exact hA _ _ _ hxy hxz
  · exact hB _ _ _ hxy hxz

lemma wa (i : Fin 4) : wheelFive.Adj none (some i) := by
  simp [wheelFive]

lemma wb (i : Fin 4) : wheelFive.Adj (some i) (some (i + 1)) := by
  rw [wheelFive, SimpleGraph.fromRel_adj]
  fin_cases i <;> decide

lemma wc (i : Fin 4) : wheelFive.Adj (some (i + 1)) (some i) := (wb i).symm

end S4W5

private def Edge : Option (Fin 4) → Option (Fin 4) → Prop := fun x y => x ≠ y ∧
  ((x = none ∧ y ≠ none) ∨ (y = none ∧ x ≠ none) ∨ y = (x.map (· + 1)) ∨ x = (y.map (· + 1)))

private instance : DecidableRel Edge := fun x y => by unfold Edge; infer_instance

open S4W5 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_28556.main := by
  intro a b _ MA MB hA hB ⟨f⟩
  have adj := fun {u v} (h : wheelFive.Adj u v) => f.toHom.map_adj h
  have inj := f.injective
  have hE : ∀ x y, wheelFive.Adj x y ↔ Edge x y := by
    intro x y
    rw [wheelFive, SimpleGraph.fromRel_adj]
    cases x <;> cases y <;> simp [Edge]
  have wheel : ∀ c : Option (Fin 4) → Bool, ∃ x y z : Option (Fin 4),
      Edge x y ∧ Edge x z ∧ y ≠ z ∧ c x = c y ∧ c x = c z := by decide
  obtain ⟨x, y, z, hxy, hxz, hyz, e1, e2⟩ := wheel (fun v => (f v).isLeft)
  exact hyz (inj (key hA hB (adj ((hE x y).mpr hxy)) (adj ((hE x z).mpr hxz)) e1 e2))
