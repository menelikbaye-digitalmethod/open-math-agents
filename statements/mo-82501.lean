import Mathlib

namespace OMA.S_mo_82501

open Polynomial
open scoped Classical

abbrev Chord (n : ℕ) := Fin n × Fin n

noncomputable def chords {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Chord n) :=
  Finset.univ.filter fun e => e.1 < e.2 ∧ ¬G.Adj e.1 e.2

noncomputable def pathEdges {n : ℕ} {G : SimpleGraph (Fin n)} (h : G.IsTree)
    (e : Chord n) : Finset (Sym2 (Fin n)) :=
  ((h.existsUnique_path e.1 e.2).exists.choose).edges.toFinset

noncomputable def common {n : ℕ} {G : SimpleGraph (Fin n)} (h : G.IsTree)
    (B : Finset (Chord n)) : Finset (Sym2 (Fin n)) :=
  G.edgeFinset.filter fun u => ∀ e ∈ B, u ∈ pathEdges h e

noncomputable def covering {n : ℕ} {G : SimpleGraph (Fin n)} (h : G.IsTree)
    (A : Finset (Sym2 (Fin n))) : Finset (Chord n) :=
  (chords G).filter fun e => A ⊆ pathEdges h e

theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (h : G.IsTree) (p : ℕ),
    0 < p → p ≤ (chords G).card →
    let Ω := (chords G).powersetCard p
    let denom : ℚ := ((chords G).card.choose p : ℚ)
    (∀ k : ℕ, ((Ω.filter (fun B => (common h B).card = k)).card : ℚ) / denom =
      (∑ A ∈ G.edgeFinset.powerset,
        C ((covering h A).card.choose p : ℚ) * (X - 1) ^ A.card).coeff k / denom) ∧
    ((∑ B ∈ Ω, ((common h B).card : ℚ)) / denom =
      (∑ u ∈ G.edgeFinset, ((covering h {u}).card.choose p : ℚ)) / denom) := by
  sorry

end OMA.S_mo_82501
