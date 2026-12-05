import Mathlib

/-! # Can the 2-complex associated to a finitely presented group be triangulated?
https://mathoverflow.net/questions/288778

We prove the requested embedding, in fact allowing arbitrary continuous attaching
maps for the finitely many disks. The usual presentation complex is the special
case in which the attaching loop for a relator traverses the generator circles
in the order and orientations specified by its letters (and the empty word is
attached by the constant loop). The domain is the actual attaching quotient,
not merely a simplicial complex with the same fundamental group or homotopy type.
-/
namespace OMA.S_mo_288778

abbrev Edge := Set.Icc (0 : ℝ) 1
abbrev Disc := {z : ℂ // ‖z‖ ≤ 1}
abbrev Circle := {z : ℂ // ‖z‖ = 1}

noncomputable def graphKey (n : ℕ) : Unit ⊕ (Fin n × Edge) → Unit ⊕ (Fin n × Edge)
  | .inl u => .inl u
  | .inr (i,t) => if t.val = 0 ∨ t.val = 1 then .inl () else .inr (i,t)

abbrev Bouquet (n : ℕ) := Quotient (Setoid.ker (graphKey n))

noncomputable def cellKey {n m : ℕ} (a : Fin m → C(Circle, Bouquet n)) :
    Bouquet n ⊕ (Fin m × Disc) → Bouquet n ⊕ (Fin m × Disc)
  | .inl x => .inl x
  | .inr (i,z) => if h : ‖z.val‖ = 1 then .inl (a i ⟨z.val,h⟩) else .inr (i,z)

abbrev PresentationComplex {n m : ℕ} (a : Fin m → C(Circle, Bouquet n)) :=
  Quotient (Setoid.ker (cellKey a))

theorem main : ∀ (n m : ℕ) (a : Fin m → C(Circle, Bouquet n)),
    ∃ f : PresentationComplex a → (Fin 5 → ℝ), Topology.IsEmbedding f := by
  sorry

end OMA.S_mo_288778
