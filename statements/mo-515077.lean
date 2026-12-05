import Mathlib

/-!
# Unimodality of the growth layers of SL(2, Z/nZ)

Source: https://mathoverflow.net/questions/515077

This states the unimodality question for the standard S and T generators,
one of the generating sets explicitly named in the post. Distances use the
undirected Cayley graph, so both generators and their inverses are allowed.
The layer of index d counts elements whose shortest word has length d.
-/

namespace OMA.S_mo_515077

open scoped MatrixGroups

def generators (n : ℕ) : Set (SL(2, ZMod n)) :=
  let reduce := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod n))
  let s := reduce ModularGroup.S
  let t := reduce ModularGroup.T
  {s, s⁻¹, t, t⁻¹}

def HasWordOfLength (n : ℕ) (g : SL(2, ZMod n)) (d : ℕ) : Prop :=
  ∃ w : List (SL(2, ZMod n)),
    w.length = d ∧ (∀ a ∈ w, a ∈ generators n) ∧ w.prod = g

noncomputable def layerSize (n d : ℕ) : ℕ :=
  Nat.card {g : SL(2, ZMod n) // HasWordOfLength n g d ∧
    ∀ e < d, ¬ HasWordOfLength n g e}

theorem main : ∀ n : ℕ, 2 ≤ n → ∃ peak : ℕ,
    (∀ d < peak, layerSize n d ≤ layerSize n (d + 1)) ∧
    (∀ d ≥ peak, layerSize n (d + 1) ≤ layerSize n d) := by
  sorry

end OMA.S_mo_515077
