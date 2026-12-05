import Mathlib

/-!
# A polynomial-time construction adding planar spanning-tree counts

Source: https://mathoverflow.net/questions/415994
Credit: @romechenko

The input gives two finite planar graphs as adjacency matrices.
Their spanning-tree counts are not supplied to the machine.
A straight-line planar drawing can be used by Fáry's theorem.
-/

namespace OMA.S_mo_415994

def IsPlanar {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ p : Fin n → ℝ × ℝ, Function.Injective p ∧
    (∀ a b v, G.Adj a b → v ≠ a → v ≠ b →
      p v ∉ segment ℝ (p a) (p b)) ∧
    ∀ a b c d, G.Adj a b → G.Adj c d → s(a, b) ≠ s(c, d) →
      Disjoint (openSegment ℝ (p a) (p b)) (openSegment ℝ (p c) (p d))

noncomputable def encode {n : ℕ} (G : SimpleGraph (Fin n)) : List Bool := by
  classical
  exact List.replicate n true ++ [false] ++
    (List.ofFn fun i : Fin n => List.ofFn fun j : Fin n => decide (G.Adj i j)).flatten

noncomputable def spanningTrees {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  Nat.card {H : SimpleGraph (Fin n) // H ≤ G ∧ H.IsTree}

theorem main :
    ∃ transform : List Bool → List Bool,
      Nonempty (Turing.TM2ComputableInPolyTime id id transform) ∧
      ∀ (n m : ℕ) (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)),
        IsPlanar G → IsPlanar H → 2 < spanningTrees G + spanningTrees H →
          ∃ (k : ℕ) (J : SimpleGraph (Fin k)),
            IsPlanar J ∧ transform (encode G ++ encode H) = encode J ∧
            spanningTrees J = spanningTrees G + spanningTrees H := by
  sorry

end OMA.S_mo_415994
