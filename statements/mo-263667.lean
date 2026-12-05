import Mathlib

/-!
# Drawing trees on few lines in 2D versus 3D

Source: https://mathoverflow.net/questions/263667

Credit: @max-otc

Claim: there is a finite tree T with rho_3(T) < rho_2(T), where rho_d(G) is the minimal number of lines
of ℝ^d that together contain all edges of some straight-line crossing-free drawing of G in ℝ^d.
Conventions: vertices are Fin n. A drawing is an injective map to ℝ^d. Two distinct edges may meet only
in a common endpoint. An edge lies in a line iff both its endpoints do.
The question is open; the asker expects such a tree to exist, so this is the stated direction.
-/

namespace OMA.S_mo_263667

/-- Euclidean space of dimension d. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- A straight-line crossing-free drawing of G in ℝ^d. -/
def IsDrawing {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) (p : Fin n → E d) : Prop :=
  Function.Injective p ∧
  ∀ u v x y : Fin n, G.Adj u v → G.Adj x y → s(u, v) ≠ s(x, y) →
    ∀ z ∈ segment ℝ (p u) (p v) ∩ segment ℝ (p x) (p y),
      ∃ w : Fin n, (w = u ∨ w = v) ∧ (w = x ∨ w = y) ∧ z = p w

/-- Drawings in ℝ^d with all edges covered by k lines. -/
def Coverable {n : ℕ} (G : SimpleGraph (Fin n)) (d k : ℕ) : Prop :=
  ∃ p : Fin n → E d, IsDrawing G d p ∧
    ∃ L : Fin k → AffineSubspace ℝ (E d),
      (∀ i, Module.finrank ℝ (L i).direction = 1) ∧
      ∀ u v, G.Adj u v → ∃ i, p u ∈ L i ∧ p v ∈ L i

/-- Minimal number of lines needed in ℝ^d. -/
noncomputable def rho {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) : ℕ :=
  sInf {k | Coverable G d k}

theorem main : ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsTree ∧ rho G 3 < rho G 2 := by
  sorry

end OMA.S_mo_263667
