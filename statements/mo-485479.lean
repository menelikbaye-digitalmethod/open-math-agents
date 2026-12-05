import Mathlib

namespace OMA.S_mo_485479

def cross (a b : ℝ × ℝ) : ℝ := a.1 * b.2 - a.2 * b.1

def normSq (a : ℝ × ℝ) : ℝ := a.1 ^ 2 + a.2 ^ 2

def J (a : ℝ × ℝ) : ℝ × ℝ := (-a.2, a.1)

noncomputable def rot {V : Type} (p δp : V → ℝ × ℝ) (v u : V) : ℝ :=
  cross (p u - p v) (δp u - δp v) / normSq (p u - p v)

theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (p δp : V → ℝ × ℝ),
    G.Connected →
    (∃ v u, G.Adj v u) →
    (∀ v u, G.Adj v u → p v ≠ p u) →
    ((∀ v u w, G.Adj v u → G.Adj v w → rot p δp v u = rot p δp v w) ↔
      ∃ (ω : ℝ) (α : V → V → ℝ), ∀ v u, G.Adj v u →
        δp u - δp v = α v u • (p u - p v) + ω • J (p u - p v)) := by
  sorry

end OMA.S_mo_485479
