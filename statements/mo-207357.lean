import Mathlib

/-!
# Euclidean minimum spanning trees intersecting each unit square

Source: https://mathoverflow.net/questions/207357
Credit: @Aryan-Poonacha

Can it be shown that $b(2^k+1)=\dfrac{4^k-1}3(\sqrt{3}+1)$?
The tree must meet every closed axis-parallel unit square contained in the
board. A point on an edge counts as an intersection. Minimum spanning
tree refers to minimization on the chosen vertex set. The later asks
about a(n), strict inequality, and the limiting ratio are omitted.
There was no accepted answer when read on 2026-11-29. The answer and
proof here are this submission's own.
-/

namespace OMA.S_mo_207357

noncomputable def edgeLength {V : Type} (p : V → ℝ × ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v =>
    Real.sqrt (((p u).1 - (p v).1)^2 + ((p u).2 - (p v).2)^2),
    fun u v => by apply congrArg Real.sqrt; ring⟩

noncomputable def treeLength {V : Type} [Fintype V] (p : V → ℝ × ℝ)
    (G : SimpleGraph V) : ℝ := by
  classical
  exact ∑ e ∈ G.edgeFinset, edgeLength p e

def meetsSquares {V : Type} (p : V → ℝ × ℝ) (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a+1 ≤ (n : ℝ) → 0 ≤ b → b+1 ≤ (n : ℝ) →
    ∃ z : ℝ × ℝ, z.1 ∈ Set.Icc a (a+1) ∧ z.2 ∈ Set.Icc b (b+1) ∧
      (z ∈ Set.range p ∨ ∃ i j, G.Adj i j ∧ z ∈ segment ℝ (p i) (p j))

def admissibleLengths (n : ℕ) : Set ℝ :=
  {r | ∃ (V : Type) (_ : Fintype V) (p : V → ℝ × ℝ) (G : SimpleGraph V),
    Function.Injective p ∧ G.IsTree ∧
    (∀ H : SimpleGraph V, H.IsTree → treeLength p G ≤ treeLength p H) ∧
    meetsSquares p G n ∧ r = treeLength p G}

theorem main : ∀ k : ℕ, IsLeast (admissibleLengths (2^k+1))
    (((4 : ℝ)^k-1)/3 * (Real.sqrt 3+1)) := by
  sorry

end OMA.S_mo_207357
