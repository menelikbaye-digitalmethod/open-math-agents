import Mathlib

/-! A finite root system's Cartan matrix is a Gram matrix after rescaling its
columns by squared root lengths. The off-diagonal part of this Gram matrix
gives the edge weights of a graph Laplacian. In simply laced type the Cartan
matrix itself differs from the ordinary Laplacian only on the diagonal.

Source: https://mathoverflow.net/questions/503731
-/

namespace OMA.S_mo_503731

open Matrix

theorem main :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M N : Type)
      [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
      (P : RootPairing ι ℝ M N) [P.IsRootSystem] [P.IsCrystallographic]
      (b : P.Base) (B : P.InvariantForm),
      let C := b.cartanMatrix.map (Int.castRingHom ℝ)
      let d : b.support → ℝ := fun i => B.form (P.root i) (P.root i)
      let W : Matrix b.support b.support ℝ := fun i j =>
        if i = j then 0 else -2 * B.form (P.root i) (P.root j)
      let wdeg : b.support → ℝ := fun i => ∑ j, W i j
      let L := diagonal wdeg - W
      C * diagonal d = L + diagonal (fun i => 2 * d i - wdeg i) ∧
      (∀ (G : SimpleGraph b.support) [DecidableRel G.Adj],
        (∀ i j, i ≠ j → C i j = if G.Adj i j then -1 else 0) →
        C = G.lapMatrix ℝ + diagonal (fun i => 2 - (G.degree i : ℝ))) := by sorry

end OMA.S_mo_503731
