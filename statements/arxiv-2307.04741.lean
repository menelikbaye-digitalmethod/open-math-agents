import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Finset.Powerset
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Cohen–Lenstra distribution for two-dimensional hypertrees

Source: https://arxiv.org/abs/2307.04741 (András Mészáros), Eq. (1) and Conjecture 3.
For the determinantal law the case `p = 2` was refuted in arXiv:2404.02308;
only the odd-prime prediction is included for that law. The source also asks
for the same limit under uniform sampling of the hypertrees.
Credit: @OriRune
-/

namespace OMA.S_arxiv_2307_04741

open Filter
open scoped BigOperators Topology

noncomputable section

/-- The complete one-skeleton has `n + 1` vertices. In the reduced boundary matrix,
rows are indexed by pairs not containing the last vertex. -/
abbrev Edge (n : ℕ) := {A : Finset (Fin n) // A.card = 2}

abbrev Triangle (n : ℕ) := {B : Finset (Fin (n + 1)) // B.card = 3}

/-- The boundary matrix of the triangles in `K`, with the rows through the last
vertex removed. The sign of the `i`-th vertex deletion is `(-1)^i` for one-based `i`. -/
def boundary {n : ℕ} (K : Finset (Triangle n)) : Matrix (Edge n) ↥K ℤ :=
  fun A B => ∑ v ∈ B.1.1,
    if B.1.1.erase v = A.1.map Fin.castSuccEmb then
      (-1 : ℤ) ^ (B.1.1.filter (fun w => w ≤ v)).card
    else 0

/-- The integral first homology, expressed as the cokernel of the reduced boundary matrix. -/
abbrev FirstHomology {n : ℕ} (K : Finset (Triangle n)) : Type :=
  (Edge n → ℤ) ⧸ LinearMap.range (boundary K).mulVecLin

/-- A hypertree has the right number of columns and a nonsingular reduced boundary.
Its determinantal weight is the Gram determinant, i.e. the square of the absolute
boundary determinant. The uniform law uses weight one on the same support. -/
def weight {n : ℕ} (uniform : Bool) (K : Finset (Triangle n)) : ℝ :=
  let B := boundary K
  let w := (B * B.transpose).det
  if K.card = Fintype.card (Edge n) ∧ w ≠ 0 then
    if uniform then 1 else (w : ℝ)
  else 0

def classProbability (uniform : Bool) (n p : ℕ) (G : Type) [AddCommGroup G] : ℝ := by
  classical
  exact (∑ K : Finset (Triangle n),
    if Nonempty ((AddCommGroup.primaryComponent (FirstHomology K) p) ≃+ G) then
      weight uniform K else 0) / (∑ K : Finset (Triangle n), weight uniform K)

def cohenLenstraWeight (p : ℕ) (G : Type) [AddCommGroup G] [Finite G] : ℝ :=
  (∏' j : ℕ, (1 - 1 / (p : ℝ) ^ (j + 1))) / (Nat.card (G ≃+ G) : ℝ)

theorem main :
    ∀ (p : ℕ), p.Prime → ∀ (G : Type) [AddCommGroup G] [Finite G],
      (∃ j : ℕ, Nat.card G = p ^ j) →
      (p ≠ 2 → Tendsto (fun n => classProbability false n p G)
        atTop (𝓝 (cohenLenstraWeight p G))) ∧
      Tendsto (fun n => classProbability true n p G)
        atTop (𝓝 (cohenLenstraWeight p G)) := by
  sorry

end

end OMA.S_arxiv_2307_04741
