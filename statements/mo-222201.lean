import Mathlib

/-!
# Regions of real zeros of Tutte polynomials

Source: https://mathoverflow.net/questions/222201
Credit: @romechenko

Edges are separately indexed, so the finite graphs can have parallel
edges and loops. The state sum uses the number of connected components
of each spanning subgraph. The first clause relates the original
Tutte coordinates to the random-cluster coordinates. The second gives
the real zero-density regions of Ok and Perrett, arXiv:1608.08747.
-/

namespace OMA.S_mo_222201

noncomputable def components {n m : ℕ} (a b : Fin m → Fin n) (A : Finset (Fin m)) : ℕ :=
  Nat.card (SimpleGraph.fromEdgeSet
    {e : Sym2 (Fin n) | ∃ i ∈ A, e = s(a i, b i)}).ConnectedComponent

noncomputable def randomCluster {n m : ℕ} (a b : Fin m → Fin n) (q v : ℝ) : ℝ :=
  ∑ A ∈ (Finset.univ : Finset (Fin m)).powerset, q ^ components a b A * v ^ A.card

noncomputable def tutte {n m : ℕ} (a b : Fin m → Fin n) (x y : ℝ) : ℝ :=
  ∑ A ∈ (Finset.univ : Finset (Fin m)).powerset,
    (x - 1) ^ (components a b A - components a b Finset.univ) *
      (y - 1) ^ (A.card + components a b A - n)

def DensityRegion (q v : ℝ) : Prop :=
  (q < 0 ∧ (v < -2 ∨ (0 < v ∧ v < -q / 2))) ∨
  (0 < q ∧ q ≤ 32 / 27 ∧ ∃ w : ℝ,
    -Real.sqrt (2 * q / 3) ≤ w ∧ w < 0 ∧ w ^ 3 - 2 * q * w - q ^ 2 = 0 ∧
      (v < q / w ∨ (w < v ∧ v < 0))) ∨
  (32 / 27 < q ∧ q < 4 ∧ v < 0) ∨
  (4 < q ∧ -q < v ∧ v < 0)

theorem main :
    (∀ (n m : ℕ) (a b : Fin m → Fin n) (x y : ℝ),
      randomCluster a b ((x - 1) * (y - 1)) (y - 1) =
        (x - 1) ^ components a b Finset.univ * (y - 1) ^ n * tutte a b x y) ∧
    (∀ q v : ℝ, DensityRegion q v → ∀ ε : ℝ, 0 < ε →
      ∃ (n m : ℕ) (a b : Fin m → Fin n) (q' v' : ℝ),
        |q' - q| < ε ∧ |v' - v| < ε ∧ q' ≠ 0 ∧ v' ≠ 0 ∧
          randomCluster a b q' v' = 0) := by
  sorry

end OMA.S_mo_222201
