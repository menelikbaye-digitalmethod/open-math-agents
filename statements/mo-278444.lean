import Mathlib

/-!
# Largest biclique guaranteed in a dense bipartite graph

Source: https://mathoverflow.net/questions/278444
Credit: @leyanpan

Daniel Soudry asks for the smallest possible maximum biclique area in a
specified asymptotic regime. Every right vertex has exactly k left neighbors.
Ben Barber's comment gives the candidate leading term L² / (e (L-k)).
-/

namespace OMA.S_mo_278444

open Filter
open scoped Topology

/-- For each choice of right vertices take all of their common left neighbors.
Their cardinalities multiply to give the number of biclique edges. -/
def maxArea {r l : ℕ} (N : Fin r → Finset (Fin l)) : ℕ :=
  Finset.univ.sup (fun A : Finset (Fin r) =>
    A.card * (Finset.univ.filter (fun j : Fin l => ∀ i ∈ A, j ∈ N i)).card)

/-- Minimize over the graphs with the given side sizes and right degrees. -/
noncomputable def minArea (r l k : ℕ) : ℕ :=
  sInf {a : ℕ | ∃ N : Fin r → Finset (Fin l), (∀ i, (N i).card = k) ∧ a = maxArea N}

/-- The sharp asymptotic area, under the three limits in the question. -/
theorem main : ∀ R L K : ℕ → ℕ,
    (∀ n, R n < K n ∧ K n < L n) →
    Tendsto (fun n => (K n : ℝ) / R n) atTop atTop →
    Tendsto (fun n => (L n : ℝ) / ((R n : ℝ) * ((L n : ℝ) - K n))) atTop (𝓝 0) →
    Tendsto (fun n => (K n : ℝ) / L n) atTop (𝓝 1) →
    Tendsto (fun n => (minArea (R n) (L n) (K n) : ℝ) * ((L n : ℝ) - K n) / (L n : ℝ)^2)
      atTop (𝓝 (Real.exp (-1))) := by
  sorry

end OMA.S_mo_278444
