import Mathlib

/-! Source: https://mathoverflow.net/questions/330703 -/

namespace OMA.S_mo_330703

abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def candidate {m n : ℕ} (Y : Fin m → V n →L[ℝ] ℝ)
    (z : V n) (s : Finset (Fin m)) : V n :=
  (⨅ i : s, (Y i).ker).starProjection z

/-- The Euclidean projection onto Yx ≥ 0 is found by enumerating subsets
of rows, projecting onto their common kernels, and taking a nearest
feasible candidate. No rank or strict-feasibility assumption is needed. -/
theorem main : ∀ (m n : ℕ) (Y : Fin m → V n →L[ℝ] ℝ) (z : V n),
    ∃ s : Finset (Fin m), (∀ i, 0 ≤ Y i (candidate Y z s)) ∧
      ∀ x : V n, (∀ i, 0 ≤ Y i x) → dist z (candidate Y z s) ≤ dist z x := by sorry

end OMA.S_mo_330703
