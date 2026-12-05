import Mathlib

/-!
# A geometric median of three points in the sup norm

Source: https://mathoverflow.net/questions/333567.

The default metric on a finite product of real lines is the sup metric.
For three points, the optimal value is half their perimeter. The construction
below returns an optimizer, and the last equivalence says exactly when the
first point itself is optimal. Permuting the input gives the other two tests.
For any finite nonempty input, minimizing the sum of the nonnegative radii
under the displayed pairwise linear constraints gives the same optimum.
-/
namespace OMA.S_mo_333567

noncomputable def boxCenter {m d : ℕ} (v : Fin (m+1) → Fin d → ℝ)
    (r : Fin (m+1) → ℝ) (j : Fin d) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => v i j - r i)

noncomputable def radius {d : ℕ} (a b c : Fin d → ℝ) : ℝ :=
  (dist a b + dist a c - dist b c) / 2

noncomputable def center3 {d : ℕ} (a b c : Fin d → ℝ) : Fin d → ℝ :=
  boxCenter ![a,b,c] ![radius a b c, radius b c a, radius c a b]

noncomputable def cost3 {d : ℕ} (a b c x : Fin d → ℝ) : ℝ :=
  dist x a + dist x b + dist x c

theorem main :
    (∀ m d : ℕ, ∀ v : Fin (m+1) → Fin d → ℝ, ∀ r : Fin (m+1) → ℝ,
      (∀ i, 0 ≤ r i) →
      ((∀ i j, dist (v i) (v j) ≤ r i + r j) ↔
       (∀ i, dist (boxCenter v r) (v i) ≤ r i))) ∧
    (∀ d : ℕ, ∀ a b c : Fin d → ℝ,
      cost3 a b c (center3 a b c) = (dist a b + dist a c + dist b c) / 2 ∧
      (∀ x, cost3 a b c (center3 a b c) ≤ cost3 a b c x) ∧
      ((∀ x, cost3 a b c a ≤ cost3 a b c x) ↔ dist b c = dist a b + dist a c)) := by
  sorry

end OMA.S_mo_333567
