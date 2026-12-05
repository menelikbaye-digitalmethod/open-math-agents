import Mathlib

/-!
# A denominator-uniform bound for rational points in a box

Source: https://mathoverflow.net/questions/335651

One sufficient condition is that one coordinate partial derivative
of the defining function never vanishes in the box. Here the box is
enclosed in the cube of integral radius `M`, and the chosen
coordinate is numbered zero. The bound counts all rational grid
points of a fixed positive denominator.
-/

namespace OMA.S_mo_335651

abbrev Grid (n M q : ℕ) := Fin n → Fin (2 * M * q + 1)

noncomputable def point {n M q : ℕ} (v : Grid n M q) : Fin n → ℝ :=
  fun i => (v i : ℝ) / q - M

noncomputable def zeros {n : ℕ} (F : (Fin (n + 1) → ℝ) → ℝ) (M q : ℕ) :
    Finset (Grid (n + 1) M q) := by
  classical
  exact Finset.univ.filter fun v => F (point v) = 0

theorem main : ∀ (n M : ℕ) (F : (Fin (n + 1) → ℝ) → ℝ),
    Continuous F →
    (∀ (z : Fin n → ℝ) (t : ℝ), (∀ i, |z i| ≤ M) → |t| < M →
      deriv (fun s => F (Fin.cons s z)) t ≠ 0) →
    ∀ q : ℕ, 0 < q → (zeros F M q).card ≤ (2 * M + 1)^n * q^n := by
  sorry

end OMA.S_mo_335651
