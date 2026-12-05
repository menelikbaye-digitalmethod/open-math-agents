import Mathlib

/-!
# The cubic relation for the ADO-3 R-matrix

Nurdin Takenov, *Single-colored ADO-3 invariant is a specialization of
Links-Gould invariant for closures of 5-braids*, Sections 2.1 and 3.1.
https://arxiv.org/abs/2206.12057

The normalized nine-dimensional ADO-3 R-matrix satisfies the cubic
identity that gives its cubic skein relation.
-/

namespace OMA.S_arxiv_2206_12057

noncomputable def radical : ℂ := Complex.I * (Real.sqrt 3 : ℂ)

noncomputable def root : ℂ := Complex.exp ((Real.pi / 3 : ℝ) * Complex.I)

noncomputable def adoMatrix (t s : ℂ) : Matrix (Fin 9) (Fin 9) ℂ :=
  !![t ^ 2, 0, 0, 0, 0, 0, 0, 0, 0;
     0, t ^ 2 - 1, 0, t, 0, 0, 0, 0, 0;
     0, 0, (t ^ 2 - 1) * (2 * t ^ 2 - s + 1) / (2 * t ^ 2), 0, t - 1 / t, 0, 1, 0, 0;
     0, t, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1 / t + (1 + s) * t / 2, 0, (-1 + s) / 2, 0, 0, 0, 0;
     0, 0, 0, 0, 0, -(2 * t ^ 2 - s + 1) / (2 * t ^ 2), 0, -(1 + s) / (2 * t), 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, -(1 + s) / (2 * t), 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, (-1 + s) / (2 * t ^ 2)]

theorem main : ∀ t : ℂ, t ≠ 0 →
    let R := adoMatrix t radical
    R ^ 3 = -(root ^ 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      (root ^ 2 / t ^ 2 - 1 + t ^ 2) • R ^ 2 +
      (root ^ 2 / t ^ 2 - root ^ 2 + t ^ 2) • R := by
  sorry

end OMA.S_arxiv_2206_12057
