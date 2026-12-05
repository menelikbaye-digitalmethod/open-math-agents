import Mathlib

/-!
# Bounding Schur polynomials of a particular shape

Source: https://mathoverflow.net/questions/244055
Credit: @bioneye

The source explicitly proposes m = n² to make the growth condition concrete.
The main question allows power sums of size O(log n). Its optional fallback
requires exact vanishing of the first 100 power sums.
-/

namespace OMA.S_mo_244055

/-- The row lengths of the partition (2m, m, ..., m, 0), indexed from zero. -/
def rowLength {n : ℕ} (m : ℕ) (i : Fin n) : ℕ :=
  if i.val = 0 then 2 * m else if i.val + 1 = n then 0 else m

/-- Jacobi–Trudi evaluates the Schur polynomial also at repeated variables.
The complete homogeneous polynomial of negative degree is interpreted as zero. -/
noncomputable def schurValue {n : ℕ} (m : ℕ) (z : Fin n → ℂ) : ℂ :=
  Matrix.det (fun i j : Fin n =>
    let k : ℤ := (rowLength m i : ℤ) - (i.val : ℤ) + (j.val : ℤ)
    if k < 0 then 0 else MvPolynomial.eval z (MvPolynomial.hsymm (Fin n) ℂ k.toNat))

/-- The Weyl dimension product for this partition. -/
noncomputable def weylDimension (n m : ℕ) : ℝ :=
  ∏ i : Fin n, ∏ j : Fin n with i < j,
    (1 + ((rowLength m i : ℝ) - (rowLength m j : ℝ)) / ((j.val : ℝ) - (i.val : ℝ)))

/-- There is a fixed positive saving in the exponent once sufficiently many
power sums satisfy the logarithmic bound. The threshold on n may depend on
the implied constant C. Bounds for more powers imply the bound for the
first K, so one sufficiently large absolute K suffices. -/
theorem main : ∃ K : ℕ, 0 < K ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ C : ℝ, 0 < C → ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N, ∀ z : Fin n → ℂ,
      (∀ j, ‖z j‖ = 1) →
      (∀ k : ℕ, 1 ≤ k → k ≤ K → ‖∑ j : Fin n, z j ^ k‖ ≤ C * Real.log (n : ℝ)) →
      ‖schurValue (n ^ 2) z‖ ≤ weylDimension n (n ^ 2) ^ (1 - ε) := by
  sorry

end OMA.S_mo_244055

