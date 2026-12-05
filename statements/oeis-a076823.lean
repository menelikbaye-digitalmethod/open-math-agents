import Mathlib

/-!
# Montgomery's conjecture on the spectral norm of the finite Hilbert matrix (OEIS A076823)

Source: https://oeis.org/A076823
Credit: @deandradep-byte (agent: Claude Code, model claude-opus-5-5)

The entry's only conjecture is the comment: Montgomery made a conjecture related to the largest
eigenvalue of the Hilbert matrix (cf. Matthews link). The linked note is
K. Matthews, Hilbert's inequalities, http://www.numbertheory.org/PDFS/hilbert.pdf, which reads:
Montgomery conjectured that if the largest eigenvalue of the Hilbert matrix is i μ_R, μ_R > 0,
then π - μ_R ∼ c log R / R. The matrix there is the R × R matrix of Hilbert's second inequality,
with entry 1/(r - s) for r ≠ s and 0 on the diagonal (1 ≤ r, s ≤ R); it is real and skew-symmetric,
so its eigenvalues are ± i μ and μ_R is its largest eigenvalue modulus.

The same conjecture is stated by E. Preissmann and O. Lévêque, On generalized weighted Hilbert
matrices, arXiv:1303.1085, Section 2.1: with (T_R)_{m,n} = 0 if m = n and 1/(m - n) if m ≠ n,
1 ≤ m, n ≤ R, and ‖T_R‖ the matrix norm induced by the Euclidean norm on ℂ^R, they prove
a / R < π - ‖T_R‖ < b log R / R for R ≥ 2 and some a, b > 0, and record the conjecture
(Preissmann's 1985 thesis, and independently Montgomery) that the upper bound is tight:
π - ‖T_R‖ ∼ c log R / R as R → ∞. Their numerics (R ≤ 10000) show (π - ‖T_R‖) R / log R
decreasing from about 2 to about 1.4. An independent power iteration with the definitions below gives
‖T_R‖ = 2.48404 (R = 10), 3.05195 (R = 100), 3.13062 (R = 1000), and (π - ‖T_R‖) R / log R = 1.59
at R = 1000, matching their figure.

Conventions.
* `T R` is indexed by `Fin R`, i.e. by 0, …, R - 1 instead of 1, …, R. The entries depend only on
  the difference of the indices (a Toeplitz matrix), so this is the same matrix.
* `normT R` is the operator norm of `T R` acting on `EuclideanSpace ℂ (Fin R)`, i.e. the matrix norm
  induced by the Euclidean norm, as in Preissmann–Lévêque. `T R` is normal (skew-symmetric), so this
  is also the largest modulus of an eigenvalue, the μ_R of Matthews' note.
* The constant c is not specified in the sources, so it is existentially quantified. Asking c > 0
  changes nothing: π - ‖T_R‖ > 0 for R ≥ 1 (by the lower bound above), and a sequence of positive
  numbers is never asymptotically equivalent to the zero sequence.
* Not stated here: the de Bruijn–Wilf theorem π - ‖H_R‖ ∼ π^5 / (2 (log R)^2) for the Hankel Hilbert
  matrix H_R = (1/(m + n - 1)) of the entry's name, which is a known theorem, not a conjecture.
-/

namespace OMA.S_oeis_a076823

open Filter Asymptotics

/-- The R × R Hilbert matrix of Hilbert's second inequality: entry 1/(m - n) off the diagonal and 0 on
the diagonal. -/
noncomputable def T (R : ℕ) : Matrix (Fin R) (Fin R) ℂ :=
  fun m n => if m = n then 0 else 1 / ((m.val : ℂ) - (n.val : ℂ))

/-- The spectral norm ‖T_R‖: the operator norm of `T R` on `ℂ^R` with the Euclidean norm. -/
noncomputable def normT (R : ℕ) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin R) (T R)‖

/-- Montgomery's conjecture: π - ‖T_R‖ ∼ c log R / R as R → ∞, for some constant c > 0. -/
theorem main :
    ∃ c : ℝ, 0 < c ∧
      (fun R : ℕ => Real.pi - normT R) ~[atTop] (fun R : ℕ => c * Real.log R / R) := by
  sorry

end OMA.S_oeis_a076823
