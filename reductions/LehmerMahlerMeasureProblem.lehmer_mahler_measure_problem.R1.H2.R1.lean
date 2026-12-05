import OMAReductions.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_R1

-- Reduction LehmerMahlerMeasureProblem.lehmer_mahler_measure_problem.R1.H2.R1 of step LehmerMahlerMeasureProblem.lehmer_mahler_measure_problem.R1.H2
-- Credit: @Oceanswave

/-!
# Monic Even-Degree (≥ 4) Normalization for Reciprocal Lehmer's Problem

Applies four unconditional algebraic reductions to
`LehmerMahlerMeasureProblem.lehmer_mahler_measure_problem.R1.H2` (irreducible reciprocal
integer polynomials with Mahler measure `> 1`):
1. Discharges all non-monic polynomials (`2 ≤ |f.leadingCoeff|`), where
   `M(f) ≥ |f.leadingCoeff| ≥ 2`.
2. Normalizes sign (`f ↦ -f`) to obtain `f.Monic`, preserving irreducibility, reciprocity,
   and Mahler measure.
3. Eliminates degree `0` (`f = 1` is a unit) and all odd degrees: for odd-degree reciprocal
   `f`, `f(-1) = 0` forces `(X + 1) ∣ f`, so irreducibility yields `f = X + 1` with `M(f) = 1`.
4. Eliminates degree `2` (`f = X ^ 2 + b * X + 1`): for `|b| ≤ 2`, either `f = (X ± 1) ^ 2`
   (reducible) or all roots lie on the unit circle (`M(f) = 1`); for `|b| ≥ 3`, explicit
   quadratic factorization yields `M(f) ≥ 2`.
-/

open Polynomial

namespace OMA.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_R1_H2_R1

def H1 : Prop :=
  (∃ c : ℝ, 1 < c ∧ ∀ f : ℤ[X], f.Monic → Irreducible f → f.reverse = f →
    Even f.natDegree → 4 ≤ f.natDegree →
    1 < LehmerMahlerMeasureProblem.mahlerMeasureZ f →
    c ≤ LehmerMahlerMeasureProblem.mahlerMeasureZ f) →
  (∃ c : ℝ, 1 < c ∧ ∀ f : ℤ[X], Irreducible f → f.reverse = f →
    1 < LehmerMahlerMeasureProblem.mahlerMeasureZ f →
    c ≤ LehmerMahlerMeasureProblem.mahlerMeasureZ f)

def H2 : Prop :=
  ∃ c : ℝ, 1 < c ∧ ∀ f : ℤ[X], f.Monic → Irreducible f → f.reverse = f →
    Even f.natDegree → 4 ≤ f.natDegree →
    1 < LehmerMahlerMeasureProblem.mahlerMeasureZ f →
    c ≤ LehmerMahlerMeasureProblem.mahlerMeasureZ f

theorem main : H1 → H2 → OMA.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_R1_H2_R1
