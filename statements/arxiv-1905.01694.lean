import Mathlib

/-!
# Differential Inequalities and Univalent Functions

Source: https://arxiv.org/abs/1905.01694 (R. M. Ali, M. Obradović, S. Ponnusamy)
Credit: @marcusbuffett

The abstract's main result: the harmonic mean `F = 2 f g / (f + g)` of two functions in the
class `M` lies again in `M`, and the same holds for the related classes `U`, `P` and `N`
(Theorems 1, 2, 3 of the paper and the remark after Theorem 3 for `P`), under the paper's
hypothesis `(f(z) + g(z)) / z ≠ 0` in the unit disk `𝔻`.

Conventions.
* `A`: functions holomorphic in `𝔻` with `f 0 = 0` and `f' 0 = 1`. The classes `U, P, M, N`
  are defined by inequalities involving `z / f(z)` and its derivatives at every `z ∈ 𝔻`;
  these only make sense when `z / f(z)` is holomorphic in `𝔻`, i.e. `f(z) ≠ 0` for
  `z ∈ 𝔻 \ {0}` (for the classes themselves this is automatic, as they consist of univalent
  functions). We record this standing requirement explicitly.
* The value of `z / f(z)` at `z = 0` is the removable value `1`, which Lean's division does
  not produce, so the defining inequalities are imposed for `z ∈ 𝔻, z ≠ 0`. Since the
  operators are continuous on `𝔻` (being built from the holomorphic function `z / f(z)`),
  this is equivalent to imposing them on all of `𝔻`.
* Likewise `(f(z) + g(z)) / z` has the removable value `2` at `z = 0`, so the hypothesis
  `(f(z) + g(z)) / z ≠ 0` in `𝔻` is the condition `f(z) + g(z) ≠ 0` for `z ∈ 𝔻, z ≠ 0`.
* The harmonic mean is `F(z) = 2 f(z) g(z) / (f(z) + g(z))`; at `z = 0` Lean's value `0`
  agrees with its removable value.
-/

namespace OMA.S_arxiv_1905_01694

open Metric

/-- Normalized holomorphic functions in the unit disk (class `A`) for which `z / f(z)` is
holomorphic in `𝔻`. -/
def IsNormalized (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (ball 0 1) ∧ f 0 = 0 ∧ deriv f 0 = 1 ∧
    ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0

/-- `U_f(z) = f'(z) (z / f(z))^2 - 1`. -/
noncomputable def opU (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  deriv f z * (z / f z) ^ 2 - 1

/-- `P_f(z) = (z / f(z))''`. -/
noncomputable def opP (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  deriv^[2] (fun w => w / f w) z

/-- `M_f(z) = z^2 (z / f(z))'' + f'(z) (z / f(z))^2 - 1`. -/
noncomputable def opM (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  z ^ 2 * deriv^[2] (fun w => w / f w) z + deriv f z * (z / f z) ^ 2 - 1

/-- `N_f(z) = -z^3 (z / f(z))''' + f'(z) (z / f(z))^2 - 1`. -/
noncomputable def opN (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  -z ^ 3 * deriv^[3] (fun w => w / f w) z + deriv f z * (z / f z) ^ 2 - 1

/-- The class `U`: `|f'(z) (z / f(z))^2 - 1| ≤ 1` in `𝔻`. -/
def classU : Set (ℂ → ℂ) :=
  {f | IsNormalized f ∧ ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → ‖opU f z‖ ≤ 1}

/-- The class `P`: `|(z / f(z))''| ≤ 2` in `𝔻`. -/
def classP : Set (ℂ → ℂ) :=
  {f | IsNormalized f ∧ ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → ‖opP f z‖ ≤ 2}

/-- The class `M`: `|M_f(z)| ≤ 1` in `𝔻`. -/
def classM : Set (ℂ → ℂ) :=
  {f | IsNormalized f ∧ ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → ‖opM f z‖ ≤ 1}

/-- The class `N`: `|N_f(z)| ≤ 1` in `𝔻`. -/
def classN : Set (ℂ → ℂ) :=
  {f | IsNormalized f ∧ ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → ‖opN f z‖ ≤ 1}

/-- The harmonic mean `F = 2 f g / (f + g)` of `f` and `g`. -/
noncomputable def harmonicMean (f g : ℂ → ℂ) : ℂ → ℂ :=
  fun z => 2 * f z * g z / (f z + g z)

/-- Theorems 1, 2, 3 of the paper and the remark for `P`: each of the classes `U, P, M, N`
is closed under the harmonic mean of two members `f, g` with `(f(z) + g(z)) / z ≠ 0`
in `𝔻`. -/
theorem main :
    ∀ f g : ℂ → ℂ, (∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → f z + g z ≠ 0) →
      (f ∈ classU → g ∈ classU → harmonicMean f g ∈ classU) ∧
      (f ∈ classP → g ∈ classP → harmonicMean f g ∈ classP) ∧
      (f ∈ classM → g ∈ classM → harmonicMean f g ∈ classM) ∧
      (f ∈ classN → g ∈ classN → harmonicMean f g ∈ classN) := by
  sorry

end OMA.S_arxiv_1905_01694
