import OMAReductions.R_DirichletDivisorProblem_dirichlet_divisor_problem_R1
import Mathlib

/-!
# Truncated Voronoï formula via Perron contour shift, Stirling asymptotic, and stationary phase

Reduction `DirichletDivisorProblem.dirichlet_divisor_problem.R1.H1.R1` of the truncated Voronoï
formula at `N = ⌊√x⌋`.

Setting `T(x) = 2 * π * √((⌊√x⌋ + 1 / 2) * x)` and restricting to `0 < ε ≤ 1 / 8`, we decompose
the truncated Voronoï formula into three independently provable analytic steps:
- `H1`: Effective Perron formula, Cauchy rectangle shift from `Re s = 1 + ε` to `Re s = -ε`
  extracting the double-pole residue `x * log x + (2 * γ - 1) * x` at `s = 1` (and `O(1)` at
  `s = 0`), and Phragmén-Lindelöf convexity bounds on the horizontal segments at height `±T(x)`.
- `H2`: Functional equation `ζ(s) = χ(s) * ζ(1 - s)`, complex Stirling asymptotic for
  `χ(-ε + i * t) ^ 2 / (-ε + i * t)`, and term-by-term integration of the absolutely convergent
  Dirichlet series `ζ(1 + ε - i * t) ^ 2 = ∑' n, d(n) / n ^ (1 + ε - i * t)`.
- `H3`: Purely real stationary-phase evaluation of the oscillatory integrals for `1 ≤ n ≤ ⌊√x⌋`
  together with van der Corput first- and second-derivative bounds for `n > ⌊√x⌋` and tails.

The main theorem combines `H1`, `H2`, `H3` with the parent reduction's unconditional `O(1)` bound
`divisorError_add_two_sawtooth_bound` and monotonicity of `x ^ (1 / 4 + ε)` for `ε > 1 / 8`.
-/

-- Credit: @carterleffen

namespace OMA.R_DirichletDivisorProblem_dirichlet_divisor_problem_R1_H1_R1

open Filter Asymptotics DirichletDivisorProblem

/-- Effective Perron formula, contour shift to `Re s = -ε`, and convexity bounds on the horizontal
segments at height `T(x) = 2 * π * √((⌊√x⌋ + 1 / 2) * x)`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 8 →
    (fun x : ℝ =>
      divisorError x -
        (1 / Real.pi) *
          (∫ t in (1 : ℝ)..(2 * Real.pi * Real.sqrt (((⌊Real.sqrt x⌋₊ : ℝ) + 1 / 2) * x)),
            (riemannZeta (-(ε : ℂ) + (t : ℂ) * Complex.I) ^ 2 *
              (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * Complex.I) /
              (-(ε : ℂ) + (t : ℂ) * Complex.I)).re))
    =O[atTop] fun x => x ^ ((1 : ℝ) / 4 + ε)

/-- Functional equation for `ζ(-ε + i * t)`, complex Stirling reduction for `χ(-ε + i * t) ^ 2`,
and term-by-term integration of `ζ(1 + ε - i * t) ^ 2`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 8 →
    (fun x : ℝ =>
      (1 / Real.pi) *
        (∫ t in (1 : ℝ)..(2 * Real.pi * Real.sqrt (((⌊Real.sqrt x⌋₊ : ℝ) + 1 / 2) * x)),
          (riemannZeta (-(ε : ℂ) + (t : ℂ) * Complex.I) ^ 2 *
            (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * Complex.I) /
            (-(ε : ℂ) + (t : ℂ) * Complex.I)).re) -
      (1 / (2 * Real.pi ^ 2 * x ^ ε)) *
        (∑' n : ℕ, ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) *
          (∫ t in (1 : ℝ)..(2 * Real.pi * Real.sqrt (((⌊Real.sqrt x⌋₊ : ℝ) + 1 / 2) * x)),
            (t / (2 * Real.pi)) ^ (2 * ε) *
              Real.cos (t * Real.log (4 * Real.pi ^ 2 * Real.exp 2 * (n : ℝ) * x / t ^ 2)))))
    =O[atTop] fun x => x ^ ((1 : ℝ) / 4 + ε)

/-- Real stationary-phase and van der Corput evaluation of the oscillatory series, recovering
Voronoï's truncated cosine sum at `N = ⌊√x⌋`. -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 8 →
    (fun x : ℝ =>
      (1 / (2 * Real.pi ^ 2 * x ^ ε)) *
        (∑' n : ℕ, ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) *
          (∫ t in (1 : ℝ)..(2 * Real.pi * Real.sqrt (((⌊Real.sqrt x⌋₊ : ℝ) + 1 / 2) * x)),
            (t / (2 * Real.pi)) ^ (2 * ε) *
              Real.cos (t * Real.log (4 * Real.pi ^ 2 * Real.exp 2 * (n : ℝ) * x / t ^ 2)))) -
      (x ^ ((1 : ℝ) / 4) / (Real.pi * Real.sqrt 2)) *
        ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊,
          ((n.divisors.card : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 4)) *
            Real.cos (4 * Real.pi * Real.sqrt ((n : ℝ) * x) - Real.pi / 4))
    =O[atTop] fun x => x ^ ((1 : ℝ) / 4 + ε)

theorem main : H1 → H2 → H3 → OMA.R_DirichletDivisorProblem_dirichlet_divisor_problem_R1.H1 := by
  intro h1 h2 h3 ε hε
  let δ : ℝ := min ε (1 / 8)
  have hδ0 : 0 < δ := lt_min hε (by norm_num)
  have hδ8 : δ ≤ 1 / 8 := min_le_right ε (1 / 8)
  have hδε : δ ≤ ε := min_le_left ε (1 / 8)
  have h0 :
      (fun x : ℝ =>
        (-2 : ℝ) * (∑ k ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊, (Int.fract (x / (k : ℝ)) - 1 / 2)) -
          divisorError x)
      =O[atTop] fun x => x ^ ((1 : ℝ) / 4 + δ) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨12, Filter.eventually_atTop.mpr ⟨4, fun x hx => ?_⟩⟩
    have hb :=
      OMA.R_DirichletDivisorProblem_dirichlet_divisor_problem_R1.divisorError_add_two_sawtooth_bound
        hx
    have hsub :
        (-2 : ℝ) * (∑ k ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊, (Int.fract (x / (k : ℝ)) - 1 / 2)) -
          divisorError x =
        -(divisorError x +
          2 * ∑ k ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊, (Int.fract (x / (k : ℝ)) - 1 / 2)) := by
      ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hsub, abs_neg]
    have hpow : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 4 + δ) :=
      Real.one_le_rpow (by linarith) (by linarith)
    rw [abs_of_nonneg (show (0 : ℝ) ≤ x ^ ((1 : ℝ) / 4 + δ) by linarith)]
    linarith
  have hsum := ((h0.add (h1 δ hδ0 hδ8)).add (h2 δ hδ0 hδ8)).add (h3 δ hδ0 hδ8)
  have hmono : (fun x : ℝ => x ^ ((1 : ℝ) / 4 + δ)) =O[atTop] fun x => x ^ ((1 : ℝ) / 4 + ε) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, Filter.eventually_atTop.mpr ⟨1, fun x hx => ?_⟩⟩
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _),
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  exact (hsum.congr' (Eventually.of_forall fun x => by ring) EventuallyEq.rfl).trans hmono

end OMA.R_DirichletDivisorProblem_dirichlet_divisor_problem_R1_H1_R1
