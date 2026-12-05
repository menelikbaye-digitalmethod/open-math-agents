import Mathlib

/-!
# Trigonometric sums and residue representations

Source: https://mathoverflow.net/questions/418999
Problem by Delmastro (MathOverflow; CC BY-SA 4.0).

For integers `k ≥ 0` and `g ≥ 1`, let
* `unweightedSum k g = ∑_{n=1}^k 2 * sin(n * π / (2k + 2))^(-2g)`
* `alternatingSum k g = ∑_{n=1}^k 2 * (-1)^n * sin(n * π / (2k + 2))^(-2g)`

We formalize:
1. The residue representation stated by the author for `unweightedSum k g`.
2. The analogous residue representation for `alternatingSum k g` using `e^(π i t) / (e^(2 π i t) - 1)`.
3. Simpler residue-free representations for both sums:
   - Exact reductions to `cosecEvenSum m g = ∑_{n=1}^{m-1} sin(n * π / m)^(-2g)`;
   - Exact rational/trigonometric partial-fraction generating-function identities for all `m ≥ 1`;
   - Explicit polynomial closed forms for `g = 1` and `g = 2`.
-/

namespace OMA.S_mo_418999

/-- Unweighted trigonometric sum `∑_{n=1}^k 2 * sin(n * π / (2k + 2))^(-2g)`. -/
noncomputable def unweightedSum (k g : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 k,
    2 * (Real.sin ((n : ℝ) * Real.pi / (2 * (k : ℝ) + 2))) ^ (-(2 * (g : ℤ)))

/-- Alternating trigonometric sum `∑_{n=1}^k 2 * (-1)^n * sin(n * π / (2k + 2))^(-2g)`. -/
noncomputable def alternatingSum (k g : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 k,
    2 * (-1 : ℝ) ^ n * (Real.sin ((n : ℝ) * Real.pi / (2 * (k : ℝ) + 2))) ^ (-(2 * (g : ℤ)))

/-- Full even-power cosecant sum `∑_{n=1}^{m-1} sin(n * π / m)^(-2g)`. -/
noncomputable def cosecEvenSum (m g : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 (m - 1),
    (Real.sin ((n : ℝ) * Real.pi / (m : ℝ))) ^ (-(2 * (g : ℤ)))

/-- Residue at `0` computed via Cauchy contour integral on a small circle `C(0, r)`. -/
noncomputable def resAtZero (f : ℂ → ℂ) (r : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∮ t in C(0, r), f t

/-- Residue formulas and simpler residue-free generating functions and closed forms for both
trigonometric sums. -/
theorem main :
    (∀ (k g : ℕ) (_hg : 1 ≤ g) (r : ℝ) (_hr0 : 0 < r) (_hr1 : r < 1),
      ((unweightedSum k g : ℂ) =
        -1 - 2 * (Real.pi : ℂ) * Complex.I *
          resAtZero (fun t =>
            (Complex.sin ((Real.pi : ℂ) * t / (2 * (k : ℂ) + 2))) ^ (-(2 * (g : ℤ))) /
              (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t) - 1)) r) ∧
      ((alternatingSum k g : ℂ) =
        -(-1 : ℂ) ^ (k + 1) - 2 * (Real.pi : ℂ) * Complex.I *
          resAtZero (fun t =>
            (Complex.sin ((Real.pi : ℂ) * t / (2 * (k : ℂ) + 2))) ^ (-(2 * (g : ℤ))) *
              Complex.exp ((Real.pi : ℂ) * Complex.I * t) /
              (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t) - 1)) r)) ∧
    (∀ (k g : ℕ),
      unweightedSum k g = cosecEvenSum (2 * k + 2) g - 1 ∧
      alternatingSum k g =
        2 * cosecEvenSum (k + 1) g - cosecEvenSum (2 * k + 2) g - (-1 : ℝ) ^ (k + 1)) ∧
    (∀ (m : ℕ) (_hm : 1 ≤ m),
      cosecEvenSum m 1 = ((m : ℝ) ^ 2 - 1) / 3 ∧
      cosecEvenSum m 2 = ((m : ℝ) ^ 2 - 1) * ((m : ℝ) ^ 2 + 11) / 45) ∧
    (∀ (m : ℕ) (_hm : 1 ≤ m) (z : ℂ),
      Complex.sin z ≠ 0 → Complex.sin ((m : ℂ) * z) ≠ 0 →
      (∀ n ∈ Finset.Icc 1 (m - 1),
        Complex.sin z ^ 2 ≠ Complex.sin ((n : ℂ) * (Real.pi : ℂ) / (m : ℂ)) ^ 2) →
      ∑ n ∈ Finset.Icc 1 (m - 1),
        (Complex.sin z * Complex.cos z) /
          (Complex.sin ((n : ℂ) * (Real.pi : ℂ) / (m : ℂ)) ^ 2 - Complex.sin z ^ 2) =
        Complex.cos z / Complex.sin z -
          (m : ℂ) * (Complex.cos ((m : ℂ) * z) / Complex.sin ((m : ℂ) * z))) ∧
    (∀ (k : ℕ) (z : ℂ),
      Complex.sin z ≠ 0 → Complex.sin ((2 * (k : ℂ) + 2) * z) ≠ 0 →
      (∀ n ∈ Finset.Icc 1 (2 * k + 1),
        Complex.sin z ^ 2 ≠
          Complex.sin ((n : ℂ) * (Real.pi : ℂ) / (2 * (k : ℂ) + 2)) ^ 2) →
      ∑ n ∈ Finset.Icc 1 (2 * k + 1),
        (-1 : ℂ) ^ n * (Complex.sin z * Complex.cos z) /
          (Complex.sin ((n : ℂ) * (Real.pi : ℂ) / (2 * (k : ℂ) + 2)) ^ 2 -
            Complex.sin z ^ 2) =
        Complex.cos z / Complex.sin z -
          (2 * (k : ℂ) + 2) / Complex.sin ((2 * (k : ℂ) + 2) * z)) := by
  sorry

end OMA.S_mo_418999
