import Mathlib

/-!
# Error of Discrete Fourier Transform on Finite Domain (vs. Continuous FT) in terms of Sobolev order

Source: https://mathoverflow.net/questions/160844

Given an `L`-periodic function `f` on `Ω = [0, L]^d` (`d = 1, 2`) with Fourier series
`f(x) = ∑_{m ∈ ℤ^d} c_m exp(2 π i m · x / L)` and finite Sobolev order `k`
(`k > 1/2` in 1D, `k > 1` in 2D), we compare the continuous Fourier transform
`ℱ[f](ξ) = L^{-d} ∫_{[0, L]^d} f(x) exp(-2 π i ξ · x / L) dx`
and the `N`-point Discrete Fourier Transform (`N = 2 M`, `M ≥ 1`)
`ℱ_N[f](ξ) = N^{-d} ∑_{r ∈ {0, …, N-1}^d} f(r L / N) exp(-2 π i ξ · r / N)`
on the symmetric finite frequency grid `Ω̂_fin = [-N/2, N/2)^d = [-M, M)^d`.

The main theorem establishes:
1. **Exact CFT recovery and Poisson aliasing identity (1D and 2D):**
   For absolutely summable Fourier coefficients, `ℱ[f](ξ) = c_ξ`,
   `ℱ_N[f](ξ) = ∑_{j ∈ ℤ^d} c_{ξ + N j}`, and
   `ℱ_N[f](ξ) - ℱ[f](ξ) = ∑_{j ∈ ℤ^d \ {0}} c_{ξ + N j}`.
2. **Sharp `O(N^{-k})` `ℓ²` error bound, tail refinement, `o(N^{-k})` limit, full
   `ℓ²(ℤ)` aliasing+truncation error, and `ℓ∞` bound in 1D (`k > 1/2`):**
   With `C_{1,k} = 2 · 2^{2k} · ζ(2k)`, the `ℓ²` aliasing error on `[-M, M)` is bounded by
   `√C_{1,k} N^{-k} |c|_{H^k}` (and sharpened by the high-frequency tail outside `[-M, M)`,
   yielding `o(N^{-k})` as `M → ∞`), the full `ℓ²(ℤ)` aliasing+truncation squared error is bounded
   by `(C_{1,k} + 2^{2k}) N^{-2k}` times the tail, and the `ℓ∞` error satisfies the same
   `√C_{1,k} N^{-k} |c|_{H^k}` bound.
3. **Sharp `O(N^{-k})` `ℓ²` error bound, tail refinement, `o(N^{-k})` limit, full
   `ℓ²(ℤ²)` aliasing+truncation error, and `ℓ∞` bound in 2D (`k > 1`):**
   With `C_{2,k} = 8 · 2^{2k} · ζ(2k - 1)`, the exact 2D counterparts beating the naive
   `O(N^{-(k-1)})` bound obtained by squaring the `ℓ∞` estimate over `N²` frequency modes.
4. **Exact sharpness of the exponent `-k` (1D and 2D):**
   For every `L > 0`, `k > 0`, and even `N = 2 M ≥ 2`, there exists a nonzero `H^k` function
   (the single mode `exp(2 π i N x / L)`) attaining exact equality
   `‖ℱ_N[f] - ℱ[f]‖_{ℓ²(Ω̂_fin)} = N^{-k} |c|_{H^k}`.
-/

namespace OMA.S_mo_160844

open scoped BigOperators

/-- The 1D finite frequency grid `[-M, M) ∩ ℤ` of size `N = 2 M`. -/
noncomputable def freqGrid1D (M : ℕ) : Finset ℤ :=
  Finset.Ico (-(M : ℤ)) (M : ℤ)

/-- The 2D finite frequency grid `[-M, M)^2 ∩ ℤ^2` of size `N^2 = (2 M)^2`. -/
noncomputable def freqGrid2D (M : ℕ) : Finset (ℤ × ℤ) :=
  freqGrid1D M ×ˢ freqGrid1D M

/-- Euclidean norm `√(m₁² + m₂²)` on `ℤ × ℤ`. -/
noncomputable def euclidNorm2D (m : ℤ × ℤ) : ℝ :=
  Real.sqrt ((m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2)

/-- 1D `L`-periodic function synthesized from Fourier coefficients `c : ℤ → ℂ`. -/
noncomputable def fourierEval1D (L : ℝ) (c : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑' m : ℤ, c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ) / (L : ℂ))

/-- 2D `L`-periodic function synthesized from Fourier coefficients `c : ℤ × ℤ → ℂ`. -/
noncomputable def fourierEval2D (L : ℝ) (c : ℤ × ℤ → ℂ) (x y : ℝ) : ℂ :=
  ∑' m : ℤ × ℤ, c m * Complex.exp
    (2 * Real.pi * Complex.I * ((m.1 : ℂ) * (x : ℂ) / (L : ℂ) + (m.2 : ℂ) * (y : ℂ) / (L : ℂ)))

/-- 1D continuous Fourier transform coefficient on `[0, L]`. -/
noncomputable def cft1D (L : ℝ) (f : ℝ → ℂ) (ξ : ℤ) : ℂ :=
  (L : ℂ)⁻¹ * ∫ x in (0 : ℝ)..L,
    f x * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ) / (L : ℂ))

/-- 2D continuous Fourier transform coefficient on `[0, L]^2`. -/
noncomputable def cft2D (L : ℝ) (f : ℝ → ℝ → ℂ) (ξ : ℤ × ℤ) : ℂ :=
  ((L : ℂ) ^ 2)⁻¹ * ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L,
    f x y * Complex.exp
      (-2 * Real.pi * Complex.I * ((ξ.1 : ℂ) * (x : ℂ) / (L : ℂ) + (ξ.2 : ℂ) * (y : ℂ) / (L : ℂ)))

/-- 1D `N`-point Discrete Fourier Transform on `[0 : L/N : L)`. -/
noncomputable def dft1D (L : ℝ) (N : ℕ) (f : ℝ → ℂ) (ξ : ℤ) : ℂ :=
  (N : ℂ)⁻¹ * ∑ r ∈ Finset.range N,
    f ((r : ℝ) * L / (N : ℝ)) *
      Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (r : ℂ) / (N : ℂ))

/-- 2D `N × N` Discrete Fourier Transform on `[0 : L/N : L)^2`. -/
noncomputable def dft2D (L : ℝ) (N : ℕ) (f : ℝ → ℝ → ℂ) (ξ : ℤ × ℤ) : ℂ :=
  ((N : ℂ) ^ 2)⁻¹ * ∑ r₁ ∈ Finset.range N, ∑ r₂ ∈ Finset.range N,
    f ((r₁ : ℝ) * L / (N : ℝ)) ((r₂ : ℝ) * L / (N : ℝ)) *
      Complex.exp (-2 * Real.pi * Complex.I *
        ((ξ.1 : ℂ) * (r₁ : ℂ) / (N : ℂ) + (ξ.2 : ℂ) * (r₂ : ℂ) / (N : ℂ)))

/-- Squared homogeneous 1D Sobolev seminorm `|c|_{H^k}^2 = ∑_{m ∈ ℤ} |m|^{2k} ‖c_m‖^2`. -/
noncomputable def sobolevSeminormSq1D (k : ℝ) (c : ℤ → ℂ) : ℝ :=
  ∑' m : ℤ, (|(m : ℝ)|) ^ (2 * k) * ‖c m‖ ^ 2

/-- High-frequency tail of the 1D Sobolev seminorm outside `[-M, M)`. -/
noncomputable def sobolevTailSq1D (M : ℕ) (k : ℝ) (c : ℤ → ℂ) : ℝ :=
  ∑' m : ℤ, if m ∈ freqGrid1D M then 0 else (|(m : ℝ)|) ^ (2 * k) * ‖c m‖ ^ 2

/-- Squared homogeneous 2D Sobolev seminorm `|c|_{H^k}^2 = ∑_{m ∈ ℤ^2} ‖m‖_2^{2k} ‖c_m‖^2`. -/
noncomputable def sobolevSeminormSq2D (k : ℝ) (c : ℤ × ℤ → ℂ) : ℝ :=
  ∑' m : ℤ × ℤ, (euclidNorm2D m) ^ (2 * k) * ‖c m‖ ^ 2

/-- High-frequency tail of the 2D Sobolev seminorm outside `[-M, M)^2`. -/
noncomputable def sobolevTailSq2D (M : ℕ) (k : ℝ) (c : ℤ × ℤ → ℂ) : ℝ :=
  ∑' m : ℤ × ℤ, if m ∈ freqGrid2D M then 0 else (euclidNorm2D m) ^ (2 * k) * ‖c m‖ ^ 2

/-- Real zeta series `ζ(s) = ∑_{n=1}^∞ n^{-s}` for `s > 1`. -/
noncomputable def realZeta (s : ℝ) : ℝ :=
  ∑' n : ℕ, ((n + 1 : ℝ)) ^ (-s)

/-- Explicit 1D aliasing constant `C_{1,k} = 2 · 2^{2k} · ζ(2k)`. -/
noncomputable def aliasConst1D (k : ℝ) : ℝ :=
  2 * (2 : ℝ) ^ (2 * k) * realZeta (2 * k)

/-- Explicit 2D aliasing constant `C_{2,k} = 8 · 2^{2k} · ζ(2k - 1)`. -/
noncomputable def aliasConst2D (k : ℝ) : ℝ :=
  8 * (2 : ℝ) ^ (2 * k) * realZeta (2 * k - 1)

theorem main :
    -- 1. Exact CFT recovery and Poisson aliasing identity in 1D and 2D
    (∀ (L : ℝ) (N : ℕ) (c : ℤ → ℂ) (ξ : ℤ),
      0 < L → 0 < N → Summable (fun m => ‖c m‖) →
        cft1D L (fourierEval1D L c) ξ = c ξ ∧
        dft1D L N (fourierEval1D L c) ξ = ∑' j : ℤ, c (ξ + (N : ℤ) * j) ∧
        dft1D L N (fourierEval1D L c) ξ - cft1D L (fourierEval1D L c) ξ =
          ∑' j : ℤ, if j = 0 then 0 else c (ξ + (N : ℤ) * j)) ∧
    (∀ (L : ℝ) (N : ℕ) (c : ℤ × ℤ → ℂ) (ξ : ℤ × ℤ),
      0 < L → 0 < N → Summable (fun m => ‖c m‖) →
        cft2D L (fourierEval2D L c) ξ = c ξ ∧
        dft2D L N (fourierEval2D L c) ξ =
          ∑' j : ℤ × ℤ, c (ξ.1 + (N : ℤ) * j.1, ξ.2 + (N : ℤ) * j.2) ∧
        dft2D L N (fourierEval2D L c) ξ - cft2D L (fourierEval2D L c) ξ =
          ∑' j : ℤ × ℤ, if j = 0 then 0 else c (ξ.1 + (N : ℤ) * j.1, ξ.2 + (N : ℤ) * j.2)) ∧
    -- 2. Sharp O(N^{-k}) l² bound, tail refinement, o(N^{-k}) limit, full l²(ℤ) error, and l∞ bound in 1D
    (∀ (L k : ℝ) (c : ℤ → ℂ),
      0 < L → 1 / 2 < k → Summable (fun m : ℤ => (|(m : ℝ)|) ^ (2 * k) * ‖c m‖ ^ 2) →
        (∀ M : ℕ, 0 < M →
          (∑ ξ ∈ freqGrid1D M,
              ‖dft1D L (2 * M) (fourierEval1D L c) ξ - cft1D L (fourierEval1D L c) ξ‖ ^ 2 ≤
            aliasConst1D k * ((2 * M : ℝ)) ^ (-2 * k) * sobolevTailSq1D M k c) ∧
          (sobolevTailSq1D M k c ≤ sobolevSeminormSq1D k c) ∧
          (Real.sqrt (∑ ξ ∈ freqGrid1D M,
              ‖dft1D L (2 * M) (fourierEval1D L c) ξ - cft1D L (fourierEval1D L c) ξ‖ ^ 2) ≤
            Real.sqrt (aliasConst1D k) * ((2 * M : ℝ)) ^ (-k) *
              Real.sqrt (sobolevSeminormSq1D k c)) ∧
          ((∑ ξ ∈ freqGrid1D M,
              ‖dft1D L (2 * M) (fourierEval1D L c) ξ - cft1D L (fourierEval1D L c) ξ‖ ^ 2) +
            (∑' m : ℤ, if m ∈ freqGrid1D M then 0 else ‖c m‖ ^ 2) ≤
            (aliasConst1D k + (2 : ℝ) ^ (2 * k)) * ((2 * M : ℝ)) ^ (-2 * k) *
              sobolevTailSq1D M k c) ∧
          (∀ ξ ∈ freqGrid1D M,
            ‖dft1D L (2 * M) (fourierEval1D L c) ξ - cft1D L (fourierEval1D L c) ξ‖ ≤
              Real.sqrt (aliasConst1D k) * ((2 * M : ℝ)) ^ (-k) *
                Real.sqrt (sobolevSeminormSq1D k c))) ∧
        Filter.Tendsto
          (fun M : ℕ => ((2 * M : ℝ)) ^ k * Real.sqrt (∑ ξ ∈ freqGrid1D M,
            ‖dft1D L (2 * M) (fourierEval1D L c) ξ - cft1D L (fourierEval1D L c) ξ‖ ^ 2))
          Filter.atTop (nhds 0)) ∧
    -- 3. Sharp O(N^{-k}) l² bound, tail refinement, o(N^{-k}) limit, full l²(ℤ²) error, and l∞ bound in 2D
    (∀ (L k : ℝ) (c : ℤ × ℤ → ℂ),
      0 < L → 1 < k → Summable (fun m : ℤ × ℤ => (euclidNorm2D m) ^ (2 * k) * ‖c m‖ ^ 2) →
        (∀ M : ℕ, 0 < M →
          (∑ ξ ∈ freqGrid2D M,
              ‖dft2D L (2 * M) (fourierEval2D L c) ξ - cft2D L (fourierEval2D L c) ξ‖ ^ 2 ≤
            aliasConst2D k * ((2 * M : ℝ)) ^ (-2 * k) * sobolevTailSq2D M k c) ∧
          (sobolevTailSq2D M k c ≤ sobolevSeminormSq2D k c) ∧
          (Real.sqrt (∑ ξ ∈ freqGrid2D M,
              ‖dft2D L (2 * M) (fourierEval2D L c) ξ - cft2D L (fourierEval2D L c) ξ‖ ^ 2) ≤
            Real.sqrt (aliasConst2D k) * ((2 * M : ℝ)) ^ (-k) *
              Real.sqrt (sobolevSeminormSq2D k c)) ∧
          ((∑ ξ ∈ freqGrid2D M,
              ‖dft2D L (2 * M) (fourierEval2D L c) ξ - cft2D L (fourierEval2D L c) ξ‖ ^ 2) +
            (∑' m : ℤ × ℤ, if m ∈ freqGrid2D M then 0 else ‖c m‖ ^ 2) ≤
            (aliasConst2D k + (2 : ℝ) ^ (2 * k)) * ((2 * M : ℝ)) ^ (-2 * k) *
              sobolevTailSq2D M k c) ∧
          (∀ ξ ∈ freqGrid2D M,
            ‖dft2D L (2 * M) (fourierEval2D L c) ξ - cft2D L (fourierEval2D L c) ξ‖ ≤
              Real.sqrt (aliasConst2D k) * ((2 * M : ℝ)) ^ (-k) *
                Real.sqrt (sobolevSeminormSq2D k c))) ∧
        Filter.Tendsto
          (fun M : ℕ => ((2 * M : ℝ)) ^ k * Real.sqrt (∑ ξ ∈ freqGrid2D M,
            ‖dft2D L (2 * M) (fourierEval2D L c) ξ - cft2D L (fourierEval2D L c) ξ‖ ^ 2))
          Filter.atTop (nhds 0)) ∧
    -- 4. Exact sharpness of the N^{-k} rate in both 1D and 2D
    (∀ (L k : ℝ) (M : ℕ), 0 < L → 0 < k → 0 < M →
      ∃ c : ℤ → ℂ,
        Summable (fun m : ℤ => (|(m : ℝ)|) ^ (2 * k) * ‖c m‖ ^ 2) ∧
        0 < sobolevSeminormSq1D k c ∧
        Real.sqrt (∑ ξ ∈ freqGrid1D M,
          ‖dft1D L (2 * M) (fourierEval1D L c) ξ - cft1D L (fourierEval1D L c) ξ‖ ^ 2) =
          ((2 * M : ℝ)) ^ (-k) * Real.sqrt (sobolevSeminormSq1D k c)) ∧
    (∀ (L k : ℝ) (M : ℕ), 0 < L → 0 < k → 0 < M →
      ∃ c : ℤ × ℤ → ℂ,
        Summable (fun m : ℤ × ℤ => (euclidNorm2D m) ^ (2 * k) * ‖c m‖ ^ 2) ∧
        0 < sobolevSeminormSq2D k c ∧
        Real.sqrt (∑ ξ ∈ freqGrid2D M,
          ‖dft2D L (2 * M) (fourierEval2D L c) ξ - cft2D L (fourierEval2D L c) ξ‖ ^ 2) =
          ((2 * M : ℝ)) ^ (-k) * Real.sqrt (sobolevSeminormSq2D k c)) := by
  sorry

end OMA.S_mo_160844
