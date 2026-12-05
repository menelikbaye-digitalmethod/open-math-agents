import Mathlib

/-!
# Exponential sum vs. exponential integral via partial summation and Poisson summation

Source: https://mathoverflow.net/questions/437721 (MathOverflow question 437721, CC BY-SA).

Given an exponential sum `∑_{M < m ≤ M'} e(f(m))` (`e(x) := exp(2π i x)`) and its approximating
exponential integral `∫_M^{M'} e(f(u)) du` in the Kuzmin–Landau range `|f'(u)| ≤ 1/2`, the question
asks what distinguishes partial summation (Euler–Maclaurin with the sawtooth function
`ρ(u) = {u} - 1/2`) from the Poisson summation formula, and how the two methods connect.

Definitions:
- `e x := Complex.exp (2 * Real.pi * Complex.I * x)`
- `sawtooth u := u - (⌊u⌋ : ℝ) - 1 / 2` (the periodic sawtooth `{u} - 1/2`)
- `sawtoothPartialSum N u := -∑ k ∈ Finset.Icc 1 N, (e (k * u) - e (-k * u)) / (2π i k)`
  (the `N`-th symmetric Fourier partial sum of `sawtooth`)

`theorem main` establishes all five parts of the complete mathematical answer:
1. **Exact Euler–Maclaurin / partial summation identity and naive bound:** For any `C¹` phase `f`
   on `[M, M']` (`M ≤ M'` integers),
   `∑_{M < m ≤ M'} e(f(m)) = ∫_M^{M'} e(f(u)) du + (1/2)(e(f(M')) - e(f(M))) + 2π i ∫_M^{M'} f'(u) e(f(u)) ρ(u) du`,
   yielding the naive bound `‖∑ - ∫‖ ≤ 1 + π ∫_M^{M'} |f'(u)| du` (which loses a factor of `M' - M`
   when `f'` does not vanish).
2. **Exact Fourier–Poisson connection:** Integrating by parts against `sawtoothPartialSum N` gives
   the exact identity
   `2π i ∫_M^{M'} f'(u) e(f(u)) S_N(u) du = ∑_{k=1}^N (∫_M^{M'} e(f(u) + k u) du + ∫_M^{M'} e(f(u) - k u) du)`
   with zero boundary terms at integer endpoints; moreover `∫_0^1 ‖ρ(u) - S_N(u)‖² du = 1/12 - ∑_{k=1}^N 1/(2π² k²) → 0`,
   producing the exact infinite Poisson summation representation of `∑ e(f(m)) - ∫ e(f(u)) du`.
3. **First-derivative oscillatory integral bound (Titchmarsh Lemma 4.2) and paired-mode cancellation:**
   For `C²` phase `g` with monotone `g'` and `|g'| ≥ λ > 0`, `‖∫_a^b e(g(u)) du‖ ≤ 1 / (π λ)`.
   When `f'` is monotone with `|f'| ≤ θ < 1`, each shifted mode `k ≥ 1` satisfies
   `‖∫_M^{M'} e(f(u) ± k u) du‖ ≤ 1 / (π (k - θ))`, while pairing `+k` and `-k` cancels the
   leading `1/k` boundary terms to give `‖∫ e(f + k u) + ∫ e(f - k u)‖ ≤ 4 θ / (π (k - θ)²)`.
4. **Full Titchmarsh Lemma 4.8 uniform `O(1)` bound:** For monotone `f'` with `|f'| ≤ θ < 1`,
   `‖∑_{M < m ≤ M'} e(f(m)) - ∫_M^{M'} e(f(u)) du‖ ≤ 1 + (4 θ / π) (1 / (1 - θ)² + π² / 6)`,
   independent of `M, M'`.
5. **Sharpness and linear-phase comparison (`f(u) = α u`):** Exact closed forms for sum and
   integral when `0 < |α| ≤ 1/2`, uniform `O(1)` true error vs. linearly diverging naive partial
   summation bound `1 + π |α| (M' - M)`, and sharpness of `|f'| < 1` at `α = 1` where
   `∑ e(m) = M' - M` while `∫ e(u) du = 0`.
-/

namespace OMA.S_mo_437721

open scoped BigOperators

/-- The additive character `e(x) = exp(2π i x)`. -/
noncomputable def e (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * x)

/-- The periodic sawtooth function `ρ(u) = {u} - 1/2 = u - ⌊u⌋ - 1/2`. -/
noncomputable def sawtooth (u : ℝ) : ℝ :=
  u - (⌊u⌋ : ℝ) - 1 / 2

/-- The `N`-th symmetric Fourier partial sum of `sawtooth`:
`S_N(u) = -∑_{k=1}^N (e(k u) - e(-k u)) / (2π i k)`. -/
noncomputable def sawtoothPartialSum (N : ℕ) (u : ℝ) : ℂ :=
  -∑ k ∈ Finset.Icc 1 N,
    (e ((k : ℝ) * u) - e (-(k : ℝ) * u)) / (2 * Real.pi * Complex.I * (k : ℂ))

theorem main :
    -- Part 1: Exact Euler–Maclaurin / partial summation identity and naive bound
    (∀ (M M' : ℤ), M ≤ M' → ∀ (f f' : ℝ → ℝ),
      (∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), HasDerivAt f (f' u) u) →
      ContinuousOn f' (Set.Icc (M : ℝ) (M' : ℝ)) →
      (∑ m ∈ Finset.Ioc M M', e (f m) =
        (∫ u in (M : ℝ)..(M' : ℝ), e (f u)) +
        (1 / 2 : ℂ) * (e (f M') - e (f M)) +
        2 * Real.pi * Complex.I *
          ∫ u in (M : ℝ)..(M' : ℝ), (f' u : ℂ) * e (f u) * (sawtooth u : ℂ)) ∧
      ‖(∑ m ∈ Finset.Ioc M M', e (f m)) - ∫ u in (M : ℝ)..(M' : ℝ), e (f u)‖ ≤
        1 + Real.pi * ∫ u in (M : ℝ)..(M' : ℝ), |f' u|) ∧
    -- Part 2: Exact Fourier–Poisson connection, L² convergence, and infinite Poisson identity
    ((∀ (M M' : ℤ), M ≤ M' → ∀ (N : ℕ) (f f' : ℝ → ℝ),
        (∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), HasDerivAt f (f' u) u) →
        ContinuousOn f' (Set.Icc (M : ℝ) (M' : ℝ)) →
        2 * Real.pi * Complex.I *
            ∫ u in (M : ℝ)..(M' : ℝ), (f' u : ℂ) * e (f u) * sawtoothPartialSum N u =
          ∑ k ∈ Finset.Icc 1 N,
            ((∫ u in (M : ℝ)..(M' : ℝ), e (f u + (k : ℝ) * u)) +
             ∫ u in (M : ℝ)..(M' : ℝ), e (f u - (k : ℝ) * u))) ∧
      ((∀ N : ℕ,
          ∫ u in (0 : ℝ)..1, ‖(sawtooth u : ℂ) - sawtoothPartialSum N u‖ ^ 2 =
            1 / 12 - ∑ k ∈ Finset.Icc 1 N, 1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2)) ∧
        Filter.Tendsto
          (fun N : ℕ => ∫ u in (0 : ℝ)..1, ‖(sawtooth u : ℂ) - sawtoothPartialSum N u‖ ^ 2)
          Filter.atTop (nhds 0)) ∧
      (∀ (M M' : ℤ), M ≤ M' → ∀ (f f' : ℝ → ℝ),
        (∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), HasDerivAt f (f' u) u) →
        ContinuousOn f' (Set.Icc (M : ℝ) (M' : ℝ)) →
        Filter.Tendsto
          (fun N : ℕ =>
            (1 / 2 : ℂ) * (e (f M') - e (f M)) +
            ∑ k ∈ Finset.Icc 1 N,
              ((∫ u in (M : ℝ)..(M' : ℝ), e (f u + (k : ℝ) * u)) +
               ∫ u in (M : ℝ)..(M' : ℝ), e (f u - (k : ℝ) * u)))
          Filter.atTop
          (nhds ((∑ m ∈ Finset.Ioc M M', e (f m)) - ∫ u in (M : ℝ)..(M' : ℝ), e (f u))))) ∧
    -- Part 3: First-derivative oscillatory integral bound and mode-by-mode / paired-mode bounds
    ((∀ (a b lam : ℝ), a ≤ b → 0 < lam → ∀ (g g' g'' : ℝ → ℝ),
        (∀ u ∈ Set.Icc a b, HasDerivAt g (g' u) u) →
        (∀ u ∈ Set.Icc a b, HasDerivAt g' (g'' u) u) →
        ContinuousOn g'' (Set.Icc a b) →
        ((∀ u ∈ Set.Icc a b, 0 ≤ g'' u) ∨ (∀ u ∈ Set.Icc a b, g'' u ≤ 0)) →
        (∀ u ∈ Set.Icc a b, lam ≤ |g' u|) →
        ‖∫ u in a..b, e (g u)‖ ≤ 1 / (Real.pi * lam)) ∧
      (∀ (M M' : ℤ), M ≤ M' → ∀ (θ : ℝ), 0 ≤ θ → θ < 1 → ∀ (f f' f'' : ℝ → ℝ),
        (∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), HasDerivAt f (f' u) u) →
        (∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), HasDerivAt f' (f'' u) u) →
        ContinuousOn f'' (Set.Icc (M : ℝ) (M' : ℝ)) →
        ((∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), 0 ≤ f'' u) ∨
          (∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), f'' u ≤ 0)) →
        (∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), |f' u| ≤ θ) →
        ∀ k : ℕ, 1 ≤ k →
          ‖∫ u in (M : ℝ)..(M' : ℝ), e (f u + (k : ℝ) * u)‖ ≤
            1 / (Real.pi * ((k : ℝ) - θ)) ∧
          ‖∫ u in (M : ℝ)..(M' : ℝ), e (f u - (k : ℝ) * u)‖ ≤
            1 / (Real.pi * ((k : ℝ) - θ)) ∧
          ‖(∫ u in (M : ℝ)..(M' : ℝ), e (f u + (k : ℝ) * u)) +
            ∫ u in (M : ℝ)..(M' : ℝ), e (f u - (k : ℝ) * u)‖ ≤
            4 * θ / (Real.pi * ((k : ℝ) - θ) ^ 2))) ∧
    -- Part 4: Full Titchmarsh Lemma 4.8 uniform O(1) bound in the Kuzmin–Landau range
    (∀ (M M' : ℤ), M ≤ M' → ∀ (θ : ℝ), 0 ≤ θ → θ < 1 → ∀ (f f' f'' : ℝ → ℝ),
      (∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), HasDerivAt f (f' u) u) →
      (∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), HasDerivAt f' (f'' u) u) →
      ContinuousOn f'' (Set.Icc (M : ℝ) (M' : ℝ)) →
      ((∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), 0 ≤ f'' u) ∨
        (∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), f'' u ≤ 0)) →
      (∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), |f' u| ≤ θ) →
      ‖(∑ m ∈ Finset.Ioc M M', e (f m)) - ∫ u in (M : ℝ)..(M' : ℝ), e (f u)‖ ≤
        1 + (4 * θ / Real.pi) * (1 / (1 - θ) ^ 2 + Real.pi ^ 2 / 6)) ∧
    -- Part 5: Sharpness and explicit linear-phase exact identities
    ((∀ (M M' : ℤ), M ≤ M' → ∀ α : ℝ, α ≠ 0 → |α| ≤ 1 / 2 →
        ∑ m ∈ Finset.Ioc M M', e (α * (m : ℝ)) =
          e (α * ((M : ℝ) + 1)) * (e (α * ((M' : ℝ) - (M : ℝ))) - 1) / (e α - 1) ∧
        (∫ u in (M : ℝ)..(M' : ℝ), e (α * u) =
          (e (α * (M' : ℝ)) - e (α * (M : ℝ))) / (2 * Real.pi * Complex.I * (α : ℂ))) ∧
        ‖(∑ m ∈ Finset.Ioc M M', e (α * (m : ℝ))) - ∫ u in (M : ℝ)..(M' : ℝ), e (α * u)‖ ≤
          1 + (2 / Real.pi) * (4 + Real.pi ^ 2 / 6) ∧
        1 + Real.pi * ∫ _u in (M : ℝ)..(M' : ℝ), |α| =
          1 + Real.pi * |α| * ((M' : ℝ) - (M : ℝ)) ∧
        ∀ B : ℝ, ∃ M'' : ℤ, M ≤ M'' ∧ B < 1 + Real.pi * |α| * ((M'' : ℝ) - (M : ℝ))) ∧
      (∀ (M M' : ℤ), M ≤ M' →
        ∑ m ∈ Finset.Ioc M M', e (1 * (m : ℝ)) = ((M' - M : ℤ) : ℂ) ∧
        (∫ u in (M : ℝ)..(M' : ℝ), e (1 * u) = 0) ∧
        ‖(∑ m ∈ Finset.Ioc M M', e (1 * (m : ℝ))) - ∫ u in (M : ℝ)..(M' : ℝ), e (1 * u)‖ =
          ((M' - M : ℤ) : ℝ))) := by
  sorry

end OMA.S_mo_437721
