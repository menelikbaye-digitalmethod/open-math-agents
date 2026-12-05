import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Exact Power Type of the Modulus of Convexity of Mixed-Norm `ℓ_{p₁, p₂}` Spaces

Source: https://mathoverflow.net/questions/201816
Credit: Cristóbal Guzmán

For `m, n ≥ 1` and `1 ≤ p₁, p₂ < ∞`, endow `ℝ^{m × n}` with the mixed norm
`‖X‖_{p₁, p₂} = (∑_j (∑_i |X_{i,j}|^{p₁})^{p₂ / p₁})^{1 / p₂}`.
The modulus of convexity is (with the standard midpoint `(X + Y) / 2`, correcting the typo
`(x - y) / 2` in the MathOverflow post):
`δ_{m,n,p₁,p₂}(ε) = inf { 1 - ‖(X + Y) / 2‖_{p₁, p₂} : ‖X‖ = 1, ‖Y‖ = 1, ‖X - Y‖ ≥ ε }`.

## What is stated

For ALL `1 < p₁, p₂ < ∞`, the exact power type of `δ_{m,n,p₁,p₂}` is `q = max 2 (max p₁ p₂)`:
1. **Uniform `q`-convexity inequality**: There exists `c > 0` (independent of `m, n`) such that
   `‖(X + Y) / 2‖_{p₁,p₂}^q + c ‖(X - Y) / 2‖_{p₁,p₂}^q ≤ (‖X‖_{p₁,p₂}^q + ‖Y‖_{p₁,p₂}^q) / 2`
   for all `m, n : ℕ` and `X, Y : Fin m → Fin n → ℝ`.
2. **Modulus of convexity lower bound**: There exists `C > 0` (independent of `m, n`) such that
   `C * ε ^ q ≤ δ_{m,n,p₁,p₂}(ε)` for all `m, n ≥ 1` and `ε ∈ [0, 2]`.
3. **Sharpness of `q = max 2 (max p₁ p₂)`**: For `m ≥ 2, n ≥ 2`, `δ(ε) ≤ (ε / 2) ^ p₁`,
   `δ(ε) ≤ (ε / 2) ^ p₂`, `δ(ε) ≤ C₂ * ε ^ 2` (for `0 < ε ≤ 1 / 2`), and no exponent `r < q`
   can serve as a power type (`∀ r < q, ∀ c > 0, ∃ ε ∈ (0, 2], δ(ε) < c * ε ^ r`).
4. **Boundary failure of uniform convexity**: When `p₁ = 1` (`m ≥ 2, n ≥ 1, p₂ ≥ 1`) or `p₂ = 1`
   (`m ≥ 1, n ≥ 2, p₁ ≥ 1`), `δ_{m,n,p₁,p₂}(ε) = 0` for all `ε ∈ (0, 2]`.
-/

namespace OMA.S_mo_201816

/-- Finite-dimensional `ℓ_p` norm on `Fin m → ℝ`. -/
noncomputable def lpNorm {m : ℕ} (p : ℝ) (u : Fin m → ℝ) : ℝ :=
  (∑ i : Fin m, |u i| ^ p) ^ (1 / p)

/-- Mixed `ℓ_{p₁, p₂}` norm on `m × n` real matrices `Fin m → Fin n → ℝ`:
inner `ℓ_{p₁}` norm over rows (`Fin m`), outer `ℓ_{p₂}` norm over columns (`Fin n`). -/
noncomputable def mixedNorm {m n : ℕ} (p₁ p₂ : ℝ) (X : Fin m → Fin n → ℝ) : ℝ :=
  (∑ j : Fin n, (lpNorm p₁ (fun i => X i j)) ^ p₂) ^ (1 / p₂)

/-- Modulus of convexity of the mixed-norm space `(ℝ^{m × n}, ‖·‖_{p₁, p₂})`. -/
noncomputable def modulusOfConvexity (m n : ℕ) (p₁ p₂ ε : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ X Y : Fin m → Fin n → ℝ,
    mixedNorm p₁ p₂ X = 1 ∧ mixedNorm p₁ p₂ Y = 1 ∧
    ε ≤ mixedNorm p₁ p₂ (fun i j => X i j - Y i j) ∧
    r = 1 - mixedNorm p₁ p₂ (fun i j => (X i j + Y i j) / 2)}

/-- **MathOverflow #201816**: Exact power type `q = max 2 (max p₁ p₂)` of the modulus of
convexity of mixed-norm spaces `ℓ_{p₁, p₂}` across all `1 < p₁, p₂ < ∞`, sharpness of `q`,
and boundary failure of uniform convexity when `p₁ = 1` or `p₂ = 1`. -/
theorem main :
    (∀ p₁ p₂ : ℝ, 1 < p₁ → 1 < p₂ →
      let q := max 2 (max p₁ p₂)
      ∃ c : ℝ, 0 < c ∧ ∀ (m n : ℕ) (X Y : Fin m → Fin n → ℝ),
        mixedNorm p₁ p₂ (fun i j => (X i j + Y i j) / 2) ^ q +
          c * mixedNorm p₁ p₂ (fun i j => (X i j - Y i j) / 2) ^ q ≤
          (mixedNorm p₁ p₂ X ^ q + mixedNorm p₁ p₂ Y ^ q) / 2) ∧
    (∀ p₁ p₂ : ℝ, 1 < p₁ → 1 < p₂ →
      let q := max 2 (max p₁ p₂)
      ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ), 1 ≤ m → 1 ≤ n →
        ∀ ε : ℝ, 0 ≤ ε → ε ≤ 2 → C * ε ^ q ≤ modulusOfConvexity m n p₁ p₂ ε) ∧
    (∀ (m n : ℕ), 2 ≤ m → 2 ≤ n → ∀ p₁ p₂ : ℝ, 1 < p₁ → 1 < p₂ →
      let q := max 2 (max p₁ p₂)
      (∀ ε : ℝ, 0 ≤ ε → ε ≤ 2 →
        modulusOfConvexity m n p₁ p₂ ε ≤ (ε / 2) ^ p₁ ∧
        modulusOfConvexity m n p₁ p₂ ε ≤ (ε / 2) ^ p₂) ∧
      (∃ C₂ : ℝ, 0 < C₂ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        modulusOfConvexity m n p₁ p₂ ε ≤ C₂ * ε ^ 2) ∧
      (∀ r : ℝ, r < q → ∀ c : ℝ, 0 < c →
        ∃ ε : ℝ, 0 < ε ∧ ε ≤ 2 ∧ modulusOfConvexity m n p₁ p₂ ε < c * ε ^ r)) ∧
    (∀ (m n : ℕ), 2 ≤ m → 1 ≤ n → ∀ p₂ : ℝ, 1 ≤ p₂ →
      ∀ ε : ℝ, 0 < ε → ε ≤ 2 → modulusOfConvexity m n 1 p₂ ε = 0) ∧
    (∀ (m n : ℕ), 1 ≤ m → 2 ≤ n → ∀ p₁ : ℝ, 1 ≤ p₁ →
      ∀ ε : ℝ, 0 < ε → ε ≤ 2 → modulusOfConvexity m n p₁ 1 ε = 0) := by
  sorry

end OMA.S_mo_201816
