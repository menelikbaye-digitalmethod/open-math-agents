import Mathlib

/-!
# MathOverflow 166080: Is $\text{Bow}(X,T)$ a Banach Space?

Source: https://mathoverflow.net/questions/166080
Credit: @YevhenDiachenko0

`X = {0,1}^ℕ` (as `ℕ → Bool`, product topology, indices from 0), `T` the left shift,
`d(x,y) = 2^{-N}` with `N` the first index where `x` and `y` differ (`d(x,x) = 0`),
`S_n f = ∑_{j<n} f ∘ T^j`, and `close n x y` says `d_n(x,y) = max_{j<n} d(T^j x, T^j y) ≤ 1/2`.
`Bow` is the set of continuous `f : X → ℝ` whose variation
`var f = sup_n sup_{d_n(x,y) ≤ 1/2} |S_n f(x) - S_n f(y)|` is finite, and
`bowNorm f = 2‖f‖_∞ + var f`. Suprema are taken in `[0,∞]` (`‖r‖ₑ` is `|r|` as an extended
real), so no junk values occur; the `n = 0` term of `var` is `|0 - 0| = 0`, so the supremum over
`n ≥ 0` equals the one over `n ≥ 1` used in the question's norm.
The theorem says `(Bow, bowNorm)` is a Banach space: `Bow` is a linear subspace, `bowNorm` is a
finite norm on it (triangle inequality, homogeneity, definiteness), and every `bowNorm`-Cauchy
sequence in `Bow` converges in `bowNorm` to an element of `Bow`.
-/

namespace OMA.S_mo_166080

open scoped ENNReal

/-- The sequence space `{0,1}^ℕ`. -/
abbrev X : Type := ℕ → Bool

/-- The left shift. -/
def T (x : X) : X := fun i => x (i + 1)

open Classical in
/-- `d(x,y) = 2^{-N}`, `N` the first index where `x` and `y` differ; `d(x,x) = 0`. -/
noncomputable def d (x y : X) : ℝ :=
  if x = y then 0 else (1 / 2 : ℝ) ^ sInf {i : ℕ | x i ≠ y i}

/-- `d_n(x,y) = max_{j<n} d(T^j x, T^j y) ≤ 1/2`. -/
def close (n : ℕ) (x y : X) : Prop := ∀ j < n, d (T^[j] x) (T^[j] y) ≤ 1 / 2

/-- Birkhoff sum `S_n f = ∑_{j<n} f ∘ T^j`. -/
def S (n : ℕ) (f : X → ℝ) (x : X) : ℝ := ∑ j ∈ Finset.range n, f (T^[j] x)

/-- The sup norm `‖f‖_∞`, as an extended real. -/
noncomputable def supE (f : X → ℝ) : ℝ≥0∞ := ⨆ x : X, ‖f x‖ₑ

/-- `sup_n sup_{d_n(x,y) ≤ 1/2} |S_n f(x) - S_n f(y)|`, as an extended real. -/
noncomputable def var (f : X → ℝ) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (x : X) (y : X) (_ : close n x y), ‖S n f x - S n f y‖ₑ

/-- The space `Bow(X,T)`. -/
def Bow : Set (X → ℝ) := {f | Continuous f ∧ var f < ⊤}

/-- The norm `|f|_Bow = 2‖f‖_∞ + sup_n sup_{d_n(x,y) ≤ 1/2} |S_n f(x) - S_n f(y)|`. -/
noncomputable def bowNorm (f : X → ℝ) : ℝ≥0∞ := 2 * supE f + var f

theorem main :
    ((0 : X → ℝ) ∈ Bow ∧ (∀ f ∈ Bow, ∀ g ∈ Bow, f + g ∈ Bow) ∧
      (∀ c : ℝ, ∀ f ∈ Bow, c • f ∈ Bow)) ∧
    ((∀ f ∈ Bow, bowNorm f < ⊤) ∧
      (∀ f g : X → ℝ, bowNorm (f + g) ≤ bowNorm f + bowNorm g) ∧
      (∀ (c : ℝ) (f : X → ℝ), bowNorm (c • f) = ‖c‖ₑ * bowNorm f) ∧
      (∀ f : X → ℝ, bowNorm f = 0 → f = 0)) ∧
    (∀ u : ℕ → X → ℝ, (∀ k, u k ∈ Bow) →
      (∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K, ∀ m ≥ K,
        bowNorm (u k - u m) < ENNReal.ofReal ε) →
      ∃ f ∈ Bow, ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K,
        bowNorm (u k - f) < ENNReal.ofReal ε) := by
  sorry

end OMA.S_mo_166080
