import Mathlib

/-!
# Fourier coefficients of the uniform Cantor measure

Source: https://mathoverflow.net/questions/328019
Question by MathOverflow user (MO 328019; CC BY-SA 4.0).

For `0 < θ < 1 / 2` with `1 / θ = d` an integer (`d ≥ 3`), the Fourier-Stieltjes
transform of the uniform Cantor measure `μ_θ` is (up to scaling and constant
multiple) `cantorFourier d n = ∏_{k ≥ 1} cos (π * n / d ^ k)`.

MathOverflow 328019 asks:
1. To characterize or approximate `A_ε := {n ∈ ℤ : |μ̂_θ(n)| > ε}` for `0 < ε < 1`.
2. What the maximal set `B` is such that `liminf_{n ∈ ℤ \ B, n → ∞} μ̂_θ(n) > 0`.

The MathOverflow answer applies Wiener's theorem to the atomless measure `μ_θ`
to obtain zero natural density for `A_ε` and for `ℤ \ B`. In addition to zero
natural density, `main` establishes an explicit base-`d` digit characterization
and approximation of `A_ε` via `badPosCount` (positions with digits outside
`{0, d - 1}` or digit transitions) and `transCount` (transitions among `{0, d - 1}`
digits), together with the density-zero and non-maximality properties for `B`.

Translation choices:
* The infinite product `∏_{k=1}^∞ cos (π n / d^k)` is `∏' k : ℕ, Real.cos (Real.pi * n / d^(k+1))`.
* `A_ε` is `largeFourierSet d ε := {n : ℤ | ε < |cantorFourier d n|}`.
* Natural density zero on `ℤ` is `|(S ∩ [-N, N])| / (2N + 1) → 0` as `N → ∞`.
* `PosLiminfOn d S` expresses `liminf_{n ∈ S, |n| → ∞} |cantorFourier d n| > 0`, i.e.,
  `∃ c > 0, ∃ N, ∀ n ∈ S, N ≤ |n| → c ≤ |cantorFourier d n|`.
* For Question 2, we prove both that `ℤ \ B` has zero natural density for any such `B`,
  and that neither a minimal `B` (maximal `ℤ \ B`, even up to finite sets) nor a
  maximal `B` with infinite complement exists.
-/

namespace OMA.S_mo_328019

/-- The Fourier-Stieltjes transform `∏_{k ≥ 1} cos (π * n / d ^ k)` of the
uniform Cantor measure with dissection ratio `1 / d`. -/
noncomputable def cantorFourier (d : ℕ) (n : ℤ) : ℝ :=
  ∏' k : ℕ, Real.cos (Real.pi * (n : ℝ) / (d : ℝ) ^ (k + 1))

/-- The tail cosine product `∏_{ℓ ≥ 1} cos (π / d ^ ℓ)`. -/
noncomputable def tailCosProd (d : ℕ) : ℝ :=
  ∏' ℓ : ℕ, Real.cos (Real.pi / (d : ℝ) ^ (ℓ + 1))

/-- The level set `A_ε = {n ∈ ℤ : |μ̂_{1/d}(n)| > ε}`. -/
def largeFourierSet (d : ℕ) (ε : ℝ) : Set ℤ :=
  {n : ℤ | ε < |cantorFourier d n|}

/-- The `j`-th base-`d` digit of `m : ℕ`. -/
def digit (d m j : ℕ) : ℕ := (m / d ^ j) % d

/-- Count of indices `j ≤ m` where the base-`d` digit of `m` is not in `{0, d - 1}`
or differs from the previous digit (`j > 0`). -/
def badPosCount (d m : ℕ) : ℕ :=
  ((Finset.range (m + 1)).filter fun j =>
    (digit d m j ≠ 0 ∧ digit d m j ≠ d - 1) ∨
      (0 < j ∧ digit d m j ≠ digit d m (j - 1))).card

/-- Predicate that all base-`d` digits of `m` lie in `{0, d - 1}`. -/
def onlyExtremalDigits (d m : ℕ) : Prop :=
  ∀ j : ℕ, digit d m j = 0 ∨ digit d m j = d - 1

/-- Count of base-`d` digit transitions `digit d m j ≠ digit d m (j - 1)` for `1 ≤ j ≤ m`. -/
def transCount (d m : ℕ) : ℕ :=
  ((Finset.range (m + 1)).filter fun j =>
    0 < j ∧ digit d m j ≠ digit d m (j - 1)).card

/-- A subset `S ⊆ ℤ` has natural density zero in `ℤ`. -/
noncomputable def hasZeroDensity (S : Set ℤ) : Prop :=
  open Classical in
  Filter.Tendsto
    (fun N : ℕ =>
      (((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n => n ∈ S)).card : ℝ) /
        (2 * (N : ℝ) + 1))
    Filter.atTop (nhds 0)

/-- `liminf_{n ∈ S, |n| → ∞} |cantorFourier d n| > 0`. -/
def PosLiminfOn (d : ℕ) (S : Set ℤ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℤ, n ∈ S → (N : ℤ) ≤ |n| → c ≤ |cantorFourier d n|

/-- Characterization of `A_ε` and `B` for `θ = 1 / d` (`d ≥ 3`):
1. The infinite product defining `cantorFourier d n` converges for every `n : ℤ`.
2. Upper bound: `|cantorFourier d n| ≤ cos (π / d^2) ^ badPosCount d |n|`, so
   `A_ε` is contained in `{n : badPosCount d |n| ≤ K}` for some `K`.
3. Lower bound: `0 < tailCosProd d`, and whenever `onlyExtremalDigits d |n|`,
   `tailCosProd d ^ (transCount d |n| + 1) ≤ |cantorFourier d n|`; for `0 < ε < tailCosProd d`,
   `A_ε` is infinite.
4. `A_ε` has natural density zero for every `0 < ε < 1`.
5. For any `B` with `PosLiminfOn d Bᶜ`, `Bᶜ` has natural density zero, no minimal `B`
   (even up to finite sets) exists, and no maximal `B` with infinite complement exists. -/
theorem main :
    ∀ d : ℕ, 3 ≤ d →
      (∀ n : ℤ, Multipliable (fun k : ℕ => Real.cos (Real.pi * (n : ℝ) / (d : ℝ) ^ (k + 1)))) ∧
      (∀ n : ℤ,
        |cantorFourier d n| ≤
          (Real.cos (Real.pi / (d : ℝ) ^ 2)) ^ badPosCount d n.natAbs) ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 →
        ∃ K : ℕ, ∀ n ∈ largeFourierSet d ε, badPosCount d n.natAbs ≤ K) ∧
      (0 < tailCosProd d ∧
        (∀ n : ℤ, onlyExtremalDigits d n.natAbs →
          (tailCosProd d) ^ (transCount d n.natAbs + 1) ≤ |cantorFourier d n|) ∧
        (∀ r : ℕ, ∀ ε : ℝ, 0 < ε → ε < (tailCosProd d) ^ (r + 1) →
          ∀ n : ℤ, onlyExtremalDigits d n.natAbs → transCount d n.natAbs ≤ r →
            n ∈ largeFourierSet d ε) ∧
        (∀ ε : ℝ, 0 < ε → ε < tailCosProd d → (largeFourierSet d ε).Infinite)) ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 → hasZeroDensity (largeFourierSet d ε)) ∧
      (∀ B : Set ℤ, PosLiminfOn d Bᶜ → hasZeroDensity Bᶜ) ∧
      (∀ B : Set ℤ, PosLiminfOn d Bᶜ →
        ∃ B' : Set ℤ, B' ⊂ B ∧ (B \ B').Infinite ∧ PosLiminfOn d (B'ᶜ)) ∧
      (∀ B : Set ℤ, Bᶜ.Infinite → PosLiminfOn d Bᶜ →
        ∃ B' : Set ℤ, B ⊂ B' ∧ B'ᶜ.Infinite ∧ PosLiminfOn d (B'ᶜ)) := by
  sorry

end OMA.S_mo_328019
