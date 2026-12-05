import FormalConjectures.GreensOpenProblems.«33»

/-!
# Green Problem 33: an integer core for `|A| / √q → √2` along additive bases of `ℤ/qℤ`

The target asks, for every `ε > 0`, for infinitely many `q` with a basis `A + A = ℤ/qℤ` and
`| |A|/√q - √2 | < ε`. `H2` is the integer core: for every `k ≥ 1` there are arbitrarily large
`q` with such a basis satisfying `k · | |A|² - 2q | ≤ q`. `H1` is the bridge: with `x = |A|/√q`,
`|x - √2| ≤ |x - √2| (x + √2) = |x² - 2| = | |A|² - 2q | / q ≤ 1/k`, and `k` is chosen with
`1/k < ε`.
-/

-- Credit: @dogaozden

namespace OMA.R_Green33_green_33_R1

open Filter
open scoped Pointwise

/-- Bridge: the integer near-equality `k | |A|² - 2q | ≤ q` gives the real approximation. -/
def H1 : Prop :=
  (∀ k : ℕ, 0 < k → ∀ Q : ℕ, ∃ q : ℕ+, Q ≤ (q : ℕ) ∧ ∃ A : Finset (ZMod q),
      A + A = Finset.univ ∧ (k : ℤ) * |(A.card : ℤ) ^ 2 - 2 * ((q : ℕ) : ℤ)| ≤ ((q : ℕ) : ℤ)) →
    ∀ ε : ℝ, 0 < ε →
      ∃ᶠ q : ℕ+ in atTop,
        ∃ A : Finset (ZMod q),
          A + A = Finset.univ ∧
          |((A.card : ℝ) / Real.sqrt q - Real.sqrt 2)| < ε

/-- Integer core: arbitrarily large `q` admit a basis `A + A = ℤ/qℤ` with `k | |A|² - 2q | ≤ q`. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∀ Q : ℕ, ∃ q : ℕ+, Q ≤ (q : ℕ) ∧ ∃ A : Finset (ZMod q),
    A + A = Finset.univ ∧ (k : ℤ) * |(A.card : ℤ) ^ 2 - 2 * ((q : ℕ) : ℤ)| ≤ ((q : ℕ) : ℤ)

theorem main : H1 → H2 → type_of% @Green33.green_33 :=
  fun h1 h2 => h1 h2

end OMA.R_Green33_green_33_R1
