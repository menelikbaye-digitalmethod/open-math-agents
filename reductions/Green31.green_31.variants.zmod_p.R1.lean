import FormalConjectures.GreensOpenProblems.«31»

/-!
# Green Problem 31 (`ℤ/pℤ` variant): an integer core without the error function

The target asks for Sidon sets `S p ⊆ ℤ/pℤ` (`p` prime) with `|S p| = (1 + o(1)) √p`, where the
error `o` is a function with `o =o[atTop] 1`. `H2` is the integer core with no error function:
Sidon sets `S p` such that for every `k ≥ 1`, for all large primes `p`, `k · | |S p|² - p | ≤ p`.
`H1` is the bridge: define `o(n) = |S n|/√n - 1` at primes and `0` elsewhere; the identity
`|S p| = (1 + o p)√p` is then exact, and with `x = |S p|/√p`,
`|x - 1| ≤ |x - 1|(x + 1) = | |S p|² - p | / p ≤ 1/k`, so `o → 0`.
-/

-- Credit: @dogaozden

namespace OMA.R_Green31_green_31_variants_zmod_p_R1

open Filter

/-- Bridge: Sidon sets with `k | |S p|² - p | ≤ p` eventually give the `(1 + o(1))√p` form. -/
def H1 : Prop :=
  (∃ S : (n : ℕ) → Finset (ZMod n),
      (∀ p, p.Prime → IsSidon (S p : Set (ZMod p))) ∧
      ∀ k : ℕ, 0 < k → ∃ P : ℕ, ∀ p, p.Prime → P ≤ p →
        (k : ℤ) * |((S p).card : ℤ) ^ 2 - (p : ℤ)| ≤ (p : ℤ)) →
    ∃ S : (n : ℕ) → Finset (ZMod n),
    ∃ o : ℕ → ℝ,
      (o =o[atTop] fun _ : ℕ ↦ (1 : ℝ)) ∧
      (∀ p, p.Prime → IsSidon (S p : Set (ZMod p))) ∧
      (∀ p, p.Prime → ((S p).card : ℝ) = (1 + o p) * Real.sqrt (p : ℝ))

/-- Integer core: Sidon sets in `ℤ/pℤ` with `k | |S p|² - p | ≤ p` for all large primes. -/
def H2 : Prop :=
  ∃ S : (n : ℕ) → Finset (ZMod n),
    (∀ p, p.Prime → IsSidon (S p : Set (ZMod p))) ∧
    ∀ k : ℕ, 0 < k → ∃ P : ℕ, ∀ p, p.Prime → P ≤ p →
      (k : ℤ) * |((S p).card : ℤ) ^ 2 - (p : ℤ)| ≤ (p : ℤ)

theorem main : H1 → H2 → type_of% @Green31.green_31.variants.zmod_p :=
  fun h1 h2 => h1 h2

end OMA.R_Green31_green_31_variants_zmod_p_R1
