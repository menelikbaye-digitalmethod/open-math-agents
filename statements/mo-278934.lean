import Mathlib

/-! # Different term's contribution in zonal polynomial
Source: https://mathoverflow.net/questions/278934

We use the two premises in the question: a nonnegative monomial expansion with
coefficients independent of dimension, and the stated identity evaluation.
The bound uses only evaluations, not any unknown monomial coefficients.
-/
namespace OMA.S_mo_278934

/-- Monomial symmetric function at `d` ones: choose its support and then
permute the multiset of positive exponents on that support. -/
def mon {k : ℕ} (p : Nat.Partition k) (d : ℕ) : ℝ :=
  (d.choose p.parts.card : ℝ) * (Nat.multinomial p.parts.toFinset p.parts.count : ℝ)

/-- The given `2^k (d/2)_κ` in integral Jack normalization: factor
`d-i+2*j` for the cell in zero-based row `i` and column `j`. -/
def zonalAt {k : ℕ} (κ : Nat.Partition k) (d : ℕ) : ℝ :=
  ((κ.parts.sort (· ≥ ·)).zipIdx.map fun ri =>
    ∏ j ∈ Finset.range ri.1, ((d : ℝ) - ri.2 + 2*j)).prod

/-- Absolute contribution of all monomial partitions with first part ≥ n. -/
def tail {k : ℕ} (c : Nat.Partition k → ℝ) (m n : ℕ) : ℝ :=
  ∑ p : Nat.Partition k, if n ≤ p.parts.toFinset.sup id then c p * mon p m else 0

/-- A coefficient-free upper bound valid in every dimension `m ≥ k`.
For fixed degree `k`, the total is monic of degree `k` in `m`, whereas
the upper bound has degree at most `k+1-n` for `1 ≤ n ≤ k`. -/
theorem main : ∀ (k : ℕ) (κ : Nat.Partition k) (c : Nat.Partition k → ℝ),
  (∀ p, 0 ≤ c p) → (∀ d : ℕ, k ≤ d → ∑ p, c p * mon p d = zonalAt κ d) →
  ∀ m n : ℕ, k ≤ m → 1 ≤ n → n ≤ k →
    tail c m n ≤ (m : ℝ) ^ (k+1-n) * zonalAt κ k := by sorry

end OMA.S_mo_278934
