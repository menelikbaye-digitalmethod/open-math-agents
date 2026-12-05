import Mathlib

/-!
# A conjectural inequality for visible points in lattice parallelograms

Source: https://arxiv.org/abs/1909.01306 (Gabriel Khan, Mizan R. Khan, Joydip Saha, Peng Zhao),
abstract, Section 1, Theorem 2 and Proposition 3.

Abstract of the source (excerpt): Let `a, n ∈ ℤ⁺`, with `a < n` and `gcd(a, n) = 1`. Let
`P_{a,n}` denote the lattice parallelogram spanned by `(1, 0)` and `(a, n)`, that is,
`P_{a,n} = {t₁ (1, 0) + t₂ (a, n) : 0 ≤ t₁, t₂ ≤ 1}`, and let
`V(a, n) = # of visible lattice points in the interior of P_{a,n}`.
In this paper we prove some elementary (and straightforward) results for `V(a, n)`. [...]

Definitions of the source: a lattice point `(u₁, u₂) ∈ ℤ²` is visible (from the origin) if
`gcd(u₁, u₂) = 1`. The interior of `P_{a,n}` is `{t₁ (1, 0) + t₂ (a, n) : 0 < t₁, t₂ < 1}`.

Formalization notes:
* `main` collects the proved results of the source on `V(a, n)` for `1 ≤ a < n` with
  `gcd(a, n) = 1`:
  - Theorem 2 (in the normal form `P = P_{a,n}`): `V(a, n) = n - 1` if and only if `a = 1`,
    and `V(a, n) = 1` if and only if `a = n - 1`;
  - Proposition 3: if `b` is the inverse of `a` modulo `n` (`1 ≤ b < n`, `a b ≡ 1 (mod n)`),
    then `V(a, n) = V(b, n)`.
* `gcd` on `ℤ` is `Int.gcd`, so `(u₁, u₂)` is visible when `Int.gcd u₁ u₂ = 1`.
* The reduction of an arbitrary clean parallelogram to some `P_{a,n}` in Theorem 2, the later
  explicit values of Theorem 7, the formula of Theorem 8 and the conjecture
  `0.5 < V(a, n) / n < 0.75` of the abstract are not asserted here.
-/

namespace OMA.S_arxiv_1909_01306

/-- The lattice points in the interior of `P_{a,n}`: the points `t₁ (1, 0) + t₂ (a, n)` of `ℤ²`
with `0 < t₁ < 1` and `0 < t₂ < 1`. -/
def interiorPoints (a n : ℕ) : Set (ℤ × ℤ) :=
  {p | ∃ t₁ t₂ : ℝ, 0 < t₁ ∧ t₁ < 1 ∧ 0 < t₂ ∧ t₂ < 1 ∧
    (p.1 : ℝ) = t₁ * 1 + t₂ * a ∧ (p.2 : ℝ) = t₁ * 0 + t₂ * n}

/-- `V(a, n)`: the number of visible lattice points in the interior of `P_{a,n}`. -/
noncomputable def V (a n : ℕ) : ℕ :=
  {p : ℤ × ℤ | p ∈ interiorPoints a n ∧ Int.gcd p.1 p.2 = 1}.ncard

theorem main : ∀ a n : ℕ, 1 ≤ a → a < n → Nat.Coprime a n →
    (V a n = n - 1 ↔ a = 1) ∧ (V a n = 1 ↔ a = n - 1) ∧
    (∀ b : ℕ, 1 ≤ b → b < n → a * b ≡ 1 [MOD n] → V a n = V b n) := by
  sorry

end OMA.S_arxiv_1909_01306
