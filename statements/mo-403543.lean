import Mathlib

/-!
# Reconstructing elements of `ℚ` in `ℤ_p`

Source: https://mathoverflow.net/questions/403543
Problem by Roland Bacher on MathOverflow (CC BY-SA 4.0).

Given a base `p ≥ 2` (in particular, a prime `p`), `N : ℕ`, and the first `N + 1` base-`p`
digits `x_0, ..., x_N ∈ {0, ..., p - 1}` of a rational number `a / b` (with `b > 0`,
`gcd(|a|, b) = 1`, and `b * u ≡ a (mod p^{N+1})` where `u = ∑_{j=0}^N x_j p^j`), we formalize
the complete answer via Wang's rational reconstruction and Legendre's continued-fraction
theorem in its Extended Euclidean Algorithm (EEA) form:

1. **EEA / continued-fraction recovery under the sharp product bound `2 * |a| * b < p^{N+1}`**
   (equivalently `N * log p > log |a| + log b + log (2 / p)` for `a ≠ 0`):
   The Extended Euclidean Algorithm on `(M, u) = (p^{N+1}, ∑_{j=0}^N x_j p^j)` terminates in
   at most `2 * ⌊log₂ M⌋ + 2` steps and visits a step `k` with `r_k = |a|`, `|t_k| = b`,
   `a * t_k = b * r_k`, and `r_k / t_k = a / b`.
2. **Uniqueness and direct algorithmic reconstruction (Wang's theorem):**
   Given separate bounds `|a| ≤ A` and `1 ≤ b ≤ B` with `2 * A * B < p^{N+1}`, the rational
   `a / b` is uniquely determined by the first `N + 1` digits, and stopping the EEA at the
   first step `k ≥ 1` with `r_k ≤ A` (`wangIndex`) directly outputs `r_k / t_k = a / b`
   (`wangReconstruct`).
3. **Sharpness (non-uniqueness from the product bound alone):**
   For every base `p ≥ 2` and every real constant `C`, there exist `N`, valid base-`p` digits
   `x_0, ..., x_N`, and two distinct reduced rationals `a₁ / b₁ ≠ a₂ / b₂` (with `b₁, b₂`
   coprime to `p`) both matching `∑_{j=0}^N x_j p^j (mod p^{N+1})` and both satisfying
   `C * |aᵢ| * bᵢ < p^{N+1}`.
-/

namespace OMA.S_mo_403543

/-- The integer represented by the first `N + 1` base-`p` digits `x_0, ..., x_N`:
`∑ j : Fin (N + 1), x j * p ^ (j : ℕ)`. -/
def padicTrunc (p N : ℕ) (x : Fin (N + 1) → ℕ) : ℕ :=
  ∑ j : Fin (N + 1), x j * p ^ (j : ℕ)

/-- State of the Extended Euclidean Algorithm on `(M, u)`, holding consecutive pairs
`(rPrev, tPrev)` and `(rCurr, tCurr)` with `r_k ≡ t_k * u [ZMOD M]`. -/
structure EEAState where
  rPrev : ℕ
  rCurr : ℕ
  tPrev : ℤ
  tCurr : ℤ

/-- One step of the Extended Euclidean Algorithm: fixed once `rCurr = 0`, otherwise
replaces `(rPrev, rCurr)` with `(rCurr, rPrev % rCurr)` and `(tPrev, tCurr)` with
`(tCurr, tPrev - (rPrev / rCurr) * tCurr)`. -/
def eeaStep (s : EEAState) : EEAState :=
  if s.rCurr = 0 then s
  else
    let q : ℕ := s.rPrev / s.rCurr
    { rPrev := s.rCurr
      rCurr := s.rPrev % s.rCurr
      tPrev := s.tCurr
      tCurr := s.tPrev - (q : ℤ) * s.tCurr }

/-- The `k`-th state of the Extended Euclidean Algorithm starting from
`(r_0, t_0) = (M, 0)` and `(r_1, t_1) = (u, 1)`. -/
def eeaIter (M u : ℕ) : ℕ → EEAState
  | 0 => ⟨M, u, 0, 1⟩
  | k + 1 => eeaStep (eeaIter M u k)

/-- The `k`-th remainder `r_k` of the Extended Euclidean Algorithm on `(M, u)`,
with `r_0 = M` and `r_1 = u`. -/
def eeaR (M u : ℕ) : ℕ → ℕ
  | 0 => M
  | k + 1 => (eeaIter M u k).rCurr

/-- The `k`-th Bézout coefficient `t_k` of the Extended Euclidean Algorithm on `(M, u)`,
with `t_0 = 0` and `t_1 = 1`. -/
def eeaT (M u : ℕ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => (eeaIter M u k).tCurr

/-- Helper for finding the first index `k ≥ start` (within `fuel` steps) where
`eeaR M u k ≤ A`. -/
def eeaFirstLeAux (M u A : ℕ) : ℕ → ℕ → ℕ
  | k, 0 => k
  | k, fuel + 1 =>
    if eeaR M u k ≤ A then k
    else eeaFirstLeAux M u A (k + 1) fuel

/-- Wang's stopping index: the first step `k ≥ 1` of the Extended Euclidean Algorithm
on `(M, u)` with `eeaR M u k ≤ A`. -/
def wangIndex (M u A : ℕ) : ℕ :=
  eeaFirstLeAux M u A 1 (2 * Nat.log 2 M + 1)

/-- Wang's rational reconstruction output `r_k / t_k` at `k = wangIndex M u A`. -/
def wangReconstruct (M u A : ℕ) : ℚ :=
  let k := wangIndex M u A
  (eeaR M u k : ℚ) / (eeaT M u k : ℚ)

theorem main :
    (∀ (p N : ℕ) (x : Fin (N + 1) → ℕ) (a : ℤ) (b : ℕ),
      2 ≤ p →
      (∀ j, x j < p) →
      0 < b →
      Nat.Coprime a.natAbs b →
      (b : ℤ) * (padicTrunc p N x : ℤ) ≡ a [ZMOD (p ^ (N + 1) : ℤ)] →
      2 * a.natAbs * b < p ^ (N + 1) →
      eeaR (p ^ (N + 1)) (padicTrunc p N x) (2 * Nat.log 2 (p ^ (N + 1)) + 2) = 0 ∧
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 * Nat.log 2 (p ^ (N + 1)) + 2 ∧
        eeaR (p ^ (N + 1)) (padicTrunc p N x) k = a.natAbs ∧
        (eeaT (p ^ (N + 1)) (padicTrunc p N x) k).natAbs = b ∧
        eeaT (p ^ (N + 1)) (padicTrunc p N x) k ≠ 0 ∧
        a * eeaT (p ^ (N + 1)) (padicTrunc p N x) k =
          (b : ℤ) * (eeaR (p ^ (N + 1)) (padicTrunc p N x) k : ℤ) ∧
        (eeaR (p ^ (N + 1)) (padicTrunc p N x) k : ℚ) /
          (eeaT (p ^ (N + 1)) (padicTrunc p N x) k : ℚ) = (a : ℚ) / (b : ℚ)) ∧
    (∀ (p N A B : ℕ) (x : Fin (N + 1) → ℕ) (a : ℤ) (b : ℕ),
      2 ≤ p →
      (∀ j, x j < p) →
      2 * A * B < p ^ (N + 1) →
      0 < b →
      Nat.Coprime a.natAbs b →
      a.natAbs ≤ A →
      b ≤ B →
      (b : ℤ) * (padicTrunc p N x : ℤ) ≡ a [ZMOD (p ^ (N + 1) : ℤ)] →
      (∀ (a' : ℤ) (b' : ℕ), 0 < b' → a'.natAbs ≤ A → b' ≤ B →
        (b' : ℤ) * (padicTrunc p N x : ℤ) ≡ a' [ZMOD (p ^ (N + 1) : ℤ)] →
        a' * (b : ℤ) = a * (b' : ℤ) ∧ (a' : ℚ) / (b' : ℚ) = (a : ℚ) / (b : ℚ)) ∧
      (let M := p ^ (N + 1)
       let u := padicTrunc p N x
       let k := wangIndex M u A
       1 ≤ k ∧ k ≤ 2 * Nat.log 2 M + 2 ∧
       eeaR M u k = a.natAbs ∧
       (eeaT M u k).natAbs = b ∧
       eeaT M u k ≠ 0 ∧
       a * eeaT M u k = (b : ℤ) * (eeaR M u k : ℤ) ∧
       wangReconstruct M u A = (a : ℚ) / (b : ℚ))) ∧
    (∀ (p : ℕ) (C : ℝ), 2 ≤ p →
      ∃ (N : ℕ) (x : Fin (N + 1) → ℕ) (a₁ : ℤ) (b₁ : ℕ) (a₂ : ℤ) (b₂ : ℕ),
        (∀ j, x j < p) ∧
        0 < b₁ ∧ 0 < b₂ ∧
        Nat.Coprime b₁ p ∧ Nat.Coprime b₂ p ∧
        Nat.Coprime a₁.natAbs b₁ ∧ Nat.Coprime a₂.natAbs b₂ ∧
        (b₁ : ℤ) * (padicTrunc p N x : ℤ) ≡ a₁ [ZMOD (p ^ (N + 1) : ℤ)] ∧
        (b₂ : ℤ) * (padicTrunc p N x : ℤ) ≡ a₂ [ZMOD (p ^ (N + 1) : ℤ)] ∧
        C * (a₁.natAbs : ℝ) * (b₁ : ℝ) < (p ^ (N + 1) : ℝ) ∧
        C * (a₂.natAbs : ℝ) * (b₂ : ℝ) < (p ^ (N + 1) : ℝ) ∧
        (a₁ : ℚ) / (b₁ : ℚ) ≠ (a₂ : ℚ) / (b₂ : ℚ)) := by
  sorry

end OMA.S_mo_403543
