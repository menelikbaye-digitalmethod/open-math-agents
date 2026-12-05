import FormalConjectures.OEIS.«38771»

/-!
# OEIS A038771 (conjecture 1): an integer core for `liminf = 1` and `limsup = 2`

With `p = p_n` the `n`-th prime (`Nat.nth Nat.Prime n`) and `s(n) = a(n) / p²`, the target says
`liminf s = 1` and `limsup s = 2`. `H2` is the integer core, for every natural `k ≥ 1`:
eventually `k p² ≤ (k+1) a(n)` and `k a(n) ≤ (2k+1) p²`; infinitely often `k a(n) ≤ (k+1) p²`;
infinitely often `(2k+1) p² ≤ (k+1) a(n)`. `H1` is the bridge: these give
`k/(k+1) ≤ liminf s ≤ (k+1)/k` and `(2k+1)/(k+1) ≤ limsup s ≤ (2k+1)/k` for all `k`
(boundedness from `0 ≤ s ≤ 3` eventually), and letting `k → ∞` gives the two limits.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA38771_conjecture1_R2

open Filter Topology

/-- Bridge: the four integer bound families give `liminf s = 1` and `limsup s = 2`. -/
def H1 : Prop :=
  ((∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ n ≥ N,
      k * Nat.nth Nat.Prime n ^ 2 ≤ (k + 1) * OeisA38771.a n ∧
      k * OeisA38771.a n ≤ (2 * k + 1) * Nat.nth Nat.Prime n ^ 2) ∧
    (∀ k : ℕ, 0 < k → ∀ N : ℕ, ∃ n ≥ N,
      k * OeisA38771.a n ≤ (k + 1) * Nat.nth Nat.Prime n ^ 2) ∧
    (∀ k : ℕ, 0 < k → ∀ N : ℕ, ∃ n ≥ N,
      (2 * k + 1) * Nat.nth Nat.Prime n ^ 2 ≤ (k + 1) * OeisA38771.a n)) →
    let p_next_sq (n : ℕ) : ℝ := ((Nat.nth Nat.Prime n : ℝ)) ^ 2
    let seq (n : ℕ) : ℝ := (OeisA38771.a n : ℝ) / p_next_sq n
    (liminf seq atTop = 1) ∧ (limsup seq atTop = 2)

/-- Integer core: eventual two-sided bounds and the two frequent bounds, for every `k ≥ 1`. -/
def H2 : Prop :=
  (∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ n ≥ N,
      k * Nat.nth Nat.Prime n ^ 2 ≤ (k + 1) * OeisA38771.a n ∧
      k * OeisA38771.a n ≤ (2 * k + 1) * Nat.nth Nat.Prime n ^ 2) ∧
    (∀ k : ℕ, 0 < k → ∀ N : ℕ, ∃ n ≥ N,
      k * OeisA38771.a n ≤ (k + 1) * Nat.nth Nat.Prime n ^ 2) ∧
    (∀ k : ℕ, 0 < k → ∀ N : ℕ, ∃ n ≥ N,
      (2 * k + 1) * Nat.nth Nat.Prime n ^ 2 ≤ (k + 1) * OeisA38771.a n)

theorem main : H1 → H2 → type_of% @OeisA38771.conjecture1 :=
  fun h1 h2 => h1 h2

end OMA.R_OeisA38771_conjecture1_R2
