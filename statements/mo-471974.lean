import Mathlib

/-!
# Random pseudo-walk with disappearing values

Source: https://mathoverflow.net/questions/471974

A pool holds a non-negative integer number of objects `N_t` in discrete time `t : ℕ`, starting
from `N_0 = 0`. Between time `t` and time `t + 1`, three steps occur in order, governed by
parameters `δ ∈ (0, 1]` and `lam > 0`:

1. Unless the pool is empty (`N_t = 0`), one object is removed, leaving `N_t - 1` objects.
2. Each of the remaining `N_t - 1` objects independently disappears with probability `δ`
   (survives with probability `1 - δ`), leaving `M_t ~ Bin(N_t - 1, 1 - δ)` objects
   (with `M_t = 0` when `N_t = 0` or `N_t = 1`).
3. An independent batch `ξ_t ~ Poisson(lam)` of new objects is added, giving `N_{t+1} = M_t + ξ_t`.

The question asks for the stationary distribution `N_∞` (the large-`t` limit of `N_t`), its
expectation `E[N_∞]` as a function of `lam` and `δ`, and whether `N_∞` necessarily diverges to
`+∞` when `lam > 1` as it does without disappearances (`δ = 0`).

Here `main` establishes for all `δ ∈ (0, 1]` and `lam > 0`:
- the exact one-step probability generating function (PGF) recursion for any distribution `p`;
- the exact one-step expectation recursion `E[N_{t+1}] = (1 - δ) (E[N_t] - P(N_t > 0)) + lam`
  and `W₁`-contraction with rate `1 - δ`;
- the uniform finite-time bound `E[N_t] ≤ (lam / δ) (1 - (1 - δ)^t) ≤ lam / δ` from `N_0 = 0`,
  showing that the process never diverges even when `lam > 1`;
- existence and uniqueness of the stationary probability distribution `π`, geometric convergence
  of `N_t` to `π` in `W₁`, total variation (`ℓ¹`), pointwise probabilities, and expectation, the
  exact stationary PGF functional equation, and the exact stationary expectation formula
  `E[π] = (lam - (1 - δ) (1 - π 0)) / δ` with bounds `(lam - (1 - δ)) / δ ≤ E[π] ≤ lam / δ`.
-/

namespace OMA.S_mo_471974

/-- The Poisson(`lam`) probability mass function on `ℕ`. -/
noncomputable def poissonPMF (lam : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-lam) * lam ^ k / (k.factorial : ℝ)

/-- The Binomial(`m`, `q`) probability mass function on `ℕ`. -/
def binomPMF (m : ℕ) (q : ℝ) (j : ℕ) : ℝ :=
  if j ≤ m then (m.choose j : ℝ) * q ^ j * (1 - q) ^ (m - j) else 0

/-- One-step transition kernel `kernel δ lam n k = P(N_{t+1} = k | N_t = n)`:
note that in `ℕ`, `0 - 1 = 0` and `1 - 1 = 0`, so both `n = 0` (empty pool) and `n = 1`
(one object removed, leaving zero) give `M = 0` and transition distribution `Poisson(lam)`. -/
noncomputable def kernel (δ lam : ℝ) (n k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), binomPMF (n - 1) (1 - δ) j * poissonPMF lam (k - j)

/-- A probability distribution on `ℕ`. -/
def IsProbDist (p : ℕ → ℝ) : Prop :=
  (∀ n : ℕ, 0 ≤ p n) ∧ HasSum p 1

/-- One-step pushforward of a distribution `p` under the transition kernel. -/
noncomputable def step (δ lam : ℝ) (p : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑' n : ℕ, p n * kernel δ lam n k

/-- The point mass at `0` (initial state `N_0 = 0`). -/
def dirac0 (n : ℕ) : ℝ :=
  if n = 0 then 1 else 0

/-- The probability generating function `G(p, s) = ∑' n, p n * s ^ n`. -/
noncomputable def pgf (p : ℕ → ℝ) (s : ℝ) : ℝ :=
  ∑' n : ℕ, p n * s ^ n

/-- Finite first moment condition for a distribution on `ℕ`. -/
def HasFiniteMean (p : ℕ → ℝ) : Prop :=
  Summable (fun n : ℕ => (n : ℝ) * p n)

/-- Expectation `E[N] = ∑' n, n * p n`. -/
noncomputable def expectation (p : ℕ → ℝ) : ℝ :=
  ∑' n : ℕ, (n : ℝ) * p n

/-- Upper tail function `T_p(m) = P(N > m) = ∑' n, p (n + m + 1)`. -/
noncomputable def tailProb (p : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑' n : ℕ, p (n + m + 1)

/-- 1-Wasserstein distance on distributions on `ℕ`: `W₁(p, q) = ∑' m, |T_p(m) - T_q(m)|`. -/
noncomputable def w1Dist (p q : ℕ → ℝ) : ℝ :=
  ∑' m : ℕ, |tailProb p m - tailProb q m|

/-- MathOverflow 471974: complete characterization of the disappearing-objects Poisson pseudo-walk
for all disappearance probabilities `δ ∈ (0, 1]` and arrival rates `lam > 0`. -/
theorem main :
    ∀ (δ lam : ℝ), 0 < δ → δ ≤ 1 → 0 < lam →
      (∀ (p : ℕ → ℝ), IsProbDist p →
        IsProbDist (step δ lam p) ∧
        ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
          pgf (step δ lam p) s =
            Real.exp (-lam * (1 - s)) *
              (p 0 + (pgf p (δ + (1 - δ) * s) - p 0) / (δ + (1 - δ) * s))) ∧
      (∀ (p : ℕ → ℝ), IsProbDist p → HasFiniteMean p →
        HasFiniteMean (step δ lam p) ∧
        expectation (step δ lam p) = (1 - δ) * (expectation p - (1 - p 0)) + lam) ∧
      (∀ (p q : ℕ → ℝ), IsProbDist p → HasFiniteMean p → IsProbDist q → HasFiniteMean q →
        w1Dist (step δ lam p) (step δ lam q) ≤ (1 - δ) * w1Dist p q) ∧
      (∀ t : ℕ,
        IsProbDist ((step δ lam)^[t] dirac0) ∧
        HasFiniteMean ((step δ lam)^[t] dirac0) ∧
        expectation ((step δ lam)^[t] dirac0) ≤ (lam / δ) * (1 - (1 - δ) ^ t)) ∧
      (∃! π : ℕ → ℝ, IsProbDist π ∧ step δ lam π = π) ∧
      (∀ (π : ℕ → ℝ), IsProbDist π → step δ lam π = π →
        HasFiniteMean π ∧
        (∀ t : ℕ,
          w1Dist ((step δ lam)^[t] dirac0) π ≤ (lam / δ) * (1 - δ) ^ t ∧
          ∑' k : ℕ, |((step δ lam)^[t] dirac0) k - π k| ≤ 2 * (lam / δ) * (1 - δ) ^ t ∧
          |expectation ((step δ lam)^[t] dirac0) - expectation π| ≤ (lam / δ) * (1 - δ) ^ t) ∧
        (∀ k : ℕ, Filter.Tendsto (fun t : ℕ => ((step δ lam)^[t] dirac0) k)
          Filter.atTop (nhds (π k))) ∧
        Filter.Tendsto (fun t : ℕ => expectation ((step δ lam)^[t] dirac0))
          Filter.atTop (nhds (expectation π)) ∧
        (∀ s : ℝ, 0 ≤ s → s ≤ 1 →
          pgf π s =
            Real.exp (-lam * (1 - s)) *
              (π 0 + (pgf π (δ + (1 - δ) * s) - π 0) / (δ + (1 - δ) * s))) ∧
        expectation π = (lam - (1 - δ) * (1 - π 0)) / δ ∧
        (lam - (1 - δ)) / δ ≤ expectation π ∧
        expectation π ≤ lam / δ) := by
  sorry

end OMA.S_mo_471974
