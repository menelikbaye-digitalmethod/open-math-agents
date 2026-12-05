import Mathlib

/-!
# Var(Σ δ{X_n > i_n}) in function of the correlation of (X_n)_n

Source: https://mathoverflow.net/questions/258257
Credit: @xor2k

The question (MathOverflow 258257) reads, in part:
  Suppose we have an ergodic positive stochastic process (X_n)_{n ∈ ℕ} (in particular I'm mainly
  interested in the case where (X_n)_n is an aperiodic, irreducible, positive recurrent Markov
  Chain or an AR(1) process but general results are always nice to have). Assume that we are
  far enough in time s.t. we can assume that each X_n seperately is distributed according to the
  steady state of the chain, say X.
  [...]
  In the general case we can easily show Cov(δ{X_n > i_n}, δ{X_m > i_m}) to be equal to:
    P{X > i_n} · (P{X_m > i_m | X_n > i_n} - P{X_m > i_m})
  again it seems logical that (P{X_m > i_m | X_n > i_n} - P{X_m > i_m}) will be greater than 0
  if the correlation is positive and the higher the correlation increases.

What is stated: the claim that the difference P{X_m > i_m | X_n > i_n} - P{X_m > i_m} is
nonnegative whenever the correlation Corr(X_n, X_{n-1}) is positive, for aperiodic irreducible
positive recurrent Markov chains in the steady state, in the weakest form: only for the two
consecutive times n = 0 and m = 1, only for chains on a finite state space {1, ..., k} with
all transition probabilities positive (so irreducible, aperiodic and positive recurrent), and
with nonnegative instead of greater than 0, written as the covariance form
P{X_0 > i, X_1 > j} ≥ P{X_0 > i} P{X_1 > j} (equivalent to the conditional form when
P{X_0 > i} > 0). The second part of the sentence (monotonicity in the correlation) and the
question about the variance are not stated.

Conventions:
* The state space is `Fin k`; state `a` carries the value `a + 1`, so X_n takes values in
  {1, ..., k} (a positive process).
* `P` is the transition matrix, `π` a stationary distribution; in the steady state the joint law
  of (X_0, X_1) gives the pair of states (a, b) the probability `π a * P a b`.
* The correlation of X_0 and X_1 is positive iff their covariance is positive (both have the law
  `π`; a positive covariance forces positive variances), so the hypothesis is `0 < cov01 π P`.
* Thresholds `i`, `j` are natural numbers; X > i means `i < a + 1` for the state `a`.
-/

namespace OMA.S_mo_258257

/-- All transition probabilities are positive and every row sums to one. -/
def IsPosStochastic {k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  (∀ a b, 0 < P a b) ∧ ∀ a, ∑ b, P a b = 1

/-- `π` is a stationary distribution of `P`. -/
def IsStationary {k : ℕ} (π : Fin k → ℝ) (P : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  (∀ a, 0 ≤ π a) ∧ ∑ a, π a = 1 ∧ ∀ b, ∑ a, π a * P a b = π b

/-- The value of state `a`. -/
def val {k : ℕ} (a : Fin k) : ℝ := (a : ℝ) + 1

/-- The mean of the steady state. -/
def mean {k : ℕ} (π : Fin k → ℝ) : ℝ := ∑ a, π a * val a

/-- The covariance of X_0 and X_1 in the steady state. -/
def cov01 {k : ℕ} (π : Fin k → ℝ) (P : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  (∑ a, ∑ b, π a * P a b * (val a * val b)) - mean π ^ 2

/-- The steady-state probability P{X > i}. -/
def probAbove {k : ℕ} (π : Fin k → ℝ) (i : ℕ) : ℝ :=
  ∑ a, if i < a.val + 1 then π a else 0

/-- The probability P{X_0 > i, X_1 > j} in the steady state. -/
def jointAbove {k : ℕ} (π : Fin k → ℝ) (P : Matrix (Fin k) (Fin k) ℝ) (i j : ℕ) : ℝ :=
  ∑ a, ∑ b, if i < a.val + 1 ∧ j < b.val + 1 then π a * P a b else 0

/-- For a positive stationary Markov chain with positive lag-one correlation, the events
{X_0 > i} and {X_1 > j} are nonnegatively correlated, for all thresholds i and j. -/
theorem main :
    ∀ (k : ℕ) (P : Matrix (Fin k) (Fin k) ℝ) (π : Fin k → ℝ),
      IsPosStochastic P → IsStationary π P → 0 < cov01 π P →
      ∀ i j : ℕ, probAbove π i * probAbove π j ≤ jointAbove π P i j := by
  sorry

end OMA.S_mo_258257
