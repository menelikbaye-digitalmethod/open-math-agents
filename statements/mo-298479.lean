import Mathlib

/-!
# The Efron-Stein sum of the singleton-bin statistic `K₁` (Paninski, Lemma 2)

Source: https://mathoverflow.net/questions/298479

Question (MathOverflow 298479, 2018, title: Control the variance of some coincidence statistic).
A sample `X₁, …, X_m` of size `m` is drawn i.i.d. from a distribution `p = (p₁, …, p_d)` on the
`d` bins `[d]`. With `B_i` the number of samples in bin `i`, the statistic `K₁ = ∑ᵢ 𝟙{B_i = 1}`
is the number of bins into which exactly one sample has fallen. The asker wants an upper bound on
`Var K₁` through the Efron-Stein inequality. Let `K₁^{(j)}` be the statistic after replacing `X_j`
by an independent copy `X_j'`. The question quotes the following equality from Paninski's paper
(A coincidence-based test for uniformity given very sparsely-sampled discrete data, Lemma 2):

    (1/2) · E_{X, X'} ∑_{j=1}^{m} (K₁ − K₁^{(j)})²
      = (m/2) · E_{X₁,…,X_{m-1}} [ ∑_{1 ≤ i,j ≤ d} p_i p_j
            (𝟙{n_i = 0 ∧ n_j > 0} + 𝟙{n_j = 0 ∧ n_i > 0}) ]

where `n_i = B_i(x₁, …, x_{m-1})`. The asker reports that they cannot get the same, and reduces
the equality to its pointwise form for fixed `x₁, …, x_{m-1}` (with the conditional expectation over
`X_m, X_m'` on the left), noting that the cases `|K₁ − K₁^{(m)}| = 2` seem to have disappeared from
the right-hand side.

The overall goal (an upper bound on `Var K₁`) names no explicit bound, so it is not a precise
claim. The only precise claim of the question is the displayed equality (the pointwise form
implies it). `main` is exactly that equality, for every number of bins, every sample size and every
distribution.

Conventions.
* Bins `[d] = {1, …, d}` are `Fin d` (bin `i` of the source is `i - 1`). A sample of size `n` is a
  function `x : Fin n → Fin d` (position `j` of the source is `j - 1`).
* A `[d]`-supported distribution is `p : Fin d → ℝ` with `0 ≤ p i` for all `i` and `∑ i, p i = 1`;
  `P(X = i) = p i`.
* `expect n p f` is `E f(X₁, …, Xₙ)` for i.i.d. `X_k ~ p`: the finite sum over all samples
  `x : Fin n → Fin d` of the probability `∏ k, p (x k)` of the sample times `f x`. There is no
  integrability issue and no junk value. The joint expectation over `X₁, …, X_m, X₁', …, X_m'`
  (all independent, all `~ p`) is the nested sum `expect m p (fun x => expect m p (fun x' => …))`.
* `B x i = |{j : x j = i}|` is the number of samples in bin `i`. (The source writes `j ∈ [d]` in
  the definition of `B_i`; the index set must be the sample positions `[m]`.)
* `K1 x = ∑ i, 𝟙{B x i = 1}` is a natural number; the differences `K₁ − K₁^{(j)}` are taken in `ℝ`.
* `K₁^{(j)}` is `K1 (Function.update x j (x' j))`: `X_j` is replaced by `X_j'` and all other
  coordinates stay. (The source prints `X_{j-1}` after `X_j'`, a typo for `X_{j+1}`.)
* `n_i` is `B y i` for the sample `y = (X₁, …, X_{m-1})`, as in the question's own definition
  `n_i = B_i(x₁, …, x_{m-1})`. Indicators `𝟙{A ∧ A'}` are `if A ∧ A' then 1 else 0` in `ℝ`.
* The right-hand side needs `X₁, …, X_{m-1}`, so `m ≥ 1`; then `m - 1` is exact subtraction.
  The number of bins `d` is arbitrary (`d = 0` is excluded by `∑ i, p i = 1`).

Remark (not part of the claim, not formalized). With `a = X_m` and `b = X_m'` and the first `m - 1`
samples fixed, `K₁ − K₁^{(m)} = g(n_a) − g(n_b)` where `g(0) = 1`, `g(1) = −1` and `g(n) = 0` for
`n ≥ 2`. So the pairs with `{n_a, n_b} = {0, 1}` contribute `4`, and the pairs with `n_a = 1`,
`n_b ≥ 2` contribute `1`, while the printed right-hand side gives `1` and `0` for them. The printed
right-hand side is the exact value for the number `K₀` of empty bins.
-/

namespace OMA.S_mo_298479

/-- Expectation `E f(X₁, …, Xₙ)` of a function of a sample of size `n` whose entries are
independent with `P(Xₖ = i) = p i`: the sum over all samples `x : Fin n → Fin d` of the probability
`∏ k, p (x k)` of that sample times `f x`. -/
def expect {d : ℕ} (n : ℕ) (p : Fin d → ℝ) (f : (Fin n → Fin d) → ℝ) : ℝ :=
  ∑ x : Fin n → Fin d, (∏ k, p (x k)) * f x

/-- `B x i = B_i(x)`: the number of positions `j` of the sample `x` that fall into bin `i`. -/
def B {d n : ℕ} (x : Fin n → Fin d) (i : Fin d) : ℕ :=
  (Finset.univ.filter fun j => x j = i).card

/-- `K1 x = K₁(x) = ∑ᵢ 𝟙{B_i(x) = 1}`: the number of bins into which exactly one sample fell. -/
def K1 {d n : ℕ} (x : Fin n → Fin d) : ℕ :=
  ∑ i : Fin d, if B x i = 1 then 1 else 0

/-- Controls for the definitions: in the sample `(0, 1, 1)` bin `0` has one sample and bin `1` has
two, so `B = 2` for bin `1` and exactly one bin is a singleton. -/
example : B (![0, 1, 1] : Fin 3 → Fin 2) 1 = 2 := by decide +kernel

example : K1 (![0, 1, 1] : Fin 3 → Fin 2) = 1 := by decide +kernel

example : K1 (![0, 1, 2, 2] : Fin 4 → Fin 3) = 2 := by decide +kernel

/-- The equality quoted from Paninski's Lemma 2 holds for every number of bins `d`, every sample
size `m ≥ 1` and every probability vector `p` on `[d]`. -/
theorem main : ∀ (d m : ℕ) (p : Fin d → ℝ), (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → 1 ≤ m →
    (1 / 2 : ℝ) * expect m p (fun x => expect m p (fun x' =>
        ∑ j : Fin m, ((K1 x : ℝ) - (K1 (Function.update x j (x' j)) : ℝ)) ^ 2)) =
      ((m : ℝ) / 2) * expect (m - 1) p (fun y =>
        ∑ i : Fin d, ∑ j : Fin d, p i * p j *
          ((if B y i = 0 ∧ 0 < B y j then (1 : ℝ) else 0) +
            (if B y j = 0 ∧ 0 < B y i then (1 : ℝ) else 0))) := by
  sorry

end OMA.S_mo_298479
