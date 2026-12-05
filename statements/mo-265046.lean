import Mathlib

/-!
# Closed forms for the cumulants `k_2`, `k_3`, `k_4` of a correlated random variable

Source: https://mathoverflow.net/questions/265046

Question (MathOverflow 265046, title: Finding analytic expressions for the cumulants of a
correlated random variable). The cumulants are given, in the papers of Warren cited in the question,
by the unsimplified expressions
* `k_2 = p α² {(∑ a_i)² - 2 ∑_{i<j} a_i a_j (1 - ρ^(j-i))}`,
* `k_3 = 2 p α³ {(∑ a_i)³ - 3 (∑ a_i) ∑_{i<j} a_i a_j (1 - ρ^(j-i))
  + 3 ∑_{i<j<k} a_i a_j a_k (1 - ρ^(j-i)) (1 - ρ^(k-j))}`,
* `k_4 = 6 p α⁴ {(∑ a_i)⁴ - 4 (∑ a_i)² ∑_{i<j} a_i a_j (1 - ρ^(j-i))
  + 4 (∑ a_i) ∑_{i<j<k} a_i a_j a_k (1 - ρ^(j-i)) (1 - ρ^(k-j))
  + 2 [∑_{i<j} a_i a_j (1 - ρ^(j-i))]²
  - 4 ∑_{i<j<k<l} a_i a_j a_k a_l (1 - ρ^(j-i)) (1 - ρ^(k-j)) (1 - ρ^(l-k))}`.
The question shows that `k_2` and `k_3` simplify to
* `k_2 = p α² {∑ a_i² + 2 ∑_{i<j} a_i a_j ρ^(j-i)}`,
* `k_3 = 2 p α³ {∑ a_i³ + 3 ∑_{i<j} a_i a_j² ρ^(j-i) + 3 ∑_{i<j} a_i² a_j ρ^(j-i)
  + 6 ∑_{i<j<k} a_i a_j a_k ρ^(k-i)}`,
and that for `a_j = (1 - b) b^j` they become
* `k_2 = p α² (1-b)²/(1-b²) [1 + 2bρ/(1-bρ)]`,
* `k_3 = 2 p α³ (1-b)³/(1-b³) [1 + 3bρ/(1-bρ) + 3b²ρ/(1-b²ρ) + 6b³ρ²/((1-bρ)(1-b²ρ))]`,
and asks: how are `k_2` and `k_3` simplified as shown, and how can the same technique be applied
to simplify `k_4` so that it may be similarly expressed?

Reading and what `main` claims. The question asks for derivations, so the formal claim is the
mathematical content of the answer; `main` is the conjunction of two parts.
1. The simplification step. For every real `ρ` and every weight sequence `a` with finitely many
   nonzero terms (so that every sum is finite), the unsimplified brackets of `k_2`, `k_3` and
   `k_4` equal the simplified brackets (`bracket2 = simple2`, `bracket3 = simple3`,
   `bracket4 = simple4`). For `k_2` and `k_3` the simplified brackets are exactly the displayed
   ones. For `k_4` the simplified bracket is what the question asks for (the same technique:
   expand the products of sums and collect by index pattern, so that only powers of `ρ` remain);
   it is not displayed in the question, and `simple4` below spells it out term by term.
2. The closed forms. With `a_j = (1 - b) b^j` the unsimplified `k_2`, `k_3`, `k_4`, written exactly
   as displayed (iterated infinite sums), equal explicit closed forms in `b` and `ρ`. For `k_2`
   and `k_3` the right-hand sides are exactly the displayed ones. For `k_4` the closed form of the
   same shape is what the question asks for; it is not displayed in the question and is
   obtained from `simple4` by summing geometric series:
   `k_4 = 6 p α⁴ (1-b)⁴/(1-b⁴) [1 + 4 t₁ + 4 t₂ + 4 t₃ + 2 t₂₂ + 8 t₂ t₁ + 4 t₂₂ t₁ + 12 t₃ t₁
    + 8 t₃ t₂ + 4 t₃ t₂₂ + 16 t₃ t₂ t₁ + 8 t₃ t₂₂ t₁]` with `t₁ = tail (bρ)`, `t₂ = tail (b²ρ)`,
   `t₃ = tail (b³ρ)`, `t₂₂ = tail (b²ρ²)` and `tail x = x/(1-x) = ∑_{d≥1} x^d`.
   The proof of part 2 goes from the unsimplified expressions to the closed forms directly.

Conventions.
* Indices `i, j, k, l` run over `ℕ = {0, 1, 2, ...}`, and `a_j = (1 - b) * b^j` for `j ≥ 0`. This
  is the reading under which the displayed closed form of `k_2` is correct (`∑ a_j = 1` and
  `∑ a_j² = (1-b)²/(1-b²)`); with indices starting at 1 it would not be.
* `∑_{i<j<...}` is the iterated infinite sum over `i`, then `j`, ... with the terms where the
  order condition fails put equal to `0`. Every sum is an `ℝ`-valued `tsum`. In part 1 all sums
  are finite sums (finite support). In part 2 all series converge absolutely under the stated
  hypotheses, so no junk value of `tsum` occurs. Natural subtraction `j - i` is only used when
  `i < j`.
* In part 2, `p, α, b, ρ` are arbitrary real numbers subject to `|b| < 1` and `|b ρ| < 1`. The
  question does not state ranges; these two inequalities are exactly the condition for all the
  series to converge (and all denominators in the closed forms to be nonzero), and they hold in
  the usual situation `0 < b < 1`, `0 ≤ ρ ≤ 1`. In part 1 `ρ` is an arbitrary real number.
* `k_n` is the full cumulant, including the prefactors `p α²`, `2 p α³`, `6 p α⁴`, as displayed.
* The `k_4` expression is taken exactly as displayed in the question (quoting Warren, 1992). The
  simplified brackets of `k_2` and `k_3` equal `∑ a_{i_1} ⋯ a_{i_n} ρ^(max - min)` over all ordered
  index tuples (multiplicities 1, 3, 3, 6 as displayed). The simplified bracket of the displayed
  `k_4` is not of that form: for instance the coefficient of `a_i² a_j²` is
  `4 ρ^(j-i) + 2 ρ^(2(j-i))` and not `6 ρ^(j-i)`; the difference comes from the term
  `2 [∑_{i<j} a_i a_j (1 - ρ^(j-i))]²`. So `simple4` is the simplification of the formula as
  displayed, whether or not that formula agrees with the true fourth cumulant of the model.
* Part 1 is stated for weights with finitely many nonzero terms, which is the algebraic content
  of the simplification (a finite identity between polynomials in the weights and powers of `ρ`).
-/

namespace OMA.S_mo_265046

/-- The weights `a_j = (1 - b) * b ^ j`, `j = 0, 1, 2, ...`. -/
noncomputable def geom (b : ℝ) (j : ℕ) : ℝ := (1 - b) * b ^ j

/-- `∑_{i<j} f i j`: the iterated infinite sum over `i`, then `j`, of the terms with `i < j`. -/
noncomputable def sum2 (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑' i : ℕ, ∑' j : ℕ, if i < j then f i j else 0

/-- `∑_{i<j<k} f i j k`: the iterated infinite sum of the terms with `i < j < k`. -/
noncomputable def sum3 (f : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  ∑' i : ℕ, ∑' j : ℕ, ∑' k : ℕ, if i < j ∧ j < k then f i j k else 0

/-- `∑_{i<j<k<l} f i j k l`: the iterated infinite sum of the terms with `i < j < k < l`. -/
noncomputable def sum4 (f : ℕ → ℕ → ℕ → ℕ → ℝ) : ℝ :=
  ∑' i : ℕ, ∑' j : ℕ, ∑' k : ℕ, ∑' l : ℕ, if i < j ∧ j < k ∧ k < l then f i j k l else 0

/-- The bracket of the unsimplified `k_2`:
`(∑ a_i)² - 2 ∑_{i<j} a_i a_j (1 - ρ^(j-i))`. -/
noncomputable def bracket2 (a : ℕ → ℝ) (ρ : ℝ) : ℝ :=
  (∑' i, a i) ^ 2 - 2 * sum2 (fun i j => a i * a j * (1 - ρ ^ (j - i)))

/-- The bracket of the unsimplified `k_3`:
`(∑ a_i)³ - 3 (∑ a_i) ∑_{i<j} a_i a_j (1 - ρ^(j-i))
  + 3 ∑_{i<j<k} a_i a_j a_k (1 - ρ^(j-i)) (1 - ρ^(k-j))`. -/
noncomputable def bracket3 (a : ℕ → ℝ) (ρ : ℝ) : ℝ :=
  (∑' i, a i) ^ 3 - 3 * (∑' i, a i) * sum2 (fun i j => a i * a j * (1 - ρ ^ (j - i)))
    + 3 * sum3 (fun i j k => a i * a j * a k * (1 - ρ ^ (j - i)) * (1 - ρ ^ (k - j)))

/-- The bracket of the unsimplified `k_4` (the form quoted in the question):
`(∑ a_i)⁴ - 4 (∑ a_i)² ∑_{i<j} a_i a_j (1 - ρ^(j-i))
  + 4 (∑ a_i) ∑_{i<j<k} a_i a_j a_k (1 - ρ^(j-i)) (1 - ρ^(k-j))
  + 2 [∑_{i<j} a_i a_j (1 - ρ^(j-i))]²
  - 4 ∑_{i<j<k<l} a_i a_j a_k a_l (1 - ρ^(j-i)) (1 - ρ^(k-j)) (1 - ρ^(l-k))`. -/
noncomputable def bracket4 (a : ℕ → ℝ) (ρ : ℝ) : ℝ :=
  (∑' i, a i) ^ 4 - 4 * (∑' i, a i) ^ 2 * sum2 (fun i j => a i * a j * (1 - ρ ^ (j - i)))
    + 4 * (∑' i, a i) * sum3 (fun i j k => a i * a j * a k * (1 - ρ ^ (j - i)) * (1 - ρ ^ (k - j)))
    + 2 * (sum2 (fun i j => a i * a j * (1 - ρ ^ (j - i)))) ^ 2
    - 4 * sum4 (fun i j k l =>
        a i * a j * a k * a l * (1 - ρ ^ (j - i)) * (1 - ρ ^ (k - j)) * (1 - ρ ^ (l - k)))

/-- The simplified bracket of `k_2` shown in the question:
`∑ a_i² + 2 ∑_{i<j} a_i a_j ρ^(j-i)`. -/
noncomputable def simple2 (a : ℕ → ℝ) (ρ : ℝ) : ℝ :=
  (∑' i, a i ^ 2) + 2 * sum2 (fun i j => a i * a j * ρ ^ (j - i))

/-- The simplified bracket of `k_3` shown in the question:
`∑ a_i³ + 3 ∑_{i<j} a_i a_j² ρ^(j-i) + 3 ∑_{i<j} a_i² a_j ρ^(j-i)
  + 6 ∑_{i<j<k} a_i a_j a_k ρ^(k-i)`. -/
noncomputable def simple3 (a : ℕ → ℝ) (ρ : ℝ) : ℝ :=
  (∑' i, a i ^ 3) + 3 * sum2 (fun i j => a i * a j ^ 2 * ρ ^ (j - i))
    + 3 * sum2 (fun i j => a i ^ 2 * a j * ρ ^ (j - i))
    + 6 * sum3 (fun i j k => a i * a j * a k * ρ ^ (k - i))

/-- The simplified bracket of `k_4` (the technique of the question applied to `k_4`): expanding
the bracket of `k_4` and collecting by index pattern gives
`∑ a_i⁴ + ∑_{i<j} [4 (a_i³ a_j + a_i a_j³) ρ^(j-i) + a_i² a_j² (4 ρ^(j-i) + 2 ρ^(2(j-i)))]
  + ∑_{i<j<k} [a_i² a_j a_k (8 ρ^(k-i) + 4 ρ^((j-i)+(k-i))) + 12 a_i a_j² a_k ρ^(k-i)
  + a_i a_j a_k² (8 ρ^(k-i) + 4 ρ^((k-i)+(k-j)))]
  + ∑_{i<j<k<l} a_i a_j a_k a_l (16 ρ^(l-i) + 8 ρ^((l-i)+(k-j)))`. -/
noncomputable def simple4 (a : ℕ → ℝ) (ρ : ℝ) : ℝ :=
  (∑' i, a i ^ 4)
    + sum2 (fun i j => 4 * (a i ^ 3 * a j + a i * a j ^ 3) * ρ ^ (j - i)
        + a i ^ 2 * a j ^ 2 * (4 * ρ ^ (j - i) + 2 * ρ ^ (2 * (j - i))))
    + sum3 (fun i j k => a i ^ 2 * a j * a k * (8 * ρ ^ (k - i) + 4 * ρ ^ ((j - i) + (k - i)))
        + 12 * a i * a j ^ 2 * a k * ρ ^ (k - i)
        + a i * a j * a k ^ 2 * (8 * ρ ^ (k - i) + 4 * ρ ^ ((k - i) + (k - j))))
    + sum4 (fun i j k l => a i * a j * a k * a l * (16 * ρ ^ (l - i) + 8 * ρ ^ ((l - i) + (k - j))))

/-- The second cumulant `k_2 = p α² {...}`. -/
noncomputable def k2 (p α : ℝ) (a : ℕ → ℝ) (ρ : ℝ) : ℝ := p * α ^ 2 * bracket2 a ρ

/-- The third cumulant `k_3 = 2 p α³ {...}`. -/
noncomputable def k3 (p α : ℝ) (a : ℕ → ℝ) (ρ : ℝ) : ℝ := 2 * p * α ^ 3 * bracket3 a ρ

/-- The fourth cumulant `k_4 = 6 p α⁴ {...}`. -/
noncomputable def k4 (p α : ℝ) (a : ℕ → ℝ) (ρ : ℝ) : ℝ := 6 * p * α ^ 4 * bracket4 a ρ

/-- `tail x = x / (1 - x)`, the sum `∑_{d ≥ 1} x^d` of a geometric series. -/
noncomputable def tail (x : ℝ) : ℝ := x / (1 - x)

/-- Part 1: for weights with finitely many nonzero terms the unsimplified brackets of `k_2`,
`k_3` and `k_4` equal the simplified ones. Part 2: with `a_j = (1 - b) b^j` the unsimplified
`k_2`, `k_3`, `k_4` equal the following closed forms in `b` and `ρ` (the first two are the
displayed ones, the third answers the question for `k_4`). -/
theorem main :
    (∀ (a : ℕ → ℝ) (ρ : ℝ), (∃ N : ℕ, ∀ i : ℕ, N ≤ i → a i = 0) →
      bracket2 a ρ = simple2 a ρ ∧ bracket3 a ρ = simple3 a ρ ∧
        bracket4 a ρ = simple4 a ρ) ∧
    (∀ p α b ρ : ℝ, |b| < 1 → |b * ρ| < 1 →
      k2 p α (geom b) ρ =
        p * α ^ 2 * ((1 - b) ^ 2 / (1 - b ^ 2)) * (1 + 2 * b * ρ / (1 - b * ρ)) ∧
      k3 p α (geom b) ρ =
        2 * p * α ^ 3 * ((1 - b) ^ 3 / (1 - b ^ 3)) *
          (1 + 3 * b * ρ / (1 - b * ρ) + 3 * b ^ 2 * ρ / (1 - b ^ 2 * ρ) +
            6 * b ^ 3 * ρ ^ 2 / ((1 - b * ρ) * (1 - b ^ 2 * ρ))) ∧
      k4 p α (geom b) ρ =
        6 * p * α ^ 4 * ((1 - b) ^ 4 / (1 - b ^ 4)) *
          (1 + 4 * tail (b * ρ) + 4 * tail (b ^ 2 * ρ) + 4 * tail (b ^ 3 * ρ)
            + 2 * tail (b ^ 2 * ρ ^ 2)
            + 8 * tail (b ^ 2 * ρ) * tail (b * ρ)
            + 4 * tail (b ^ 2 * ρ ^ 2) * tail (b * ρ)
            + 12 * tail (b ^ 3 * ρ) * tail (b * ρ)
            + 8 * tail (b ^ 3 * ρ) * tail (b ^ 2 * ρ)
            + 4 * tail (b ^ 3 * ρ) * tail (b ^ 2 * ρ ^ 2)
            + 16 * tail (b ^ 3 * ρ) * tail (b ^ 2 * ρ) * tail (b * ρ)
            + 8 * tail (b ^ 3 * ρ) * tail (b ^ 2 * ρ ^ 2) * tail (b * ρ))) := by
  sorry

end OMA.S_mo_265046
