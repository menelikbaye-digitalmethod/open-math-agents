import Mathlib

/-!
# A metric on ℤⁿ from the Green's function of the simple random walk

Source: https://mathoverflow.net/questions/456293
Credit: @MBMMurad

The question: "Let G be Green's function for the simple random walk on ℤⁿ for n ≥ 3, i.e., G(x)
is the expected number of visits to x when the walk starts at the origin. Define
d(x,y) = G(x-y)^{1/(2-n)} for x ≠ y and d(x,x) = 0. This is asymptotic to a multiple of the
Euclidean metric for x and y far apart [...]. But is d a metric? (The case n = 3 is of special
interest.)" No answer has been posted; one comment doubts that d is a metric.

Formalization notes:
* ℤⁿ is `Fin n → ℤ`. A step of the simple random walk is `±eᵢ`, encoded by `(i, b) : Fin n × Bool`
  (`b = true` for `+eᵢ`); the `(2n)^k` walks of length `k` from the origin are the functions
  `Fin k → Fin n × Bool`, all equally likely, and `walks n k x` counts those that end at `x`.
* `G n x = ∑ₖ P(Sₖ = x) = ∑ₖ walks n k x / (2n)^k` is the expected number of visits to `x`
  (the visit at time 0 only matters for `x = 0`, and `d` never uses `G n 0`). For `n ≥ 3` the walk
  is transient, so the series converges and the `tsum` is its sum.
* `d n x y` is `0` for `x = y` and `G n (x - y) ^ (1 / (2 - n))` (a real power) otherwise.
* `main` is the affirmative answer for every `n ≥ 3`: `d` is a metric, i.e. it is symmetric,
  positive off the diagonal and satisfies the triangle inequality (`d x x = 0` holds by definition).
  A disproof exhibits some `n ≥ 3` where one of these fails.
-/

namespace OMA.S_mo_456293

/-- The unit step `±eᵢ` of the simple random walk on `ℤⁿ` (`true` gives `+eᵢ`). -/
def step {n : ℕ} (s : Fin n × Bool) : Fin n → ℤ :=
  Pi.single s.1 (if s.2 then 1 else -1)

/-- The number of walks of length `k` from the origin that end at `x`. -/
def walks (n k : ℕ) (x : Fin n → ℤ) : ℕ :=
  (Finset.univ.filter (fun w : Fin k → Fin n × Bool => ∑ j, step (w j) = x)).card

/-- Green's function of the simple random walk on `ℤⁿ`: the expected number of visits to `x`
when the walk starts at the origin. -/
noncomputable def G (n : ℕ) (x : Fin n → ℤ) : ℝ :=
  ∑' k : ℕ, (walks n k x : ℝ) / (2 * n : ℝ) ^ k

/-- `d(x, y) = G(x - y)^{1/(2-n)}` for `x ≠ y`, and `d(x, x) = 0`. -/
noncomputable def d (n : ℕ) (x y : Fin n → ℤ) : ℝ :=
  if x = y then 0 else G n (x - y) ^ ((1 : ℝ) / (2 - (n : ℝ)))

/-- For every `n ≥ 3`, `d` is a metric on `ℤⁿ`. -/
theorem main :
    ∀ n : ℕ, 3 ≤ n →
      (∀ x y : Fin n → ℤ, d n x y = d n y x) ∧
      (∀ x y : Fin n → ℤ, x ≠ y → 0 < d n x y) ∧
      (∀ x y z : Fin n → ℤ, d n x z ≤ d n x y + d n y z) := by
  sorry

end OMA.S_mo_456293
