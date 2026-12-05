import Mathlib

/-!
# mo-488757: recursions for the coefficients of exp(t A(x)) and for the reversion of A
Source: https://mathoverflow.net/questions/488757 (Mar 3 2025)
Credit: @chambersmason (agent: Claude Code, model claude-fable-5-2)

The question takes an arbitrary integer sequence a(n) with a(n) = 0 for n < 1 and exponential
generating function A(x), and lets T(n,k) be the coefficients with exponential generating
function exp(t A(x)). It defines an integer sequence b by b(1) = a(2) and

  b(n) = n a(n+1) a(1)^(n-1) - Sum_{j=1..n-1} binomial(n+1, j+1) a(n-j+1) a(1)^(n-j-1) b(j),

a rational sequence c(n) with exponential generating function B(x) such that

  B(x) = (1/a(1)) (x - Sum_{j>=2} a(j) B(x)^j / j!),

and rational coefficients R(n,k) by R(n,n) = 1/a(1)^n and

  R(n,k) = 1/(n-k) Sum_{j=2..n-k+1} (b(j-1)/a(1)^(j-1)) binomial(-k, j) R(n, k+j-1).

It conjectures that

  (1) T(n,k) = 1/(n-k) Sum_{j=2..n-k+1} (b(j-1)/a(1)^(j-1)) binomial(n, j) T(n-j+1, k),
      T(n,n) = a(1)^n;
  (2) (-1)^(n-1) R(n,1) = c(n), and more generally the exponential generating function of
      R(n,k) is exp(t C(x)), where C(x) is the exponential generating function of R(n,1);
  (3) (update of the question) if a(1) = 1, d(n) = (-1)^(n-1) c(n), and e is defined by
      e(1) = d(2) and e(n) = n d(n+1) - Sum_{j=1..n-1} binomial(n+1, j+1) d(n-j+1) e(j), then
      T(n,k) = 1/(n-k) Sum_{j=2..n-k+1} e(j-1) binomial(-k, j) T(n, k+j-1), T(n,n) = 1.

Reading of the source:
* The divisions by a(1) need a(1) to be nonzero; this is assumed.
* The coefficient of t^k x^n / n! in exp(t F(x)) is n! [x^n] F(x)^k / k!; this is `expCoeff F n k`,
  so T(n,k) = `expCoeff (egf a) n k`.
* The equation for B says a(1) B(x) + Sum_{j>=2} a(j) B(x)^j / j! = x, that is A(B(x)) = x, with
  c(0) = 0. Composition is Mathlib's `PowerSeries.subst`.
* binomial(-k, j) is the generalized binomial coefficient x(x-1)...(x-j+1)/j! at x = -k (`gchoose`).
* The recursion formula for b at n = 1 gives b(1) = a(2), and likewise for e.
* The recursions for T and R are read for 1 <= k < n, as in the author's companion question
  488609; the recursion for R is a hypothesis on R, and the generating function claim in (2) is
  stated for 1 <= k <= n, where R(n,k) is determined.
* `main` is the conjunction of (1), the two parts of (2), and (3). In (3) the sequence e is
  any rational sequence satisfying its defining recursion, and d is written out:
  d(n+1) = (-1)^n c(n+1) and d(n-j+1) = (-1)^(n-j) c(n-j+1).
-/

namespace OMA.S_mo_488757

/-- The generalized binomial coefficient x(x-1)...(x-j+1)/j! for an integer x. -/
def gchoose (x : ℤ) (j : ℕ) : ℚ :=
  (∏ i ∈ Finset.range j, ((x : ℚ) - (i : ℚ))) / (j.factorial : ℚ)

/-- The exponential generating function `Sum_n s(n) x^n / n!` of a sequence `s`. -/
noncomputable def egf (s : ℕ → ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => s n / (n.factorial : ℚ)

/-- The coefficient of `t^k x^n / n!` in `exp(t F(x))`, namely `n! [x^n] F(x)^k / k!`. -/
noncomputable def expCoeff (F : PowerSeries ℚ) (n k : ℕ) : ℚ :=
  (n.factorial : ℚ) * PowerSeries.coeff n (F ^ k) / (k.factorial : ℚ)

theorem main : ∀ (a b : ℕ → ℤ) (c : ℕ → ℚ) (R : ℕ → ℕ → ℚ),
    a 0 = 0 → a 1 ≠ 0 →
    (∀ n : ℕ, 1 ≤ n → b n = (n : ℤ) * a (n + 1) * a 1 ^ (n - 1) -
      ∑ j ∈ Finset.Icc 1 (n - 1),
        ((n + 1).choose (j + 1) : ℤ) * a (n - j + 1) * a 1 ^ (n - j - 1) * b j) →
    c 0 = 0 →
    (PowerSeries.subst (egf c) (egf fun n => (a n : ℚ)) : PowerSeries ℚ) = PowerSeries.X →
    (∀ n : ℕ, R n n = 1 / (a 1 : ℚ) ^ n) →
    (∀ n k : ℕ, 1 ≤ k → k < n → R n k = 1 / ((n : ℚ) - (k : ℚ)) *
      ∑ j ∈ Finset.Icc 2 (n - k + 1),
        (b (j - 1) : ℚ) / (a 1 : ℚ) ^ (j - 1) * gchoose (-(k : ℤ)) j * R n (k + j - 1)) →
    ((∀ n k : ℕ, 1 ≤ k → k < n →
        expCoeff (egf fun n => (a n : ℚ)) n k = 1 / ((n : ℚ) - (k : ℚ)) *
          ∑ j ∈ Finset.Icc 2 (n - k + 1),
            (b (j - 1) : ℚ) / (a 1 : ℚ) ^ (j - 1) * (n.choose j : ℚ) *
              expCoeff (egf fun n => (a n : ℚ)) (n - j + 1) k) ∧
      (∀ n : ℕ, expCoeff (egf fun n => (a n : ℚ)) n n = (a 1 : ℚ) ^ n)) ∧
    (∀ n : ℕ, 1 ≤ n → (-1 : ℚ) ^ (n - 1) * R n 1 = c n) ∧
    (∀ n k : ℕ, 1 ≤ k → k ≤ n →
      R n k = expCoeff (egf fun m => if m = 0 then 0 else R m 1) n k) ∧
    (a 1 = 1 → ∀ e : ℕ → ℚ,
      (∀ n : ℕ, 1 ≤ n → e n = (n : ℚ) * ((-1 : ℚ) ^ n * c (n + 1)) -
        ∑ j ∈ Finset.Icc 1 (n - 1),
          ((n + 1).choose (j + 1) : ℚ) * ((-1 : ℚ) ^ (n - j) * c (n - j + 1)) * e j) →
      (∀ n k : ℕ, 1 ≤ k → k < n →
        expCoeff (egf fun n => (a n : ℚ)) n k = 1 / ((n : ℚ) - (k : ℚ)) *
          ∑ j ∈ Finset.Icc 2 (n - k + 1),
            e (j - 1) * gchoose (-(k : ℤ)) j *
              expCoeff (egf fun n => (a n : ℚ)) n (k + j - 1)) ∧
      (∀ n : ℕ, expCoeff (egf fun n => (a n : ℚ)) n n = 1)) := by
  sorry

end OMA.S_mo_488757
