import Mathlib

/-!
# Rank of a fat random matrix

Source: https://mathoverflow.net/questions/222496
Credit: @xor2k

The question (MathOverflow 222496) reads, in plain text:
  Let R in C^{n x k} with n <= k be a random matrix, whose entries are i.i.d zero mean random
  variables with circularly symmetric Normal distribution. Two questions:
  (1) What is the rank of R? I guess for k -> infinity, the matrix would become a full-rank
  matrix. Is it true?
  (2) Moreover, I simulated such matrix for many times, and for all values of k >= n, the rank
  was n even in k=n. Is there any closed-form expression to show the probability of not having
  a full-rank matrix as a function of n and k?

What is stated: question (1), in its precise form: for every n <= k, the random n x k matrix R
has rank n almost surely (full rank with probability 1). This holds for every k >= n, so in
particular the guess for k -> infinity is true (the probability of full rank is 1 for every k,
hence also in the limit); the statement for every k is the honest precise claim, since the
rank of R does not depend on a limit. It also answers (2): the probability of not having full
rank is 0 for all n <= k (this is what the asker observed numerically).

Reading choices:
* n and k are natural numbers with n <= k (n = 0 is allowed; then the claim is trivial).
* The matrix R is a function Fin n -> Fin k -> C (rows i, columns j); its rank is Matrix.rank of
  Matrix.of R over C.
* A zero mean circularly symmetric complex Normal random variable with variance v = E|Z|^2 > 0
  is Z = X + i Y with X, Y independent real Normal N(0, v/2): its law complexGaussian v is the
  image of gaussianReal 0 (v/2) times gaussianReal 0 (v/2) under (x, y) -> x + i y. The claim
  is stated for every variance v > 0 (v = 0 would be the degenerate zero matrix, which is not
  a Normal distribution in the sense of the post).
* i.i.d. entries: the law of R is the product measure Measure.pi over rows of Measure.pi over
  columns of complexGaussian v; almost surely is the corresponding ae filter.

Numeric check: for n <= k <= 6, 1000 random samples each (numpy), all matrices had rank n.

Disclosure: the source is an offline dump of the page that ends April 2024. The two answers
there (scores 2 and 0, not accepted) only give references (Rudelson, Vershynin, Tao, Vu;
smallest singular value bounds) and do not settle the claim directly. Later answers were not
available.
-/

namespace OMA.S_mo_222496

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The zero mean circularly symmetric complex Normal law with variance `v = E|Z|^2`: real and
imaginary parts independent real Normal with mean 0 and variance `v / 2`. -/
noncomputable def complexGaussian (v : ℝ≥0) : Measure ℂ :=
  ((gaussianReal 0 (v / 2)).prod (gaussianReal 0 (v / 2))).map
    (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ))

/-- For `n <= k`, an `n x k` matrix with i.i.d. circularly symmetric complex Normal entries has
rank `n` almost surely. -/
theorem main : ∀ v : ℝ≥0, v ≠ 0 → ∀ n k : ℕ, n ≤ k →
    ∀ᵐ R ∂(Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin k => complexGaussian v),
      (Matrix.of R).rank = n := by
  sorry

end OMA.S_mo_222496
