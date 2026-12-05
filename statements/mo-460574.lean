import Mathlib

/-!
# Joint lower semicontinuity of the Rényi divergence in all three arguments

Source: https://mathoverflow.net/questions/460574
Credit: @xor2k

The question (MathOverflow 460574, tags it.information-theory, information-geometry) reads:
  Let X be a standard Borel space (I'm already interested in the case where X is finite, i.e.,
  X = {1, ..., n}). Let P, Q be probability measures on X such that P << Q. Then the Rényi
  divergence is defined as
    D_alpha(P,Q) = 1/(alpha-1) log int_X (dP/dQ)^alpha dQ,   alpha > 0.
  It is well-known that
  - D_alpha(P,Q) is jointly lower semicontinuous in P and Q (w.r.t. the weak topology) for all
    alpha > 0
  - D_alpha(P,Q) is continuous in alpha in (a,b) for fixed P,Q if dP/dQ in L^alpha(X,dQ) for all
    alpha in (a,b) (which holds for all a=0, b=infinity if X is finite).
  My question is: Is D_alpha(P,Q) jointly lower semicontinuous in all three arguments
  (alpha,P,Q)?
  Edit: Actually, it suffices to show this for X finite. Indeed, the general case then follows
  from Theorem 10 in this review paper [https://arxiv.org/abs/1206.2459v2] by van Erven and
  Harremoës, which states that D_alpha(P,Q) = sup_P D_alpha(P_|P, Q_|P) where the supremum is
  over finite partitions of X [...]. If we assume lower semicontinuity to be known for finite X,
  then (alpha,P,Q) -> D_alpha(P_|P, Q_|P) is lower semicontinuous for each partition. Now, since
  lower semicontinuous functions are closed under pointwise suprema, it would follow that
  D_alpha(P,Q) is lower semicontinuous in (alpha,P,Q) as well.

What is stated: the answer YES for X finite, the case to which the asker reduces the question
(the edit: it suffices to show this for X finite). `main` says that for every n the map
(alpha, P, Q) -> D_alpha(P,Q) is lower semicontinuous on (0, infinity) x Delta x Delta, where
Delta is the set of probability vectors on Fin n. The reduction of the general case to the finite
case (Theorem 10 of van Erven and Harremoës) is the asker's own argument and is not stated.

Reading choices.
* X = Fin n. A probability measure is its vector of point masses, a point of
  `stdSimplex ℝ (Fin n)` (entries nonnegative, sum 1). On a finite set the weak topology is the
  topology of coordinatewise convergence, the one `Fin n → ℝ` carries. alpha is a real number
  with the usual topology, and the triples carry the product topology.
* Range of alpha: exactly alpha > 0, as in the post (`Set.Ioi 0`). The orders 0 and infinity of
  the cited paper are not part of the question and are not stated. (At alpha = 0 the claim would
  fail for the usual D_0 = -log Q(p > 0): with Q uniform on two points, P_k = (1 - 1/k, 1/k) and
  alpha_k = 1/k one has D_{alpha_k}(P_k, Q) -> 0 < log 2 = D_0((1,0), Q).)
* The formula. On a finite set with P << Q the integral of (dP/dQ)^alpha dQ is the sum of
  p_i^alpha q_i^(1-alpha) over the i with q_i > 0; `powerSum` is the sum over all i of
  `p i ^ alpha * q i ^ (1 - alpha)` with Mathlib's real powers, for which 0 ^ x = 0 when x ≠ 0, so
  the terms with q_i = 0 (and then p_i = 0) vanish and the two sums agree. log is the natural
  logarithm `Real.log` (another base rescales D by a positive constant).
* alpha = 1. The displayed formula is 0/0 there, and the post says for all alpha > 0. The order 1
  is read in the standard way (as in the cited paper, where the order 1 is defined as the limit
  and shown to be the Kullback-Leibler divergence): D_1 is the Kullback-Leibler divergence, the sum of p_i log(p_i / q_i) (terms with p_i = 0 vanish), which
  is the limit of D_alpha as alpha -> 1. With any other finite value at alpha = 1 the question
  would have no sensible form.
* Values and the pairs with P not << Q. The post defines D only for P << Q, where every value is
  a real number. The statement takes all pairs (P, Q), with values in the extended reals `EReal`
  and the conventions of the cited paper (its definition for finite sample spaces, where
  p^alpha q^(1-alpha) is read with 0/0 = 0 and x/0 = infinity for x > 0): for alpha < 1 the formula is used whenever P and Q have a common atom (the sum is then
  positive) and D = +infinity when they are mutually singular (the sum is 0); for alpha >= 1,
  D = +infinity when P is not << Q. This is the stronger of the two faithful readings: lower
  semicontinuity on the larger set implies lower semicontinuity of the restriction to the
  triples with P << Q in the subspace topology (`LowerSemicontinuousOn.mono`), which is the
  literal reading of the post, and on those triples `renyiDiv` is the post's formula. The other
  convention one might think of, D = +infinity whenever P is not << Q for every alpha, is not the
  one of the cited paper, and with it the claim is false already for fixed alpha < 1 at points
  with P not << Q: P = (1/2, 1/2), Q_k = (1/k, 1 - 1/k) -> Q = (0, 1) has
  D_{1/2}(P, Q_k) -> log 2. That contradicts the first fact the post calls well-known (the
  lower semicontinuity theorem of the cited paper is for all pairs), so it is not the intended
  reading.
* Lower semicontinuous: Mathlib's `LowerSemicontinuousOn f s`, that is, for every x in s and
  every y < f x one has y < f x' for all x' in s near x. Equivalently, f x is at most the lower
  limit of f along every sequence in s converging to x.

Where it is settled: the copy of the page used (public data dump of April 2024) has no answers;
later answers and edits were not seen. Before formalizing, the claim was tested numerically with
this definition (random points with zero masses, alpha_0 in {0.3, 0.5, 0.75, 1, 1.5, 2, 3},
minima over shrinking neighbourhoods, and explicit families at alpha -> 1 from both sides).
-/

namespace OMA.S_mo_460574

/-- The sum over `i` of `p_i ^ α * q_i ^ (1 - α)` (real powers, with `0 ^ x = 0` for `x ≠ 0`).
For `P ≪ Q` this is the integral of `(dP/dQ) ^ α` with respect to `Q`. -/
noncomputable def powerSum {n : ℕ} (α : ℝ) (p q : Fin n → ℝ) : ℝ :=
  ∑ i, p i ^ α * q i ^ (1 - α)

/-- The Rényi divergence of order `α > 0` of the probability vectors `p`, `q` on `Fin n`, as an
extended real number.
* `α < 1`: `log (powerSum α p q) / (α - 1)` if `p` and `q` have a common atom, `+∞` otherwise.
* `α = 1`: the Kullback-Leibler divergence `∑ p_i log (p_i / q_i)` if `P ≪ Q`, `+∞` otherwise.
* `α > 1`: `log (powerSum α p q) / (α - 1)` if `P ≪ Q`, `+∞` otherwise.
Here `P ≪ Q` means that `q i = 0` implies `p i = 0`. -/
noncomputable def renyiDiv {n : ℕ} (α : ℝ) (p q : Fin n → ℝ) : EReal :=
  if α < 1 then
    if ∃ i, p i ≠ 0 ∧ q i ≠ 0 then ((1 / (α - 1) * Real.log (powerSum α p q) : ℝ) : EReal) else ⊤
  else if ∀ i, q i = 0 → p i = 0 then
    if α = 1 then ((∑ i, p i * Real.log (p i / q i) : ℝ) : EReal)
    else ((1 / (α - 1) * Real.log (powerSum α p q) : ℝ) : EReal)
  else ⊤

/-- On a finite set the Rényi divergence is jointly lower semicontinuous in the order `α > 0`
and the two probability vectors. -/
theorem main : ∀ n : ℕ,
    LowerSemicontinuousOn
      (fun x : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => renyiDiv x.1 x.2.1 x.2.2)
      (Set.Ioi (0 : ℝ) ×ˢ (stdSimplex ℝ (Fin n) ×ˢ stdSimplex ℝ (Fin n))) := by
  sorry

end OMA.S_mo_460574
