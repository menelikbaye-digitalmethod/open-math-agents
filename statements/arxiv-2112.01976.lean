import Mathlib

/-!
# The Gini-mean generator `g_{p,q}` in the nonconcave quadrant (Lemma 3.1)

Source: arXiv:2112.01976, Zsolt Páles and Paweł Pasteczka, "Estimating the Hardy constant of
nonconcave Gini means", Lemma 3.1.

This file formalizes a PROVEN result of the paper (Lemma 3.1), not the catalogue's open
question. The catalogue sentence is: "The determination Hardy constant for nonconcave Gini means is
still an open problem."

Definition (Section 2.2 of the paper). For `p, q ∈ ℝ`, `g_{p,q} : ℝ₊ → ℝ` is
`g_{p,q}(t) = (t^p - t^q)/(p - q)` if `p ≠ q`, and `g_{p,q}(t) = t^p ln t` if `p = q`.

Lemma 3.1 (verbatim). "Let `p, q ∈ (−∞, 0)`. Then
 (i) `g_{p,q}` has a global maximum at `τ_{p,q} ∈ (1, ∞)`, where
     `τ_{p,q} := (p/q)^{1/(q−p)}` if `p ≠ q`, and `τ_{p,q} := e^{−1/p}` if `p = q`;
 (ii) `sign(g_{p,q}(t)) = sign(t − 1)` for all `t ∈ ℝ₊`;
 (iii) `g_{p,q}` restricted to the interval `(0, τ_{p,q})` is strictly increasing and concave."

Translation choices:
* `ℝ₊` is the open half-line `(0, ∞)` (`Set.Ioi 0`); powers are real powers `Real.rpow`.
* "global maximum at `τ`" is `IsMaxOn g (Set.Ioi 0) τ` together with `τ ∈ (1, ∞)`.
* "sign" is `SignType.sign` on `ℝ`.
-/

namespace OMA.S_arxiv_2112_01976

/-- The generator of the Gini mean `G_{p,q}`: `(t^p - t^q)/(p - q)` for `p ≠ q`, `t^p ln t` for `p = q`. -/
noncomputable def g (p q t : ℝ) : ℝ :=
  if p = q then t ^ p * Real.log t else (t ^ p - t ^ q) / (p - q)

/-- The point `τ_{p,q}`: `(p/q)^{1/(q-p)}` for `p ≠ q`, `e^{-1/p}` for `p = q`. -/
noncomputable def τ (p q : ℝ) : ℝ :=
  if p = q then Real.exp (-1 / p) else (p / q) ^ (1 / (q - p))

/-- Lemma 3.1 of arXiv:2112.01976. -/
theorem main : ∀ p q : ℝ, p < 0 → q < 0 →
    (1 < τ p q ∧ IsMaxOn (g p q) (Set.Ioi 0) (τ p q)) ∧
    (∀ t : ℝ, 0 < t → SignType.sign (g p q t) = SignType.sign (t - 1)) ∧
    (StrictMonoOn (g p q) (Set.Ioo 0 (τ p q)) ∧ ConcaveOn ℝ (Set.Ioo 0 (τ p q)) (g p q)) := by
  sorry

end OMA.S_arxiv_2112_01976
