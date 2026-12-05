import Mathlib

/-!
# Weights are additive (minus one) under multiplication (Proposition 2)

Source: arXiv:1806.11024, Jonathan Elmer, "Modular covariants of cyclic groups of order p",
Proposition 2.

This file formalizes a PROVEN result of the paper (Proposition 2), not the catalogue's open
conjecture. The catalogue sentence is: "We conjecture that a similar set of covariants generates
$k[V,W]^G$ freely over a homogeneous system of parameters for $k[V]^G$ when $W$ has arbitrary
dimension."

Setting of the paper (verbatim). "Let G be a cyclic group of order p, let k be a field of
characteristic p [...] We fix a generator σ of G." "The operator ∆ = σ − 1 ∈ kG will play a major
role in our exposition. ∆ is a σ-twisted derivation on k[V]; that is, it satisfies the formula
∆(fg) = f∆(g) + ∆(f)σ(g) for all f, g ∈ k[V]." "For any f ∈ k[V] we define the weight of f:
wt(f) = min{i > 0 : ∆^i(f) = 0}."

Proposition 2 (verbatim). "Let f, g ∈ k[V] with wt(f) + wt(g) − 1 ≤ p. Then
wt(fg) = wt(f) + wt(g) − 1."

Translation choices:
* `k[V]` is the polynomial ring `MvPolynomial (Fin m) k` (coordinates `x_1, ..., x_m` of an
  `m`-dimensional `V`), `k` a field of characteristic the prime `p`.
* `σ` is ANY `k`-algebra automorphism of `k[V]` (the paper's `σ` is the automorphism induced by a
  generator of `G` acting linearly on `V`; allowing every algebra automorphism only strengthens
  the statement), and `∆ h = σ h − h`, iterated as `(fun h => σ h - h)^[i]`.
* `wt(f) = d` is written `IsLeast {i | 0 < i ∧ ∆^i f = 0} d` (so the hypotheses also say the
  weights exist; the conclusion says `wt(fg)` exists and equals `d + e − 1`).
* Added hypothesis `f ≠ 0`, `g ≠ 0`: it is necessary. For `f = 0` one has `wt(0) = 1`, and for any
  `g` with `wt(g) = e ≥ 2` and `e ≤ p` the paper's formula would give `wt(0 · g) = e`, whereas
  `wt(0) = 1`. (E.g. `p = 2`, `m = 2`, `σ` swapping `x_1, x_2`, `g = x_1`: `wt(g) = 2`.) The
  paper's proof uses `∆^{wt(f)−1}(f) ≠ 0`, which holds exactly when `f ≠ 0`.
-/

namespace OMA.S_arxiv_1806_11024

/-- Proposition 2 of arXiv:1806.11024. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (m : ℕ)
    (σ : MvPolynomial (Fin m) k ≃ₐ[k] MvPolynomial (Fin m) k)
    (f g : MvPolynomial (Fin m) k) (d e : ℕ),
    f ≠ 0 → g ≠ 0 →
    IsLeast {i | 0 < i ∧ (fun h => σ h - h)^[i] f = 0} d →
    IsLeast {i | 0 < i ∧ (fun h => σ h - h)^[i] g = 0} e →
    d + e - 1 ≤ p →
    IsLeast {i | 0 < i ∧ (fun h => σ h - h)^[i] (f * g) = 0} (d + e - 1) := by
  sorry

end OMA.S_arxiv_1806_11024
