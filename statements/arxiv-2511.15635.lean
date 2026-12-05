import Mathlib

/-!
# A product over a set of primes of positive regular density tends to zero

Source: https://arxiv.org/abs/2511.15635 (Maleeha Khawaja, Samir Siksek, New Algebraic Points on
Curves, Lemma 16 (label lem:prod), with regular density as defined at the start of Section 2,
following Serre)

> Let R = {p_1, p_2, p_3, ...} be a set of primes having regular density > 0. Let f, g be monic
> polynomials with coefficients in ℝ, with deg(g) = deg(f) + 1, and suppose g(p_i) ≠ 0 for all i.
> Then lim_{k → ∞} prod_{i=1}^k (1 - f(p_i)/g(p_i)) = 0.

The definition used (following Serre): a set P of primes is regular of density α > 0 if, for
Re(s) > 1, sum_{p ∈ P} 1/p^s = α · log(1/(s - 1)) + θ(s), where θ extends to a holomorphic
function on Re(s) ≥ 1.

What is stated: exactly this lemma. The set R is given by an injective enumeration
`p : ℕ → ℕ` (R = range p, every p i prime); the lemma is stated for every such enumeration (not
only the increasing one), which includes the paper's p_1, p_2, p_3, ....

Conventions:
* Indices start at 0: the partial product prod_{i=1}^k is `∏ i ∈ Finset.range k`, with p_(i+1)
  written `p i`; the limit is `Filter.Tendsto ... Filter.atTop (nhds 0)`.
* `IsRegularOfDensity P α`: 0 < α, P consists of primes, and there are a function θ : ℂ → ℂ and an
  open set U ⊇ {s : Re s ≥ 1} such that θ is complex differentiable on U and, for all s with
  Re s > 1, the sum over P of p^(-s) (`tsum` over the subtype, `Complex.cpow`) equals
  α · log(1/(s - 1)) + θ(s), with the principal branch `Complex.log`.
* f, g : `Polynomial ℝ`, monic, with `g.natDegree = f.natDegree + 1`; f(p_i) is
  `f.eval (p i : ℝ)`.
-/

namespace OMA.S_arxiv_2511_15635

open Filter

/-- Serre's notion: the set `P` of primes is regular of density `α > 0`. -/
def IsRegularOfDensity (P : Set ℕ) (α : ℝ) : Prop :=
  0 < α ∧ (∀ q ∈ P, q.Prime) ∧
    ∃ θ : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ {s : ℂ | 1 ≤ s.re} ⊆ U ∧ DifferentiableOn ℂ θ U ∧
      ∀ s : ℂ, 1 < s.re →
        ∑' q : P, ((q : ℕ) : ℂ) ^ (-s) = (α : ℂ) * Complex.log (1 / (s - 1)) + θ s

theorem main : ∀ (p : ℕ → ℕ), Function.Injective p →
    (∃ α : ℝ, 0 < α ∧ IsRegularOfDensity (Set.range p) α) →
    ∀ f g : Polynomial ℝ, f.Monic → g.Monic → g.natDegree = f.natDegree + 1 →
      (∀ i, g.eval (p i : ℝ) ≠ 0) →
      Tendsto (fun k : ℕ => ∏ i ∈ Finset.range k, (1 - f.eval (p i : ℝ) / g.eval (p i : ℝ)))
        atTop (nhds 0) := by
  sorry

end OMA.S_arxiv_2511_15635
