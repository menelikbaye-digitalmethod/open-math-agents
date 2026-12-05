import Mathlib

/-!
# Compact Zariski-dense subgroups of p-adic groups

Source: https://mathoverflow.net/questions/287044
Credit: @xor2k

The question (MathOverflow 287044) reads:
  Given an algebraic group G defined over a Q_p. It has two topologies: one is induced by the
  p-adic metric, the other is the Zariski topology. Let C be a compact (w.r.t. the p-adic
  topology on G(Q_p)), Zariski-dense subgroup of G(Q_p), must C contain an open compact
  subgroup of G(Q_p)?
  For example, let G be the affine line over Q_p, the question in this case is equivalent to
  whether any infinite compact subgroup of Q_p is of the form p^n Z_p.

What is stated. The post asks about all algebraic groups G over Q_p. Mathlib has no general
theory of algebraic groups over a field, so the general question cannot be stated; `main` is its
instance for the two-dimensional split torus G = G_m x G_m, for every prime p: every compact,
Zariski-dense subgroup C of G(Q_p) contains an open compact subgroup of G(Q_p). For the additive
group (the affine line), the example of the post, the answer is yes (an infinite compact
subgroup of Q_p is a nonzero closed Z_p-submodule, hence of the form p^n Z_p); that case is not
stated. Answers of the page were not available (data dump of April 2024; later answers and
edits were not seen).

Conventions:
* G(Q_p) for G = G_m x G_m is the group `ℚ_[p]ˣ × ℚ_[p]ˣ` with Mathlib's topology on units (it
  coincides with the subspace topology of the plane, `Units.isEmbedding_val₀`) and the product
  topology; this is the p-adic topology of the question.
* Zariski dense: no nonzero polynomial in two variables with coefficients in ℚ_[p]
  (`MvPolynomial (Fin 2) ℚ_[p]`) vanishes at every point of C. Density in the torus (the plane
  minus the two axes, coordinate ring the Laurent polynomials) is the same condition, since a
  Laurent polynomial times a suitable monomial is a polynomial and the monomial has no zero on
  the torus; density in G(Q_p) with the induced Zariski topology is also the same, since Q_p is
  infinite and a polynomial vanishing on all of G(Q_p) is zero. The form with f = 0 is the
  strongest form of the hypothesis and so gives the weakest claim.
* An open compact subgroup is a subgroup U that is open and compact (an open subgroup inside a
  compact C is automatically compact, being closed).
* The prime p is universally quantified, as in the question (any Q_p).
-/

namespace OMA.S_mo_287044

/-- Zariski density of a set `C` of points of the torus `ℚ_[p]ˣ × ℚ_[p]ˣ`: every polynomial in
two variables over `ℚ_[p]` that vanishes at every point of `C` is the zero polynomial. -/
def ZariskiDense (p : ℕ) [Fact p.Prime] (C : Set (ℚ_[p]ˣ × ℚ_[p]ˣ)) : Prop :=
  ∀ f : MvPolynomial (Fin 2) ℚ_[p],
    (∀ c ∈ C, MvPolynomial.eval ![(c.1 : ℚ_[p]), (c.2 : ℚ_[p])] f = 0) → f = 0

/-- The question for G = G_m x G_m: every compact (p-adic topology), Zariski-dense subgroup of
`G(ℚ_[p]) = ℚ_[p]ˣ × ℚ_[p]ˣ` contains an open compact subgroup of `G(ℚ_[p])`. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime] (C : Subgroup (ℚ_[p]ˣ × ℚ_[p]ˣ)),
    IsCompact (C : Set (ℚ_[p]ˣ × ℚ_[p]ˣ)) → ZariskiDense p (C : Set _) →
    ∃ U : Subgroup (ℚ_[p]ˣ × ℚ_[p]ˣ),
      IsOpen (U : Set (ℚ_[p]ˣ × ℚ_[p]ˣ)) ∧ IsCompact (U : Set (ℚ_[p]ˣ × ℚ_[p]ˣ)) ∧ U ≤ C := by
  sorry

end OMA.S_mo_287044
