import Mathlib

/-!
# Logarithmic Voronoi cells of Gaussian models: convexity, and one-dimensional concentration models

Source: https://arxiv.org/abs/2203.01487, Proposition 4 and Corollary 10 (Yulia Alexandr and
Serkan Hoşten, "Logarithmic Voronoi Cells for Gaussian Models")

A (centred) Gaussian model is a set Θ of positive definite m × m real matrices. For a sample
covariance matrix S and sample size n the log-likelihood of Σ is, up to an additive constant,
ℓ_n(Σ, S) = -(n/2) log det Σ - (n/2) tr(S Σ⁻¹). The logarithmic Voronoi cell of Σ ∈ Θ is the
set of positive definite S for which Σ maximises ℓ_n(·, S) over Θ.

* Proposition 4: every logarithmic Voronoi cell is convex.
* Corollary 10: let K be positive definite and let Θ be the one-dimensional linear
  concentration model spanned by K, i.e. the positive definite Σ whose inverse is a real
  multiple of K. For λ > 0 the logarithmic Voronoi cell of Σ = (1/λ) K⁻¹ is exactly the set of
  positive definite S with tr(S K) = m / λ.

Modelling notes: matrices are indexed by `Fin m`; positive definite means `Matrix.PosDef` (so
in particular symmetric); the span of K is `{c • K | c : ℝ}`; the sample size n is a positive
natural number. Both statements are results proved in the paper; no open question or
conjecture about cells of other Gaussian models is stated here.
-/

namespace OMA.S_arxiv_2203_01487

/-- The Gaussian log-likelihood `ℓ_n(Σ, S) = -(n/2) log det Σ - (n/2) tr(S Σ⁻¹)` of the
covariance matrix `Sig` given the sample covariance matrix `S` and sample size `n`. -/
noncomputable def logLik {m : ℕ} (n : ℕ) (Sig S : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  -((n : ℝ) / 2) * Real.log Sig.det - ((n : ℝ) / 2) * (S * Sig⁻¹).trace

/-- The logarithmic Voronoi cell of `Sig` in the model `Θ`: the positive definite `S` such that
`Sig` maximises the log-likelihood `ℓ_n(·, S)` over `Θ`. -/
def logVor {m : ℕ} (n : ℕ) (Θ : Set (Matrix (Fin m) (Fin m) ℝ))
    (Sig : Matrix (Fin m) (Fin m) ℝ) : Set (Matrix (Fin m) (Fin m) ℝ) :=
  {S | S.PosDef ∧ ∀ T ∈ Θ, logLik n T S ≤ logLik n Sig S}

/-- The one-dimensional linear concentration model spanned by `K`: the positive definite
matrices whose inverse (the concentration matrix) lies in the real span of `K`. -/
def concentrationModel {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) :
    Set (Matrix (Fin m) (Fin m) ℝ) :=
  {Sig | Sig.PosDef ∧ ∃ c : ℝ, Sig⁻¹ = c • K}

theorem main : ∀ m n : ℕ, 0 < n →
    (∀ (Θ : Set (Matrix (Fin m) (Fin m) ℝ)) (Sig : Matrix (Fin m) (Fin m) ℝ),
      Θ ⊆ {T | T.PosDef} → Sig ∈ Θ → Convex ℝ (logVor n Θ Sig)) ∧
    (∀ (K : Matrix (Fin m) (Fin m) ℝ) (lam : ℝ), K.PosDef → 0 < lam →
      logVor n (concentrationModel K) ((1 / lam) • K⁻¹) =
        {S | S.PosDef ∧ (S * K).trace = (m : ℝ) / lam}) := by
  sorry

end OMA.S_arxiv_2203_01487
