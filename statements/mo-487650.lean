import Mathlib

/-!
# Uniqueness of sparse exponential series vanishing on an interval

Source: https://mathoverflow.net/questions/487650 (Xiao P. Lee, 2025-02-11; CC BY-SA).
Credit: @Toolbloxindex

Let $A \subseteq \mathbb R$ be discrete with
$\limsup_{r \to \infty}|A \cap [-r,r]|/(2r)=0$, and let $(c_a)_{a\in A}$ belong to
$\ell^2(A)$.
If the series
$$
S(x) = \sum_{a \in A} c_a e^{iax}
$$
satisfies $S(x) = 0$ for all $x$ in some interval $I$, does it follow that $c_a=0$ for all $a$?

Conventions: Frequencies and radii are real and coefficients are complex, indexed by the
subtype of $A$ with `DiscreteTopology` for its subspace topology. The counting intervals
are closed and centered at zero. The limsup is taken at infinity on the positive reals
using `Filter.limsup` and `Set.encard` converted to `ENNReal`. An infinite intersection
counts as infinite. Square summability uses `Memℓp` with exponent 2. Following the
author's comment, the sum is a `TemperedDistribution`. For each complex `SchwartzMap`,
`HasSum` expresses convergence of the net of finite partial sums paired by Lebesgue
integration. The term `Complex.exp` uses the phase $iax$. Vanishing is tested on all
Schwartz functions whose topological support `tsupport` is compact and contained in an
open interval with finite real endpoints $l < u$. Every interval of positive length
contains such an open subinterval.

Not stated here: The pointwise and separation variants in the comments, and the answer's
sufficient condition involving uniform upper density and discussion of Paley–Wiener
completeness.
-/

namespace OMA.S_mo_487650

/-- The extended count in the closed interval of radius `r`, divided by its length. -/
noncomputable def centeredCountingRatio (A : Set ℝ) (r : Set.Ioi (0 : ℝ)) : ENNReal :=
  (A ∩ Set.Icc (-(r : ℝ)) (r : ℝ)).encard.toENNReal / ENNReal.ofReal (2 * (r : ℝ))

/-- The distributional sum of the exponentials, tested on every Schwartz function. -/
def HasExponentialSum {A : Set ℝ} (c : A → ℂ) (S : TemperedDistribution ℝ ℂ) : Prop :=
  ∀ φ : SchwartzMap ℝ ℂ,
    HasSum
      (fun a : A => ∫ x : ℝ, c a * Complex.exp (Complex.I * (a.val : ℂ) * (x : ℂ)) * φ x)
      (S φ)

/-- A distribution vanishes on an open set if it kills every test supported compactly in it. -/
def VanishesOn (S : TemperedDistribution ℝ ℂ) (U : Set ℝ) : Prop :=
  ∀ φ : SchwartzMap ℝ ℂ, ((IsCompact (tsupport φ) ∧ tsupport φ ⊆ U) → S φ = 0)

theorem main :
    ∀ (A : Set ℝ) (_ : DiscreteTopology A)
      (_ : Filter.limsup (centeredCountingRatio A) Filter.atTop = 0)
      (c : A → ℂ) (_ : Memℓp c 2)
      (_ : ∃ S : TemperedDistribution ℝ ℂ,
        HasExponentialSum c S ∧ ∃ l u : ℝ, l < u ∧ VanishesOn S (Set.Ioo l u))
      (a : A), c a = 0 := by sorry

end OMA.S_mo_487650
