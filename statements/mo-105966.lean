import Mathlib

/-!
# Van der Poorten: algebraicity of a rational diagonal from its reductions modulo p

Source: https://mathoverflow.net/questions/105966
Credit: Sudharsan Rajendiran

Van der Poorten (Power series representing algebraic functions, Sem. Th. Nombres Paris 1990-91)
conjectured, as quoted in the question: if a power series `f` over the rationals is the complete
diagonal of a rational power series in several variables, then `f` is algebraic over `ℚ(X)` if and
only if, for almost every prime `p`, its reduction modulo `p` is algebraic over `𝔽_p(X)` of degree
bounded independently of `p`. The question (unanswered) asks for results in this direction; we
state the conjecture itself.

Conventions:
* A rational power series in `k` variables is `P * Q⁻¹` in `MvPowerSeries (Fin k) ℚ` with
  polynomials `P, Q` and `Q(0) ≠ 0`; its complete diagonal is `∑ₙ c(n,…,n) Xⁿ`.
* `g` is algebraic of degree at most `d` over `K(X)` iff some nonzero `F ∈ K[X][Y]` with
  `deg_Y F ≤ d` satisfies `F(X, g) = 0` (clear denominators of the minimal polynomial).
* Reduction modulo `p` is coefficientwise `a/b ↦ a · b⁻¹` in `ZMod p`; on the right-hand side we
  also require that `p` divides no denominator of a coefficient of `f`. This holds automatically for
  all but finitely many `p` when `f` is a rational diagonal, so it only makes the reduction meaningful.
* For almost every prime: for all primes `p > N`, for some `N`.
-/

namespace OMA.S_mo_105966

/-- The complete diagonal of a power series in `k` variables. -/
noncomputable def diag {k : ℕ} (F : MvPowerSeries (Fin k) ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun _ => n) F

/-- `f` is the complete diagonal of a rational power series `P / Q` with `Q(0) ≠ 0`. -/
def IsRationalDiagonal (f : PowerSeries ℚ) : Prop :=
  ∃ (k : ℕ) (P Q : MvPolynomial (Fin k) ℚ), MvPolynomial.constantCoeff Q ≠ 0 ∧
    f = diag ((P : MvPowerSeries (Fin k) ℚ) * (Q : MvPowerSeries (Fin k) ℚ)⁻¹)

/-- `g` is algebraic over `K(X)` of degree at most `d`. -/
def AlgDegLE (K : Type) [CommRing K] (g : PowerSeries K) (d : ℕ) : Prop :=
  ∃ F : Polynomial (Polynomial K), F ≠ 0 ∧ F.natDegree ≤ d ∧
    (F.map (Polynomial.coeToPowerSeries.ringHom)).eval g = 0

/-- Coefficientwise reduction of a rational power series modulo `p`. -/
noncomputable def red (p : ℕ) (f : PowerSeries ℚ) : PowerSeries (ZMod p) :=
  PowerSeries.mk fun n =>
    ((PowerSeries.coeff n f).num : ZMod p) * ((PowerSeries.coeff n f).den : ZMod p)⁻¹

theorem main :
    ∀ f : PowerSeries ℚ, IsRationalDiagonal f →
      ((∃ d : ℕ, AlgDegLE ℚ f d) ↔
        ∃ d N : ℕ, ∀ p : ℕ, p.Prime → N < p →
          (∀ n : ℕ, ¬ p ∣ (PowerSeries.coeff n f).den) ∧ AlgDegLE (ZMod p) (red p f) d) := by
  sorry

end OMA.S_mo_105966
