import Mathlib

/-!
# Equation in epidemic SIR model with the influence of vaccinations

Source: https://mathoverflow.net/questions/438689
Credit: @xor2k

The question (MathOverflow 438689) quotes a model from a source:
  Concurrent Vaccination In contrast to the previous vaccination scenario we now assume that
  public health steps up only at the onset of an outbreak,
    S' = -beta S I / N - psi(S, I),  I' = beta S I / N - alpha I,  R' = alpha I + psi(S, I).
  [...] On the other hand, if we assume psi(S, I) = psi S, then the point (0,0,1) attracts all
  solutions. At the end we have a balance between infected and susceptible of the form
    alpha int_0^infty I(t) dt = psi int_0^infty S(t) dt
  According to the last equation there shall be a balance between infected and susceptible, but
  I just can't figure out why.

What is stated: the balance identity, for every solution on the half line t >= 0 of the model
with psi(S, I) = psi S, as a general law of the model.

Reading choices:
* The population is normalized, N = 1, as the attracting point (0,0,1) of the quote shows;
  the infection term is therefore beta S I.
* The parameters alpha, beta, psi are positive reals.
* A solution is a triple of real functions with the derivatives of the system at every t >= 0
  (two-sided derivatives of functions defined on all reals), nonnegative for t >= 0, with
  S + I + R = 1 at time 0, converging to (0, 0, 1) as t tends to infinity (the quoted
  attraction), and with S and I integrable on (0, infinity), so that both integrals of the
  balance are genuine improper integrals. These hypotheses only weaken the claim.

The answer on the page (score 2) integrates R' and obtains
alpha int I + psi int S = 1 when R(0) = 0, and says that this is not the quoted equation.
The page was seen in the data dump of April 2024; later answers and edits were not seen.
-/

namespace OMA.S_mo_438689

/-- `(S, I, R)` solves the model with `ψ(S, I) = ψ S` and `N = 1` on `t ≥ 0`, stays
nonnegative, starts with total population 1, tends to `(0, 0, 1)` and has integrable `S`
and `I` on `(0, ∞)`. -/
def IsAdmissibleSolution (α β ψ : ℝ) (S I R : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, 0 ≤ t →
    HasDerivAt S (-β * S t * I t - ψ * S t) t ∧
    HasDerivAt I (β * S t * I t - α * I t) t ∧
    HasDerivAt R (α * I t + ψ * S t) t) ∧
  (∀ t : ℝ, 0 ≤ t → 0 ≤ S t ∧ 0 ≤ I t ∧ 0 ≤ R t) ∧
  S 0 + I 0 + R 0 = 1 ∧
  Filter.Tendsto (fun t => (S t, I t, R t)) Filter.atTop (nhds ((0 : ℝ), (0 : ℝ), (1 : ℝ))) ∧
  MeasureTheory.IntegrableOn S (Set.Ioi 0) ∧
  MeasureTheory.IntegrableOn I (Set.Ioi 0)

/-- The quoted balance: for every admissible solution,
`α ∫₀^∞ I(t) dt = ψ ∫₀^∞ S(t) dt`. -/
theorem main : ∀ α β ψ : ℝ, 0 < α → 0 < β → 0 < ψ → ∀ S I R : ℝ → ℝ,
    IsAdmissibleSolution α β ψ S I R →
    α * ∫ t in Set.Ioi (0 : ℝ), I t = ψ * ∫ t in Set.Ioi (0 : ℝ), S t := by
  sorry

end OMA.S_mo_438689
