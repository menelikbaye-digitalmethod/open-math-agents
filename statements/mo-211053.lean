import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Continued fractions and modular forms

Source: https://mathoverflow.net/questions/211053

For complex $t$, set $q=e^{2\pi i t}$ and interpret $q^r$ as
$e^{2\pi i t r}$. Ramanujan's octic continued fraction at $2t$ has
initial numerator $\sqrt{2}\,q^{1/4}$, first denominator $1$, and successive
inner numerators and denominators $q^{2j}$ and $1+q^{2j}$ for $j\ge 1$.
The proposed fraction has initial numerator $2q^{1/2}$, denominators
$1-q^{2k+1}$ for $k\ge 0$, and inner numerators $q^j(1+q^j)^2$ for
$j\ge 1$. For every $|q|<1$, both fractions converge to finite limits,
and the proposed fraction converges to the square of the octic value.
-/

namespace OMA.S_mo_211053

open Filter Topology

/-- Continuant pair for the denominator fraction from index `k` through index
`k + n`. The coefficient `a k` multiplies the reciprocal of the tail
starting at `k + 1`. -/
noncomputable def continuants (a b : ℕ → ℂ) (k : ℕ) : ℕ → ℂ × ℂ
  | 0 => (b k, 1)
  | n + 1 =>
    let (p, d) := continuants a b (k + 1) n
    (b k * p + a k * d, p)

/-- The quotient of continuants converges to a finite value. Eventual
nonvanishing of the denominator makes the limit independent of how division
at a pole is represented in Lean. -/
def HasContinuedFractionValue (c : ℂ) (a b : ℕ → ℂ) (value : ℂ) : Prop :=
  (∀ᶠ n in atTop, (continuants a b 0 n).1 ≠ 0) ∧
    Tendsto (fun n => c * (continuants a b 0 n).2 / (continuants a b 0 n).1)
      atTop (𝓝 value)

noncomputable def nome (t : ℂ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

def OcticValue (t u : ℂ) : Prop :=
  let x := nome t ^ 2
  HasContinuedFractionValue
    ((Real.sqrt 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t / 4))
    (fun k => x ^ (k + 1)) (fun k => if k = 0 then 1 else 1 + x ^ k) u

def ProposedValue (t v : ℂ) : Prop :=
  let q := nome t
  HasContinuedFractionValue
    (2 * Complex.exp (2 * Real.pi * Complex.I * t / 2))
    (fun k => q ^ (k + 1) * (1 + q ^ (k + 1)) ^ 2) (fun k => 1 - q ^ (2 * k + 1)) v

theorem main : ∀ t : ℂ, ‖nome t‖ < 1 →
    ∃ u : ℂ, OcticValue t u ∧ ProposedValue t (u ^ 2) := by sorry

end OMA.S_mo_211053
