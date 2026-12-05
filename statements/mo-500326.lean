import Mathlib

/-!
https://mathoverflow.net/questions/500326

Give coefficient conditions ensuring that every small root of the polynomial
kernel continues analytically along the positive real interval and has a
finite endpoint limit. The polynomial P lists all coefficients, with trailing
zeros allowed. Test each solution inside the unit disk above each real
parameter strictly between zero and one for a nonvanishing partial derivative
in the root variable. This condition is equivalent to analytic sheets covering
every such solution, and guarantees continuation of every bounded root germ.
A Puiseux germ is followed on its positive real determination. The conclusion
even covers continuous bounded root selections there. Each sheet agrees locally
with a holomorphic complex root, tends to zero at the left endpoint, and has
a complex limit at the right endpoint. Ramification at zero is allowed.
The MathOverflow comments clarified the germ convention without giving a criterion.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_500326

open Set Filter Polynomial
open scoped Topology

noncomputable def coefficients (P : ℝ[X]) : ℂ[X] := P.map (algebraMap ℝ ℂ)

def Equation (e : ℕ) (P : ℂ[X]) (z u : ℂ) : Prop := u^e = z * P.eval u

def RegularRoots (e : ℕ) (P : ℂ[X]) : Prop := ∀ t ∈ Ioo (0:ℝ) 1, ∀ u : ℂ,
  ‖u‖ < 1 → Equation e P t u → (e:ℂ)*u^(e-1) - (t:ℂ)*P.derivative.eval u ≠ 0

def Sheet (e : ℕ) (P : ℂ[X]) (b : ℝ → ℂ) : Prop :=
  (∀ t ∈ Ioo (0:ℝ) 1, ‖b t‖ < 1 ∧ Equation e P t (b t) ∧
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (t:ℂ) ∧ (∀ᶠ z in 𝓝 (t:ℂ), Equation e P z (g z)) ∧
      ∀ᶠ r in 𝓝 t, b r = g (r:ℂ)) ∧
  Tendsto b (𝓝[>] (0:ℝ)) (𝓝 0) ∧ ∃ w : ℂ, Tendsto b (𝓝[<] (1:ℝ)) (𝓝 w)

theorem main : ∀ (e : ℕ) (P : ℝ[X]), (∀ i, 0 ≤ P.coeff i) → 0 < P.coeff 0 → P.eval 1 ≤ 1 →
    let Q := coefficients P
    (RegularRoots e Q ↔ ∀ t ∈ Ioo (0:ℝ) 1, ∀ u, ‖u‖ < 1 → Equation e Q t u →
      ∃ b, b t = u ∧ Sheet e Q b) ∧
    (RegularRoots e Q → ∀ δ : ℝ, 0 < δ → ∀ f : ℝ → ℂ, ContinuousOn f (Ioo 0 δ) →
      (∀ t ∈ Ioo 0 δ, Equation e Q t (f t)) →
      (∃ M : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ), ‖f t‖ ≤ M) →
      ∃ b, Sheet e Q b ∧ f =ᶠ[𝓝[>] (0:ℝ)] b) := by
  sorry

end OMA.S_mo_500326
