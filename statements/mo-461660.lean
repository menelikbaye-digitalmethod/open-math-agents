import Mathlib

/-!
# The squared-log variable-exponent norm identity

Source: https://mathoverflow.net/questions/461660 (matilda, CC BY-SA 4.0).
We take the positive measure exp(1) δ₀ + δ₁ on the real line and the smooth
multiplication operator A f(x) = (1-x) f(x). The evolving values at the
atoms are (exp(-t) a,b). Every pair of nonnegative initial values is
realized by the smooth nonnegative function a(1-x)^2+b x^2. Values at
the atoms determine every integral used here. Terms at zero have
their continuous weighted value 0. Write z=1/s, so 0<z<1 gives s>1.

On the first fixed trajectory, the time and exponent determine the
whole state. A universal instantaneous primitive must in particular
work for any locally affine z with slope v. For the operator question
we fix z(t)=1/2+t and evaluate at time 0. A functional of the full
scalar norm curve includes every differential operator acting on it.
-/

open Real
namespace OMA.S_mo_461660
noncomputable section

/-- The mass integral of u^s at the two atoms, with z=1/s. -/
def mass (a b z : ℝ) : ℝ := exp 1 * a^(1/z) + b^(1/z)

/-- The L^s norm for the measure exp(1) δ₀+δ₁. -/
def ynorm (a b z : ℝ) : ℝ := (mass a b z)^z

/-- The expression on the right of the question, written using the
normalized u^s weights. The generator has values 1 and 0 at the atoms.
The exponent derivative is s'/s = -v/z where v=z'. -/
def prescribed (a b z v : ℝ) : ℝ :=
  let Y := ynorm a b z
  let w := exp 1 * a^(1/z) / mass a b z
  Y * ((-v/z) * (w * (log (a/Y))^2 + (1-w) * (log (b/Y))^2) - w)


/-- Times for which z(t)=1/2+t corresponds to a finite norm exponent s>1. -/
abbrev Times := Set.Ioo (-(1/2:ℝ)) (1/2:ℝ)

/-- The original two existence questions both have counterexamples.
The first assertion allows any differentiable instantaneous expression,
including explicit dependence on t and the exponent. The second allows
any functional of the entire norm curve on an open interval about 0. -/
theorem main :
    (¬ ∃ X : ℝ → ℝ → ℝ, ∀ t z v : ℝ, z ∈ Set.Ioo (0:ℝ) 1 →
      HasDerivAt (fun τ => X τ (z+v*(τ-t))) (prescribed (exp (-t)) 0 z v) t) ∧
    (¬ ∃ L : (Times → ℝ) → ℝ, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a+b →
      L (fun τ => ynorm (exp (-(τ:ℝ))*a) b (1/2+(τ:ℝ))) = prescribed a b (1/2) 1) := by
  sorry

end
end OMA.S_mo_461660
