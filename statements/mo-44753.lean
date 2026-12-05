import Mathlib

/-!
# Is evaluating limits with dual numbers sound?

Source: https://mathoverflow.net/questions/44753

An expression in one complex variable uses constants, addition, negation,
multiplication, division, exponential, and the principal logarithm. Evaluate
it using complex dual numbers at the infinitesimal ε. Ordinary dual division
requires an invertible denominator. The extra rule for a quotient of two
infinitesimals sets (a ε)/(b ε) to the constant a/b when b is nonzero.
The question asks whether the standard part of a successful evaluation is the
complex limit at zero under its restrictions on logarithms and nested quotients.

Formalization notes:
* `Expr.eval` interprets the expression in ℂ. `Expr.DefinedAt` checks the
  ordinary domain with the logarithm taken off its branch cut. The theorem
  includes eventual membership in this domain so default values at a bad
  logarithm or a zero denominator play no role in the limit.
* `DualEval e a b used` means the evaluation returns a + b ε. The constructors
  use the coefficient arithmetic modulo ε². The Boolean `used` marks use of
  the extra quotient rule anywhere in a subtree. That rule requires both
  operands to have mark false, implementing the prohibition on nesting it
  inside another use of the rule. Ordinary division is allowed around it.
* `Complex.slitPlane` is the complement of the nonpositive real axis, as
  required for each standard part to which the dual logarithm is applied.

`main` asserts that every permitted evaluation gives the correct limit.
A disproof would give a permitted expression for which that conclusion fails.
-/

namespace OMA.S_mo_44753

open Filter
open scoped Topology

inductive Expr where
  | var
  | const (c : ℂ)
  | add (f g : Expr)
  | neg (f : Expr)
  | mul (f g : Expr)
  | div (f g : Expr)
  | exp (f : Expr)
  | log (f : Expr)

noncomputable def Expr.eval : Expr → ℂ → ℂ
  | .var, z => z
  | .const c, _ => c
  | .add f g, z => f.eval z + g.eval z
  | .neg f, z => - f.eval z
  | .mul f g, z => f.eval z * g.eval z
  | .div f g, z => f.eval z / g.eval z
  | .exp f, z => Complex.exp (f.eval z)
  | .log f, z => Complex.log (f.eval z)

def Expr.DefinedAt : Expr → ℂ → Prop
  | .var, _ => True
  | .const _, _ => True
  | .add f g, z => f.DefinedAt z ∧ g.DefinedAt z
  | .neg f, z => f.DefinedAt z
  | .mul f g, z => f.DefinedAt z ∧ g.DefinedAt z
  | .div f g, z => f.DefinedAt z ∧ g.DefinedAt z ∧ g.eval z ≠ 0
  | .exp f, z => f.DefinedAt z
  | .log f, z => f.DefinedAt z ∧ f.eval z ∈ Complex.slitPlane

inductive DualEval : Expr → ℂ → ℂ → Bool → Prop where
  | var : DualEval .var 0 1 false
  | const (c : ℂ) : DualEval (.const c) c 0 false
  | add {f g a b c d u v} (hf : DualEval f a b u) (hg : DualEval g c d v) :
      DualEval (.add f g) (a + c) (b + d) (u || v)
  | neg {f a b u} (hf : DualEval f a b u) : DualEval (.neg f) (-a) (-b) u
  | mul {f g a b c d u v} (hf : DualEval f a b u) (hg : DualEval g c d v) :
      DualEval (.mul f g) (a * c) (b * c + a * d) (u || v)
  | div {f g a b c d u v} (hf : DualEval f a b u) (hg : DualEval g c d v)
      (hc : c ≠ 0) : DualEval (.div f g) (a / c) ((b * c - a * d) / c ^ 2) (u || v)
  | cancel {f g b d} (hf : DualEval f 0 b false) (hg : DualEval g 0 d false)
      (hd : d ≠ 0) : DualEval (.div f g) (b / d) 0 true
  | exp {f a b u} (hf : DualEval f a b u) :
      DualEval (.exp f) (Complex.exp a) (Complex.exp a * b) u
  | log {f a b u} (hf : DualEval f a b u) (ha : a ∈ Complex.slitPlane) :
      DualEval (.log f) (Complex.log a) (b / a) u

theorem main : ∀ (e : Expr) (a b : ℂ) (used : Bool), DualEval e a b used →
    (∀ᶠ z in 𝓝[≠] (0 : ℂ), e.DefinedAt z) ∧ Tendsto e.eval (𝓝[≠] 0) (𝓝 a) := by
  sorry

end OMA.S_mo_44753
