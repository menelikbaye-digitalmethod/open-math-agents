import Mathlib
/-! # Lifting homomorphisms of elliptic formal groups
https://mathoverflow.net/questions/476827

For the obstruction we use the complex period presentation: a global homomorphism
from C/L to C/M is given by a complex multiplier taking L into M. In the local
uniformizing parameter z the formal law is additive and the induced series is az.
For the existence assertions we use the functor-of-points description: at an
augmented test algebra the formal group consists of points reducing to zero.
-/
namespace OMA.S_mo_476827

def periods (τ : ℂ) : Set ℂ := {z | ∃ m n : ℤ, z = m + n * τ}
def global (τ σ a : ℂ) := ∀ z ∈ periods τ, a*z ∈ periods σ
noncomputable def series (a : ℂ) : PowerSeries ℂ := PowerSeries.C a * PowerSeries.X

/-- The obstruction already occurs for a single complex torus. The remaining
clauses describe restriction of a given map and the zero lift on test points,
for any reduction maps (in particular those over characteristic-zero fields). -/
theorem main :
  (∃ τ a : ℂ, 0 < τ.im ∧ (∀ x y : ℂ, a*(x+y) = a*x+a*y) ∧
    ¬ ∃ b : ℂ, global τ τ b ∧ series b = series a) ∧
  (∀ (P Q p q : Type) [AddCommGroup P] [AddCommGroup Q] [AddCommGroup p] [AddCommGroup q]
    (r : P →+ p) (s : Q →+ q),
    (∀ (f : P →+ Q) (g : p →+ q), s.comp f = g.comp r →
      ∃ h : r.ker →+ s.ker, ∀ x, (h x : Q) = f x) ∧
    (∃ (f : P →+ Q) (g : p →+ q) (h : r.ker →+ s.ker),
      f = 0 ∧ g = 0 ∧ s.comp f = g.comp r ∧ ∀ x, (h x : Q) = f x)) := by sorry
end OMA.S_mo_476827
