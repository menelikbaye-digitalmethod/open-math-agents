import Mathlib
/-! # Polarization on Prym varieties
https://mathoverflow.net/questions/260570

Counterexample in the complex period-lattice model. Take the elliptic curve
C = ℂ/(ℤ+iℤ), in real period coordinates. The double cover is
C → C/⟨z ↦ -z⟩. We record its fibers (including a generic two-point fiber),
the image of 1 minus the deck involution (the Prym subtorus of J_C=C), and
nondivisibility of the restricted principal Riemann form on the Prym lattice.
-/
namespace OMA.S_mo_260570
abbrev CircleT := AddCircle (1 : ℝ)
abbrev Torus := CircleT × CircleT
/-- Equality of images in the quotient curve by the elliptic involution. -/
def orbit : Setoid Torus where
  r x y := y = x ∨ y = -x
  iseqv := ⟨fun _ => Or.inl rfl, by rintro x y (rfl | rfl); exact Or.inl rfl; simp,
    by rintro x y z (rfl | rfl) (rfl | rfl) <;> simp⟩
def cover (x : Torus) : Quotient orbit := Quotient.mk _ x
/-- Integral period cycles of the image torus when the anti-invariant image is full. -/
abbrev Cycles := ℤ × ℤ
def theta (v w : Cycles) : ℤ := v.1*w.2-v.2*w.1
 theorem main : (∀ x y : Torus, cover x = cover y ↔ y = x ∨ y = -x) ∧
    (∃ x : Torus, x ≠ -x) ∧ Function.Surjective (fun x : Torus => x - (-x)) ∧
    ¬ ∃ B : Cycles →+ Cycles →+ ℤ, ∀ v w, theta v w = 2 * B v w := by sorry
end OMA.S_mo_260570
