import Mathlib

/-! # Elliptic curves with CM and Hecke L-series
https://mathoverflow.net/questions/30247

We disprove even necessary local conditions for a CM-type Hecke character
of an imaginary quadratic field Q(√(-d)) to give the Hasse–Weil Euler
product of y²=x³-x+1. At a ramified prime the character Euler factor has
degree at most one, whereas a prime not dividing the discriminant gives
degree two for the curve. At an odd inert prime there is no ideal of norm
p, so the linear coefficient must vanish. The point at infinity cancels
the 1 in p+1-#E(Fp), leaving trace p minus the affine count. -/
namespace OMA.S_mo_30247

def curve : WeierstrassCurve ℤ := ⟨0, 0, 0, -1, 1⟩

def affineCount (p : ℕ) : ℕ :=
  ((Finset.range p ×ˢ Finset.range p).filter (fun xy : ℕ × ℕ =>
    ((xy.2 : ℤ)^2 + (xy.1 : ℤ)) % p = ((xy.1 : ℤ)^3 + 1) % p)).card

theorem main : curve.Δ ≠ 0 ∧ ¬ ∃ d : ℕ, 0 < d ∧ Squarefree d ∧
    (∀ p : ℕ, p.Prime → p ∣ d → (p : ℤ) ∣ curve.Δ) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → ¬ (p : ℤ) ∣ curve.Δ → ¬ p ∣ d →
      (¬ ∃ x : ZMod p, x ^ 2 = -(d : ZMod p)) → affineCount p = p) := by sorry

end OMA.S_mo_30247
