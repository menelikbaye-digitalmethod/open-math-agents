import Mathlib

/-!
# Is this a known method for solving PDEs?
Source: https://mathoverflow.net/questions/143924

The method is the split-complex algebra (hyperbolic numbers), diagonalized
by its two real characters. `hmul` is multiplication with j² = 1;
`diagonal` and `undiagonal` give its identification with the product of two
copies of ℝ. The differential equation f' = f² means that the real Frechet
derivative of f sends each increment h to f² h in this algebra.
The theorem proves on every open domain that this equation is equivalent
to the entire original PDE system, and to the two decoupled scalar systems.
-/
namespace OMA.S_mo_143924

def hmul (z w : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 * w.1 + z.2 * w.2, z.1 * w.2 + z.2 * w.1)
def diagonal (z : ℝ × ℝ) : ℝ × ℝ := (z.1 + z.2, z.1 - z.2)
noncomputable def undiagonal (z : ℝ × ℝ) : ℝ × ℝ := ((z.1 + z.2) / 2, (z.1 - z.2) / 2)

def PDE (u v : (ℝ × ℝ) → ℝ) (Du Dv : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ)
    (p : ℝ × ℝ) : Prop :=
  Du p (1, 0) = u p ^ 2 + v p ^ 2 ∧
  Dv p (1, 0) = 2 * u p * v p ∧
  Du p (1, 0) = Dv p (0, 1) ∧ Du p (0, 1) = Dv p (1, 0)

def HyperbolicODE (u v : (ℝ × ℝ) → ℝ)
    (Du Dv : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ) (p : ℝ × ℝ) : Prop :=
  ∀ h, (Du p h, Dv p h) = hmul (hmul (u p, v p) (u p, v p)) h

def Decoupled (u v : (ℝ × ℝ) → ℝ)
    (Du Dv : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ) (p : ℝ × ℝ) : Prop :=
  HasFDerivAt (fun q => u q + v q) (Du p + Dv p) p ∧
  HasFDerivAt (fun q => u q - v q) (Du p - Dv p) p ∧
  (Du p + Dv p) (1, 0) = (u p + v p) ^ 2 ∧
  (Du p + Dv p) (0, 1) = (u p + v p) ^ 2 ∧
  (Du p - Dv p) (1, 0) = (u p - v p) ^ 2 ∧
  (Du p - Dv p) (0, 1) = -(u p - v p) ^ 2

theorem main :
    (∀ z w, diagonal (hmul z w) =
      ((diagonal z).1 * (diagonal w).1, (diagonal z).2 * (diagonal w).2)) ∧
    (Function.LeftInverse undiagonal diagonal ∧ Function.RightInverse undiagonal diagonal) ∧
    ∀ (U : Set (ℝ × ℝ)), IsOpen U →
    ∀ (u v : (ℝ × ℝ) → ℝ)
      (Du Dv : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ),
      (∀ p ∈ U, HasFDerivAt u (Du p) p) →
      (∀ p ∈ U, HasFDerivAt v (Dv p) p) →
      ((∀ p ∈ U, PDE u v Du Dv p) ↔ (∀ p ∈ U, HyperbolicODE u v Du Dv p)) ∧
      ((∀ p ∈ U, PDE u v Du Dv p) ↔ (∀ p ∈ U, Decoupled u v Du Dv p)) := by
  sorry
end OMA.S_mo_143924
