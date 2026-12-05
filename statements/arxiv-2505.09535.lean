import Mathlib

/-!
# The norm identity for the tube-domain lift

Georg Oberdieck and Brandon Williams, *Quasi-modular forms for the orthogonal
group and Gromov-Witten theory of Enriques surfaces*, Lemma 6.1.
https://arxiv.org/abs/2505.09535

Write the complexification of the real lattice space in real and imaginary
coordinates. In its orthogonal sum with a hyperbolic plane, the lift of z
is (−⟨z,z⟩/2,z,1) and half its pairing with its complex conjugate is the
square of the imaginary part for the real bilinear form.
-/

namespace OMA.S_arxiv_2505_09535

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def complexPairing (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (z w : V × V) : ℂ :=
  ⟨B z.1 w.1 - B z.2 w.2, B z.1 w.2 + B z.2 w.1⟩

noncomputable def tubeLift (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (z : V × V) : ℂ × (V × V) × ℂ :=
  (-complexPairing B z z / 2, z, 1)

def hyperbolicPairing (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (Z W : ℂ × (V × V) × ℂ) : ℂ :=
  Z.1 * W.2.2 + complexPairing B Z.2.1 W.2.1 + Z.2.2 * W.1

def conjugate (Z : ℂ × (V × V) × ℂ) : ℂ × (V × V) × ℂ :=
  (star Z.1, (Z.2.1.1, -Z.2.1.2), star Z.2.2)

theorem main : ∀ {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (_ : ∀ x y, B x y = B y x) (z : V × V),
    (B z.2 z.2 : ℂ) = hyperbolicPairing B (tubeLift B z) (conjugate (tubeLift B z)) / 2 := by
  sorry

end OMA.S_arxiv_2505_09535
