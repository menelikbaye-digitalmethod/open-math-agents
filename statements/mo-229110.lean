import Mathlib

/-! # Why does a Calabi–Yau threefold times a circle have a G₂ structure?
https://mathoverflow.net/questions/229110 -/

namespace OMA.S_mo_229110
noncomputable section
abbrev C3 := Fin 3 → ℂ
abbrev R7 := Fin 7 → ℝ

/-- The Hermitian metric, as a real bilinear form. -/
def metric (x y : C3) : ℝ := ∑ i, (x i * (starRingEnd ℂ) (y i)).re

def kahler (x y : C3) : ℝ := ∑ i, ((starRingEnd ℂ) (x i) * y i).im

def volume (x y z : C3) : ℂ := Matrix.det (Matrix.of ![x,y,z])

/-- Evaluation of the coordinate wedge eⁱ ∧ eʲ ∧ eᵏ. -/
def wedge3 (i j k : Fin 7) (x y z : R7) : ℝ :=
  x i * y j * z k + x j * y k * z i + x k * y i * z j -
  x i * y k * z j - x j * y i * z k - x k * y j * z i

/-- The usual positive form in coordinates (x₁,y₁,x₂,y₂,x₃,y₃,t). -/
def positive (x y z : R7) : ℝ :=
  wedge3 0 1 6 x y z + wedge3 2 3 6 x y z + wedge3 4 5 6 x y z +
  wedge3 0 2 4 x y z - wedge3 0 3 5 x y z - wedge3 1 2 5 x y z - wedge3 1 3 4 x y z

/-- The real coordinates of the product of a unitary coframe with the angular coframe. -/
def coords (v : C3 × ℝ) : R7 :=
  ![(v.1 0).re, (v.1 0).im, (v.1 1).re, (v.1 1).im, (v.1 2).re, (v.1 2).im, v.2]

/-- The product construction, evaluated on arbitrary tangent vectors, in adapted CY
coframes. The hypotheses specify the metric, Kähler form, and normalized complex
volume in every tangent space. The real summand is the circle tangent line in
its angular trivialization. Neither compactness nor curvature is needed for
positivity; the metric equality also applies when the given metric is Ricci-flat. -/
theorem main : ∀ {M : Type*} {V : M → Type*}
    [∀ p, AddCommGroup (V p)] [∀ p, Module ℝ (V p)]
    (g ω : ∀ p, V p → V p → ℝ) (Ω : ∀ p, V p → V p → V p → ℂ)
    (_ : ∀ p, ∃ e : V p ≃ₗ[ℝ] C3,
      (∀ x y, g p x y = metric (e x) (e y)) ∧
      (∀ x y, ω p x y = kahler (e x) (e y)) ∧
      (∀ x y z, Ω p x y z = volume (e x) (e y) (e z))),
    ∀ phase : ℂ, Complex.normSq phase = 1 → ∀ p,
      (∃ e : V p ≃ₗ[ℝ] C3,
        (∀ x y, g p x y = metric (e x) (e y)) ∧
        (∀ x y, ω p x y = kahler (e x) (e y)) ∧
        (∀ x y z, phase * Ω p x y z = volume (e x) (e y) (e z))) ∧
      (∃ E : (V p × ℝ) ≃ₗ[ℝ] R7, ∀ u v w,
        ω p u.1 v.1 * w.2 + ω p v.1 w.1 * u.2 + ω p w.1 u.1 * v.2 +
          (phase * Ω p u.1 v.1 w.1).re = positive (E u) (E v) (E w)) := by
  sorry

end
end OMA.S_mo_229110
