import Mathlib

/-! # Irreducibility of parabolic induction on unitary group
Source: https://mathoverflow.net/questions/352062

Counterexample over the characteristic-zero local field ℝ with quadratic extension ℂ.
The hyperbolic Hermitian plane gives quasi-split U(1,1). The upper triangular
parabolic has diagonal `(a, 1 / conj a)` and acts on the one-dimensional real
unipotent radical by the scalar `‖a‖²`. Thus the positive square root of its
modulus is `‖a‖`. We use the unramified character `a ↦ ‖a‖⁻¹`, trivial on
unit-modulus elements. Smoothness is expressed by local smooth extensions in
matrix coordinates, and the action is by right translation.
-/
namespace OMA.S_mo_352062
open Matrix
open scoped Matrix.Norms.Elementwise
abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
noncomputable def H : Mat := !![0, 1; 1, 0]
def G := {g : Matˣ // (g.val.conjTranspose * H) * g.val = H}
instance : Mul G where
  mul g h := ⟨g.val * h.val, by
    change ((g.val.val * h.val.val).conjTranspose * H) * (g.val.val * h.val.val) = H
    rw [conjTranspose_mul]
    calc
      ((h.val.val.conjTranspose * g.val.val.conjTranspose) * H) * (g.val.val * h.val.val) =
          (h.val.val.conjTranspose * ((g.val.val.conjTranspose * H) * g.val.val)) * h.val.val := by simp only [mul_assoc]
      _ = H := by rw [g.property]; exact h.property⟩
abbrev m (g : G) : Mat := g.val.val
noncomputable def chi (a : ℂ) : ℂ := (↑‖a‖ : ℂ)⁻¹
def B (b : G) : Prop := m b 1 0 = 0

def InInd (f : G → ℂ) : Prop :=
  (∀ b : G, B b → ∀ g : G, f (b * g) = (↑‖m b 0 0‖ : ℂ) * chi (m b 0 0) * f g) ∧
  (∀ g : G, ∃ F : Mat → ℂ, ContDiffAt ℝ ⊤ F (m g) ∧
    ∃ U : Set Mat, IsOpen U ∧ m g ∈ U ∧ ∀ h : G, m h ∈ U → f h = F (m h))

theorem main :
    (∀ (i j : Fin 1) (ε : Bool), ∃ a : ℂˣ,
      ((fun _ : Fin 1 => chi) i) a.val / ((fun _ : Fin 1 => chi) j) a.val ≠
        if ε then (↑(‖a.val‖ ^ 2) : ℂ) else (↑(‖a.val‖ ^ 2) : ℂ)⁻¹) ∧
    ∃ W : Submodule ℂ (G → ℂ), W ≠ ⊥ ∧
      (∀ f ∈ W, InInd f) ∧
      (∀ f ∈ W, ∀ g : G, (fun h : G => f (h * g)) ∈ W) ∧
      ∃ f : G → ℂ, InInd f ∧ f ∉ W := by sorry
end OMA.S_mo_352062
