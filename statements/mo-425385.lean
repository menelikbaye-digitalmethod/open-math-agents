import Mathlib

/-! # Different modular data with same T-matrix
Source: https://mathoverflow.net/questions/425385

We use the metric-group description of pointed modular data. Exponents in
`Fin 4` encode the fourth roots via `k ↦ i^k`. In this encoding the twist
vector is `q` and the unnormalized Fourier matrix is its polarization `b`.
-/
namespace OMA.S_mo_425385
abbrev A := Fin 4 × Fin 4 × Fin 2
abbrev B := Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2

def qA (x : A) : Fin 4 :=
  ⟨(x.1.val * x.2.1.val + x.2.2.val) % 4, by omega⟩
def qB (x : B) : Fin 4 :=
  ⟨(2 * (x.1.val * x.2.1.val + x.2.2.1.val * x.2.2.2.1.val) + x.2.2.2.2.val) % 4, by omega⟩
def b {G : Type} [Add G] (q : G → Fin 4) (x y : G) : Fin 4 := q (x+y) - q x - q y

def Metric {G : Type} [AddCommGroup G] (q : G → Fin 4) : Prop :=
  q 0 = 0 ∧ (∀ x, q (-x) = q x) ∧
  (∀ x y z, b q (x+y) z = b q x z + b q y z) ∧
  ∀ x, x ≠ 0 → ∃ y, b q x y ≠ 0

theorem main : Metric qA ∧ Metric qB ∧
    (∃ e : A ≃ B, ∀ x, qB (e x) = qA x) ∧
    ¬ ∃ e : A ≃ B, ∀ x y, b qB (e x) (e y) = b qA x y := by sorry
end OMA.S_mo_425385
