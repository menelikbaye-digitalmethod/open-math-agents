import Mathlib
/-! # Levi-Civita vs. Chern connection in a holomorphic chart
https://mathoverflow.net/questions/486686
-/
namespace OMA.S_mo_486686
open scoped ContDiff
abbrev V (n : ℕ) := Fin n → ℂ
def J {n : ℕ} (x : V n) := Complex.I • x
noncomputable def D {n : ℕ} (f : V n → ℝ) (p x : V n) := fderiv ℝ f p x
noncomputable def domega {n : ℕ} (g : V n → V n → V n → ℝ) (p x y z : V n) :=
  D (fun q => g q (J y) z) p x + D (fun q => g q (J z) x) p y + D (fun q => g q (J x) y) p z
/-- Complex bilinear extension on pairs of real and imaginary parts. -/
noncomputable def gc {n : ℕ} (b : V n →ₗ[ℝ] V n →ₗ[ℝ] ℝ) (u v : V n × V n) : ℂ :=
  ⟨b u.1 v.1 - b u.2 v.2, b u.1 v.2 + b u.2 v.1⟩
/-- Twice the (1,0) projection. -/
def hol {n : ℕ} (v : V n) : V n × V n := (v, -J v)
/-- Pointwise Christoffel maps on constant real fields in holomorphic coordinates.
The Chern symbols are complex bilinear (zero mixed symbols); the real Levi-Civita symbols are symmetric. -/
theorem main : ∀ (n : ℕ), 0 < n → ∀ (U : Set (V n)), IsOpen U → ∀ p ∈ U,
  ∀ (g : V n → V n →ₗ[ℝ] V n →ₗ[ℝ] ℝ),
  (∀ x y, ContDiffOn ℝ ∞ (fun q => g q x y) U) →
  (∀ q ∈ U, ∀ x y, g q x y = g q y x) →
  (∀ q ∈ U, ∀ x ≠ 0, 0 < g q x x) →
  (∀ q ∈ U, ∀ x y, g q (J x) (J y) = g q x y) →
  ∀ (C : V n →ₗ[ℂ] V n →ₗ[ℂ] V n) (L : V n →ₗ[ℝ] V n →ₗ[ℝ] V n),
  (∀ x y, L x y = L y x) →
  (∀ x y z, D (fun q => g q y z) p x = g p (C x y) z + g p y (C x z)) →
  (∀ x y z, D (fun q => g q y z) p x = g p (L x y) z + g p y (L x z)) →
  (∀ x y z, g p (C x y) z = g p (L x y) z - domega (fun q a b => g q a b) p (J x) y z / 2) ∧
  ((∀ x y z, domega (fun q a b => g q a b) p x y z = 0) → ∀ x y, C x y = L x y) ∧
  (∀ v w, gc (g p) (hol v) (hol w) = 0) ∧
  (∀ v ≠ 0, gc (g p) (hol v) (v, J v) ≠ 0) := by sorry
end OMA.S_mo_486686
