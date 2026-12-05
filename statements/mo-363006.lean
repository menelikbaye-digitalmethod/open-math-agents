import Mathlib
/-! # Moment map of an O(n)-action on complex Euclidean space
https://mathoverflow.net/questions/363006
-/
namespace OMA.S_mo_363006
open scoped ContDiff Matrix.Norms.Elementwise
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev V (n : ℕ) := Fin n → ℂ
def orth (n : ℕ) : Set (Mat n) := {q | q.transpose * q = 1 ∧ q * q.transpose = 1}
def omega {n : ℕ} (u v : V n) : ℝ := ∑ i, ((star (u i)) * v i).im
/-- Use the invariant Frobenius pairing to represent coadjoint vectors by skew matrices.
The action is specified by its restriction to the embedded orthogonal group.
Infinitesimal generators are tested using smooth curves through the identity. -/
structure Hamiltonian (n : ℕ) where
  act : Mat n → V n → V n
  smooth_act : ContDiffOn ℝ ∞ (Function.uncurry act) (orth n ×ˢ Set.univ)
  identity_act : ∀ z, act 1 z = z
  mul_act : ∀ q ∈ orth n, ∀ r ∈ orth n, ∀ z, act (q*r) z = act q (act r z)
  symplectic : ∀ q ∈ orth n, ∀ z u v, omega (fderiv ℝ (act q) z u) (fderiv ℝ (act q) z v) = omega u v
  mu : V n → Mat n
  smooth_mu : ContDiff ℝ ∞ mu
  skew : ∀ z, (mu z).transpose = -mu z
  equivariant : ∀ q ∈ orth n, ∀ z, mu (act q z) = q * mu z * q.transpose
  moment : ∀ c : ℝ → Mat n, ContDiff ℝ ∞ c → (∀ t, c t ∈ orth n) → c 0 = 1 → ∀ z v,
    (∑ i, ∑ j, deriv c 0 i j * fderiv ℝ mu z v i j) = omega (deriv (fun t => act (c t) z) 0) v

theorem main : ∀ n : ℕ, 0 < n → ∃ H : Hamiltonian n, ∀ z, H.mu z = 0 ↔ z = 0 := by sorry
end OMA.S_mo_363006
