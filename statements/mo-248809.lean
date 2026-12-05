import Mathlib
/-! # Geometric properties of solutions of Hamiltonian system
https://mathoverflow.net/questions/248809

For a trajectory on a fixed averaged energy level, characterize precisely when
its fibre dilation lies on a single energy level. When the frequency varies
along the trajectory, no nonidentity such dilation is a Hamiltonian trajectory.
-/
namespace OMA.S_mo_248809
open MeasureTheory
noncomputable def avg {n : ℕ} (ω : (Fin n → ℝ) → ℝ)
    (K : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → ℝ → ℝ) (q p : Fin n → ℝ) : ℝ :=
  (∫ φ in (0:ℝ)..(2 * Real.pi), (K q φ p 0 - 1) / ω q) / (2 * Real.pi)
def Traj {n : ℕ} (H : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (q p : ℝ → Fin n → ℝ) : Prop :=
  ∀ t, ∃ (u v : Fin n → ℝ) (D : ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] ℝ),
    HasFDerivAt (fun z => H z.1 z.2) D (q t,p t) ∧
    (∀ x y, D (x,y) = ∑ i, (u i*x i + v i*y i)) ∧
    HasDerivAt q v t ∧ HasDerivAt p (-u) t
theorem main : ∀ (n : ℕ) (_ : 0 < n) (ω : (Fin n → ℝ) → ℝ)
    (K : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → ℝ → ℝ),
    (∀ q, ω q ≠ 0) → (∀ q p r, Continuous (fun φ => K q φ p r)) →
    (∀ q p r, Function.Periodic (fun φ => K q φ p r) (2 * Real.pi)) →
    (∀ q φ p r (a : ℝ), 0 < a → K q φ (a • p) (a*r) = a * K q φ p r) →
    ∀ (q p : ℝ → Fin n → ℝ), Traj (avg ω K) q p → ∀ a : ℝ, 0 < a → a ≠ 1 →
    let h₀ := avg ω K (q 0) (p 0)
    (∀ t, avg ω K (q t) (a • p t) = a*h₀ + (a-1)/ω (q t)) ∧
    ((∃ e, ∀ t, avg ω K (q t) (a • p t) = e) ↔ ∀ t, ω (q t) = ω (q 0)) ∧
    ((∃ t, ω (q t) ≠ ω (q 0)) → ¬ Traj (avg ω K) q (fun t => a • p t)) := by sorry
end OMA.S_mo_248809
