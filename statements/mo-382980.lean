import Mathlib
/-! # Induction for a group homomorphism with amenable kernel
https://mathoverflow.net/questions/382980

Consider the surjective projection ℤ × C₂ → C₂, with infinite cyclic amenable kernel.
In the Fourier models the source consists of pairs of L∞ circle functions, the
target of pairs of scalars (the two characters of C₂). The circle parameter is
2x for 0 < x < π. The generators are exp(2ix) and the sign on the two sheets.
A normal homomorphism on classes lifts to a function on representatives satisfying
bounded a.e. sequential continuity (by dominated convergence against L¹ densities).
-/
namespace OMA.S_mo_382980
open Filter MeasureTheory Topology
noncomputable abbrev μ := volume.restrict (Set.Ioo (0 : ℝ) Real.pi)
def B (f : ℝ → ℂ) := AEStronglyMeasurable f μ ∧ ∃ C : ℝ, ∀ᵐ x ∂μ, ‖f x‖ ≤ C
noncomputable def u (x : ℝ) := Complex.exp ((x : ℂ) * Complex.I) ^ 2
abbrev A := Bool → ℝ → ℂ
abbrev D := Bool → ℂ
def sign : D := fun b => if b then -1 else 1
structure NormalHom (φ : A → D) : Prop where
  const_eq : ∀ c, φ (fun _ _ => c) = fun _ => c
  add_eq : ∀ f g, (∀ b, B (f b)) → (∀ b, B (g b)) → φ (f + g) = φ f + φ g
  mul_eq : ∀ f g, (∀ b, B (f b)) → (∀ b, B (g b)) → φ (f * g) = φ f * φ g
  normal : ∀ f : ℕ → A, (∀ n b, B (f n b)) → (∃ C : ℝ, ∀ n b, ∀ᵐ x ∂μ, ‖f n b x‖ ≤ C) → (∀ b, ∀ᵐ x ∂μ, Tendsto (fun n => f n b x) atTop (𝓝 0)) → ∀ b, Tendsto (fun n => φ (f n) b) atTop (𝓝 0)
theorem main : ¬ ∃ φ, NormalHom φ ∧ φ (fun _ => u) = 1 ∧ φ (fun b _ => sign b) = sign := by sorry
end OMA.S_mo_382980
