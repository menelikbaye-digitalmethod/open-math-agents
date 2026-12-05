import Mathlib
/-! # Root system generalizations of Sekiguchi-Debiard operators
https://mathoverflow.net/questions/90160

The radial Heckman–Opdam Laplacian in orthonormal logarithmic coordinates,
evaluated on a jet (g = logarithmic gradient, l = Euclidean Laplacian).
Use roots of any positive subsystem as the indexed vectors and orbit-constant
multiplicities k. We allow independent scaling of the Laplacian and drift.
-/
namespace OMA.S_mo_90160
open scoped BigOperators
noncomputable def radial {n : ℕ} {I : Type} [Fintype I] (a : I → Fin n → ℝ) (k : I → ℝ) (c : ℝ) (t g : Fin n → ℝ) (l : ℝ) : ℝ :=
 c * l + ∑ r, k r * ((Real.exp (∑ i, a r i * t i) + 1) / (Real.exp (∑ i, a r i * t i) - 1)) * (∑ i, a r i * g i)
abbrev P (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
def rootA {n : ℕ} (p : P n) (i : Fin n) : ℝ := (if i = p.val.1 then 1 else 0) - (if i = p.val.2 then 1 else 0)
/-- Type A specialization, with the central Euler drift restored. Here xᵢ=exp(tᵢ), gᵢ=xᵢ∂ᵢf and l=Σ(xᵢ∂ᵢ)²f. -/
theorem main : ∀ (n : ℕ) (t g : Fin n → ℝ) (l α : ℝ), Function.Injective t →
 radial rootA (fun _ : P n => 1/2) (α/2) t g l + (∑ p : P n, (g p.val.1 + g p.val.2)/2) =
 α/2*l + ∑ p : P n, (Real.exp (t p.val.1)*g p.val.1 - Real.exp (t p.val.2)*g p.val.2)/(Real.exp (t p.val.1)-Real.exp (t p.val.2)) := by sorry
end OMA.S_mo_90160
