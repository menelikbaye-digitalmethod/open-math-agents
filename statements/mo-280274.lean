import Mathlib
/-! # Seminorms on tensor products of affinoid algebras
https://mathoverflow.net/questions/280274

The proposed identity specialized to C = K⟨Y⟩, A = K⟨X⟩, B = K with Y mapping to X² and 0, over K = ℚ₂. The completed tensor is K⟨X⟩/(X²), represented by its constant and linear coefficients. Disc denotes convergent restricted power series, gauss their supremum norm, and projective the infimum of the maximum costs of all tensor presentations. The fiber supremum is the norm of the constant coefficient.
-/
namespace OMA.S_mo_280274
open Filter
abbrev K := ℚ_[2]
abbrev Disc := {a : ℕ → K // Tendsto a atTop (nhds 0)}
noncomputable def gauss (a : Disc) : ℝ := ⨆ n, ‖a.val n‖
noncomputable def projective (x : K × K) : ℝ := sInf {r : ℝ | ∃ (n : ℕ) (a : Fin n → Disc) (b : Fin n → K), (∑ i, (a i).val 0 * b i) = x.1 ∧ (∑ i, (a i).val 1 * b i) = x.2 ∧ r = Finset.univ.sup' (Finset.univ_nonempty : (Finset.univ : Finset (Option (Fin n))).Nonempty) (fun j => j.elim 0 (fun i => gauss (a i) * ‖b i‖))}
theorem main : ∀ x : K × K, projective x = ‖x.1‖ := by sorry
end OMA.S_mo_280274
