import Mathlib

/-! # Behaviour of Hilbert functions
Source: https://mathoverflow.net/questions/59833

Work in the given dominant-weight coordinates, on the multiplicity spaces of the isotypic decomposition. We consider finite multiplicities, so the coefficients are ordinary numbers. Without finite generation, even for rank one any sequence of multiplicities can occur: over the scalar ring take the direct sum of the indicated numbers of copies of the corresponding irreducibles.
-/

namespace OMA.S_mo_59833

noncomputable def trunc {ℓ : ℕ} (h : (Fin ℓ →₀ ℕ) → ℕ)
    (D : Finset (Fin ℓ →₀ ℕ)) : MvPolynomial (Fin ℓ) ℂ :=
  ∑ n ∈ D, MvPolynomial.monomial n (h n : ℂ)

theorem main :
    (∀ (ℓ : ℕ) (h : (Fin ℓ →₀ ℕ) → ℕ) (D : Finset (Fin ℓ →₀ ℕ)) (n : Fin ℓ →₀ ℕ),
      MvPolynomial.coeff n (trunc h D) = if n ∈ D then (h n : ℂ) else 0) ∧
    (∀ (ℓ : ℕ) (h : (Fin ℓ →₀ ℕ) → ℕ),
      (∃ D₀ : Finset (Fin ℓ →₀ ℕ), ∀ D, D₀ ⊆ D → trunc h D = trunc h D₀) ↔
      Set.Finite {n | h n ≠ 0}) ∧
    (∃ h : ℕ → ℕ, ¬ ∃ p q : Polynomial ℂ, q.coeff 0 ≠ 0 ∧
      (q : PowerSeries ℂ) * PowerSeries.mk (fun n => (h n : ℂ)) = (p : PowerSeries ℂ)) ∧
    (∀ (ℓ : ℕ) (W : (Fin ℓ →₀ ℕ) → Type)
      [∀ n, AddCommGroup (W n)] [∀ n, Module ℂ (W n)]
      [∀ n, FiniteDimensional ℂ (W n)] (U : ∀ n, Submodule ℂ (W n)),
      (∀ n, Module.finrank ℂ (U n) ≤ Module.finrank ℂ (W n)) ∧
      (∀ n, Module.finrank ℂ (W n) = Module.finrank ℂ (U n) + Module.finrank ℂ (W n ⧸ U n)) ∧
      (∀ D, trunc (fun n => Module.finrank ℂ (W n)) D =
        trunc (fun n => Module.finrank ℂ (U n)) D + trunc (fun n => Module.finrank ℂ (W n ⧸ U n)) D)) := by sorry

end OMA.S_mo_59833
