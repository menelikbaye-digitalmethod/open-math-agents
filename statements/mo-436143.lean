import Mathlib
/-! # L_infinity norm of signed sums of Fourier characters and discrepancy of Fourier matrices
https://mathoverflow.net/questions/436143
-/
namespace OMA.S_mo_436143
noncomputable def peak {G : Type} [AddCommGroup G] [Fintype G] {k : ℕ}
    (c : Fin k → AddChar G ℂ) (f : Fin k → Bool) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun x => ‖∑ i, (if f i then (-1 : ℂ) else 1) * c i x‖)
noncomputable def discrepancy {G : Type} [AddCommGroup G] [Fintype G] {k : ℕ}
    (c : Fin k → AddChar G ℂ) : ℝ := by
  classical
  exact Finset.univ.inf' Finset.univ_nonempty (peak c)
/-- For each finite abelian group, can the optimum depend only on the number of distinct columns? -/
theorem main : ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ d : ℕ → ℝ,
    ∀ k (c : Fin k → AddChar G ℂ), Function.Injective c → discrepancy c = d k := by sorry
end OMA.S_mo_436143
