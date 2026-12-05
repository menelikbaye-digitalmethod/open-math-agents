import Mathlib
/-!
# Formula for a completely positive map

Source: https://mathoverflow.net/questions/348142
Credit: @Aryan-Poonacha

Is there a family of completely positive maps L(A,B) depending continuously
on two nonzero, symmetric positive semidefinite n×n matrices A and B, such
that L(A,B) maps A to B and reduces to the identity when A=B?

I use real matrices since the question specifies symmetric inputs. Complete
positivity means positivity of the blockwise action at every matrix size.
In finite dimension pointwise continuity is equivalent to continuity of the
operator. The follow-ups about preserving trace, a closed formula, and
conditions on the pair are left out. There was no accepted answer on
2026-11-29 UTC. The answer and proof are this submission's own.
-/

namespace OMA.S_mo_348142

/-- `Φ` is completely positive: `id_k ⊗ Φ` maps PSD block matrices to PSD block matrices. -/
def IsCompletelyPositive {n : ℕ}
    (Φ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ (k : ℕ) (M : Matrix (Fin k × Fin n) (Fin k × Fin n) ℝ), M.PosSemidef →
    (Matrix.of fun (p q : Fin k × Fin n) =>
      Φ (Matrix.of fun (a b : Fin n) => M (p.1, a) (q.1, b)) p.2 q.2).PosSemidef

/-- Admissible pairs: both matrices nonzero and positive semidefinite. -/
def Adm (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) :=
  {p | p.1.PosSemidef ∧ p.1 ≠ 0 ∧ p.2.PosSemidef ∧ p.2 ≠ 0}

theorem main : ∀ n : ℕ,
    (∃ L : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ →
        (Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ),
      (∀ X : Matrix (Fin n) (Fin n) ℝ,
        ContinuousOn (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ =>
          L p.1 p.2 X) (Adm n)) ∧
      (∀ p ∈ Adm n, IsCompletelyPositive (L p.1 p.2) ∧ L p.1 p.2 p.1 = p.2) ∧
      (∀ A : Matrix (Fin n) (Fin n) ℝ, A.PosSemidef → A ≠ 0 → L A A = LinearMap.id)) ↔
    n ≤ 1 := by
  sorry

end OMA.S_mo_348142
