import Mathlib.Analysis.Matrix.PosDef

/-!
# Simultaneous Congruence of Two Matrices

Source: https://mathoverflow.net/questions/309419

For a real symmetric matrix `A` and a real skew-symmetric matrix `B`, the question asks
for a necessary and sufficient condition for a single real invertible matrix to put
both in their prescribed normal forms by congruence. The normal form `D` uses the
positive and negative eigenvalue counts of `A`, with multiplicity. The normal form `J`
has `m` successive standard symplectic blocks, where `B` has rank `2 * m`.

The criterion is that the solution space of the two linear equations `A * X = Y * D`
and `B * X = Y * J` contains a pair for which `Xᵀ * Y` is positive definite.
Over the reals, `IsHermitian` expresses symmetry and `IsUnit` expresses invertibility.
-/

namespace OMA.S_mo_309419

open Matrix

/-- The ordered Sylvester normal form with `p` positive and `q` negative entries. -/
def D (n p q : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  diagonal fun i => if i.val < p then 1 else if i.val < p + q then -1 else 0

/-- The Darboux normal form with `m` leading blocks and zero entries elsewhere. -/
def J (n m : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  let U : Matrix (Fin n) (Fin n) ℝ := of fun i j =>
    if i.val / 2 < m ∧ i.val % 2 = 0 ∧ j.val = i.val + 1 then 1 else 0
  U - Uᵀ

open scoped Classical in
theorem main :
    ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian),
      Bᵀ = -B →
      ∀ (p q m : ℕ),
        p = (Finset.univ.filter fun i => 0 < hA.eigenvalues i).card →
        q = (Finset.univ.filter fun i => hA.eigenvalues i < 0).card →
        B.rank = 2 * m →
        ((∃ P : Matrix (Fin n) (Fin n) ℝ,
          IsUnit P ∧ Pᵀ * A * P = D n p q ∧ Pᵀ * B * P = J n m) ↔
        (∃ X Y : Matrix (Fin n) (Fin n) ℝ,
          A * X = Y * D n p q ∧ B * X = Y * J n m ∧ (Xᵀ * Y).PosDef)) := by
  sorry

end OMA.S_mo_309419
