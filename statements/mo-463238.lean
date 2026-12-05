import Mathlib

/-!
# Is the descent polynomial of a lower Bruhat interval an Ehrhart numerator?

Source: https://mathoverflow.net/questions/463238 (Per Alexandersson)
Credit: @k-karthik-pai

The source's h-star polynomial is the Ehrhart numerator of a lattice polytope.
We express the numerator identity coefficientwise through formal power series.
-/

open scoped BigOperators Pointwise

namespace OMA.S_mo_463238

/-- The number of entries less than `q` in the first `p` positions. -/
def prefixRank {n : ℕ} (w : Equiv.Perm (Fin n)) (p q : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin n => i.val < p ∧ (w i).val < q).card

/-- Strong Bruhat order by the rank-matrix criterion. -/
def bruhatLE {n : ℕ} (u v : Equiv.Perm (Fin n)) : Prop :=
  ∀ p q : Fin (n + 1), prefixRank v p.val q.val ≤ prefixRank u p.val q.val

noncomputable def descents {n : ℕ} (w : Equiv.Perm (Fin n)) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin n =>
    ∃ j : Fin n, j.val = i.val + 1 ∧ w j < w i).card

noncomputable def descentPolynomial {n : ℕ} (w : Equiv.Perm (Fin n)) : PowerSeries ℤ := by
  classical
  exact ∑ v ∈ Finset.univ.filter (fun v => bruhatLE v w), PowerSeries.X ^ descents v

def realPoint {d : ℕ} (v : Fin d → ℤ) : Fin d → ℝ := fun i => v i

noncomputable def ehrhartSeries {d : ℕ} (P : Set (Fin d → ℝ)) : PowerSeries ℤ :=
  PowerSeries.mk fun m => (Set.ncard {v : Fin d → ℤ | realPoint v ∈ (m : ℝ) • P} : ℤ)

theorem main :
    ∀ (n : ℕ) (w : Equiv.Perm (Fin n)),
      ∃ (d : ℕ) (vertices : Finset (Fin d → ℤ)), vertices.Nonempty ∧
        let P := convexHull ℝ (realPoint '' (vertices : Set (Fin d → ℤ)))
        let dim := Module.finrank ℝ (affineSpan ℝ P).direction
        ehrhartSeries P * (1 - PowerSeries.X) ^ (dim + 1) = descentPolynomial w := by
  sorry

end OMA.S_mo_463238
