import OMAStatements.S_arxiv_2510_19508
import Mathlib

/-!
Disproof of Conjecture 3.2, at `n = 3`.

For `n = 3` (`n ≡ 3 mod 4`) the conjectured maximizer is `λ1 = λ2 = 6/26` and
`λ3 = ... = λ9 = 2/26`. It is not the spectrum of an absolutely PPT state: in the first matrix
of Hildebrand's criterion (3),
`[[2λ9, λ8 - λ1, λ6 - λ2], [λ8 - λ1, 2λ7, λ5 - λ3], [λ6 - λ2, λ5 - λ3, 2λ4]]
  = (1/26) [[4, -4, -4], [-4, 4, 0], [-4, 0, 4]]`,
the sum of all entries (the quadratic form at `x = (1, 1, 1)`) is `-4/26 < 0`, so the matrix is
not positive semidefinite. Hence the second part of `main` (the displayed spectrum is absolutely
PPT) fails at `n = 3`. This agrees with the paper's own Table 2, whose numerical maximum for
`3 ⊗ 3` is `0.1405`, below the conjectured value `100/676 ≈ 0.1479`.
-/

open OMA.S_arxiv_2510_19508

namespace OMA.Arxiv251019508Disproof

theorem spec3 : ∀ i : ℕ, conjSpectrum 3 i = if i ≤ 2 then 6 / 26 else 2 / 26 := by
  intro i
  simp only [conjSpectrum, topCount, shift]
  norm_num

end OMA.Arxiv251019508Disproof

open OMA.Arxiv251019508Disproof in
/-- At `n = 3` the conjectured maximizing spectrum violates the first PSD condition. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2510_19508.main) := by
  intro h
  have hA := (h 3 (by norm_num)).2.1
  have hP := hA.2.2.2.1
  have key := hP.dotProduct_mulVec_nonneg (fun _ => (1 : ℝ))
  simp only [hild1, spec3] at key
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at key
  norm_num at key
