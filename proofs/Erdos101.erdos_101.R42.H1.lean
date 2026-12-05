import OMAReductions.R_Erdos101_erdos_101_R42
import Mathlib

-- Step Erdos101.erdos_101.R42.H1: two distinct lines share at most one point, collinearity of
-- three points on a line, and the Gauss-Newton line of a complete quadrilateral.
-- Credit: @faddat

/-!
Writing `[u, v]` for the 2x2 determinant, the Newton-Gauss determinant
`[B + C - A - D, E + F - A - D]` equals
`[C - A, F - A] - [D - B, F - B] + [A - E, B - E] - [C - E, D - E]` identically, and each of these
four determinants vanishes because its three points lie on one line of `B` (`L₃`, `L₄`, `L₁`, `L₂`).
No distinctness or nondegeneracy is needed. The midpoints are then collinear since their
determinant is a quarter of it.
-/

namespace OMA.R42H1Proof

open EuclideanGeometry

lemma lm (P Q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap P Q t) i = P i + t * (Q i - P i) := by
  rw [AffineMap.lineMap_apply_module]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma pt_eq {X Y : EuclideanSpace ℝ (Fin 2)} (h0 : X 0 = Y 0) (h1 : X 1 = Y 1) : X = Y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma cz {S : Finset (EuclideanSpace ℝ (Fin 2))} {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2))))
    {X Y Z : EuclideanSpace ℝ (Fin 2)} (hX : X ∈ L) (hY : Y ∈ L) (hZ : Z ∈ L) :
    (Y 0 - X 0) * (Z 1 - X 1) - (Y 1 - X 1) * (Z 0 - X 0) = 0 := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hX hY hZ
  obtain ⟨x, rfl⟩ := hX
  obtain ⟨y, rfl⟩ := hY
  obtain ⟨z, rfl⟩ := hZ
  simp only [lm]
  ring

lemma col3 (X Y Z : EuclideanSpace ℝ (Fin 2))
    (h : (Y 0 - X 0) * (Z 1 - X 1) - (Y 1 - X 1) * (Z 0 - X 0) = 0) :
    Collinear ℝ ({X, Y, Z} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  by_cases hXY : X = Y
  · subst hXY
    refine ⟨X, Z - X, ?_⟩
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  · have hw : (Y 0 - X 0) ^ 2 + (Y 1 - X 1) ^ 2 ≠ 0 := by
      intro h
      apply hXY
      have h0 : (Y 0 - X 0) ^ 2 = 0 := by linarith [sq_nonneg (Y 0 - X 0), sq_nonneg (Y 1 - X 1)]
      have h1 : (Y 1 - X 1) ^ 2 = 0 := by linarith [sq_nonneg (Y 0 - X 0), sq_nonneg (Y 1 - X 1)]
      have h0' := (pow_eq_zero_iff two_ne_zero).mp h0
      have h1' := (pow_eq_zero_iff two_ne_zero).mp h1
      exact pt_eq (by linarith) (by linarith)
    have hinv := mul_inv_cancel₀ hw
    refine ⟨X, Y - X, ?_⟩
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · refine ⟨((p 0 - X 0) * (Y 0 - X 0) + (p 1 - X 1) * (Y 1 - X 1)) *
        ((Y 0 - X 0) ^ 2 + (Y 1 - X 1) ^ 2)⁻¹, pt_eq ?_ ?_⟩
      · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        linear_combination (-(p 0 - X 0)) * hinv -
          ((Y 0 - X 0) ^ 2 + (Y 1 - X 1) ^ 2)⁻¹ * (Y 1 - X 1) * h
      · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        linear_combination (-(p 1 - X 1)) * hinv +
          ((Y 0 - X 0) ^ 2 + (Y 1 - X 1) ^ 2)⁻¹ * (Y 0 - X 0) * h

end OMA.R42H1Proof

open OMA.R42H1Proof in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R42.H1 := by
  intro S B hB
  refine ⟨?_, fun L hL x y z hx hy hz => cz (hB L hL) hx hy hz, ?_⟩
  · intro L₁ h1 L₂ h2 hne p q hp1 hp2 hq1 hq2
    by_contra hpq
    apply hne
    obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hB L₁ h1
    obtain ⟨⟨c, _, d, _, _, rfl⟩, _⟩ := hB L₂ h2
    exact (affineSpan_pair_eq_of_mem_of_mem_of_ne hp1 hq1 hpq).symm.trans
      (affineSpan_pair_eq_of_mem_of_mem_of_ne hp2 hq2 hpq)
  · intro L₁ h1 L₂ h2 L₃ h3 L₄ h4 _ _ _ A B₀ C D E F hA1 hA3 hB1 hB4 hC2 hC3 hD2 hD4 hE1 hE2
      hF3 hF4
    have k3 := cz (hB _ h3) hA3 hC3 hF3
    have k4 := cz (hB _ h4) hB4 hD4 hF4
    have k1 := cz (hB _ h1) hE1 hA1 hB1
    have k2 := cz (hB _ h2) hE2 hC2 hD2
    have T : ((B₀ 0 + C 0) - (A 0 + D 0)) * ((E 1 + F 1) - (A 1 + D 1)) -
        ((B₀ 1 + C 1) - (A 1 + D 1)) * ((E 0 + F 0) - (A 0 + D 0)) = 0 := by
      linear_combination k3 - k4 + k1 - k2
    refine ⟨T, col3 _ _ _ ?_⟩
    simp only [lm]
    linear_combination (1 / 4 : ℝ) * T
