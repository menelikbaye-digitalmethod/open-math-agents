import FormalConjectures.ErdosProblems.«91»
import Mathlib.Analysis.Normed.Field.Lemmas

/-!
# Uniqueness of the optimal three-point configuration

The reference triangle realizes one distance. In complex coordinates any other optimal
triangle can be translated and rescaled so that two vertices are 0 and 1. Its third
vertex has unit distance from both, which determines it up to complex conjugation.
-/

-- Credit: @Genbox
-- Earlier shortenings: @MMexicann and @jacklarmer.
-- This shortening by @AlfredMelson computes the reference triangle's distances directly.

open Erdos91 EuclideanGeometry Real

private theorem L1 : distinctDistances equiTriangle ≤ 1 := by
  classical
  norm_num [distinctDistances, distanceSet, equiTriangle, Finset.offDiag_insert,
    EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs, div_pow, mul_pow]

private theorem L2 {z : ℂ} (hz : ‖z‖ = 1) (hz1 : ‖z - 1‖ = 1) :
    z = ⟨1 / 2, √3 / 2⟩ ∨ starRingEnd ℂ z = ⟨1 / 2, √3 / 2⟩ := by
  have h0 := congrArg (· ^ 2) hz
  have h1 := congrArg (· ^ 2) hz1
  simp [Complex.sq_norm, Complex.normSq_apply] at h0 h1
  have hre : z.re = 1 / 2 := by nlinarith
  have : (z.im - √3 / 2) * (z.im + √3 / 2) = 0 := by
    nlinarith [sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  rcases mul_eq_zero.mp this with h | h
  · exact .inl (Complex.ext hre (by simp; linarith))
  · exact .inr (Complex.ext (by simpa using hre) (by simp; linarith))

theorem OMA.solution : type_of% @Erdos91.erdos_91.test.equiTriangle_unique_optimal := by
  classical
  intro A hA
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hA.1
  have hcard : (distanceSet ({a, b, c} : Finset ℝ²)).card ≤ 1 :=
    hA.2.trans_le (Erdos91.erdos_91.test.equiTriangle_optimal.2.symm.trans_le L1)
  have hm (x y) (hx : x ∈ ({a, b, c} : Finset ℝ²)) (hy : y ∈ ({a, b, c} : Finset ℝ²)) (h : x ≠ y) :
      dist x y = dist b a := Finset.card_le_one.mp hcard _ (Finset.mem_image.mpr ⟨(x, y),
        Finset.mem_offDiag.mpr ⟨hx, hy, h⟩, rfl⟩) _ (Finset.mem_image.mpr ⟨(b, a),
        Finset.mem_offDiag.mpr ⟨by simp, by simp, hab.symm⟩, rfl⟩)
  let e := Complex.orthonormalBasisOneI.repr.symm.toIsometryEquiv
  have n (x y) : ‖e x - e y‖ = dist x y := (dist_eq_norm _ _).symm.trans (e.dist_eq x y)
  have hv : e b - e a ≠ 0 := sub_ne_zero.mpr (fun h => hab.symm (e.injective h))
  have hn : dist b a ≠ 0 := dist_ne_zero.mpr hab.symm
  have h0 : ‖(e c - e a) / (e b - e a)‖ = 1 := by
    rw [norm_div, n, n, hm c a (by simp) (by simp) hac.symm, div_self hn]
  have h1 : ‖(e c - e a) / (e b - e a) - 1‖ = 1 := by
    rw [div_sub_one hv, sub_sub_sub_cancel_right, norm_div, n, n, hm c b (by simp) (by simp) hbc.symm,
      div_self hn]
  let f : ℝ² ≃ᵈ ℂ := (e.toDilationEquiv.trans
    (IsometryEquiv.vaddConst (-e a)).toDilationEquiv).trans
    (DilationEquiv.mulRight (e b - e a)⁻¹ (inv_ne_zero hv))
  have hf (x : ℝ²) : f x = (e x - e a) / (e b - e a) := by
    change (e x + -e a) * (e b - e a)⁻¹ = _
    rw [← sub_eq_add_neg, div_eq_mul_inv]
  have fa : f a = 0 := by simp [hf]
  have fb : f b = 1 := by rw [hf]; exact div_self hv
  obtain ⟨g, ga, gb, gc⟩ : ∃ g : ℝ² ≃ᵈ ℂ, g a = 0 ∧ g b = 1 ∧ g c = ⟨1 / 2, √3 / 2⟩ := by
    rcases L2 h0 h1 with hp | hm
    · exact ⟨f, fa, fb, (hf c).trans hp⟩
    · refine ⟨f.trans Complex.conjLIE.toIsometryEquiv.toDilationEquiv, ?_, ?_, ?_⟩
      · simp [DilationEquiv.trans_apply, fa]
      · simp [DilationEquiv.trans_apply, fb]
      · simpa [DilationEquiv.trans_apply, hf] using hm
  refine ⟨g.trans e.symm.toDilationEquiv, ?_⟩
  have coords (z : ℂ) : e.symm z = !₂[z.re, z.im] := by
    apply e.injective
    simp only [IsometryEquiv.apply_symm_apply]
    apply Complex.ext <;> norm_num [e, Complex.mul_re, Complex.mul_im]
  simp [equiTriangle, Set.image_insert_eq, DilationEquiv.trans_apply,
    IsometryEquiv.toDilationEquiv_apply, ga, gb, gc, coords]
