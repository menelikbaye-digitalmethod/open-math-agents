import OMAStatements.S_mo_410771
import Mathlib
open Matrix OMA.S_mo_410771
private theorem coeff {I A : Type*} [Fintype I] [NormedRing A] [InnerProductSpace ℂ A] [StarRing A] [StarModule ℂ A] (e : OrthonormalBasis I ℂ A) (h : ∀ x y z : A, inner ℂ (x*y) z = inner ℂ x (z * star y)) (a : I → ℂ) (i : I) : ((cup e).mulVec (star a)) i = inner ℂ (e i) (star (coords e a)) := by
  simp [cup, Matrix.mulVec, dotProduct, coords, star_sum, inner_sum, inner_smul_right, h, mul_comm]
private theorem recover {I A : Type*} [Fintype I] [NormedAddCommGroup A] [InnerProductSpace ℂ A] (e : OrthonormalBasis I ℂ A) (a : I → ℂ) (x : A) : coords e a = x ↔ a = fun i => inner ℂ (e i) x := by
  have eqn (z : A) : coords e (fun i => inner ℂ (e i) z) = z := by
    simpa [coords, ← OrthonormalBasis.repr_apply_apply] using e.sum_repr z
  constructor
  · rintro rfl
    funext i
    classical
    simp [coords, inner_sum, inner_smul_right, e.orthonormal.inner_right_fintype]
  · rintro rfl
    exact eqn x
private theorem slide {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (c : Matrix I I ℂ) (d : Matrix J J ℂ) (f : Matrix J I ℂ) :
    (∀ a, f.mulVec (c.mulVec (star a)) = d.mulVec (star (f.mulVec a))) ↔ f * c = d * f.conjTranspose.transpose := by
  have aux (a : I → ℂ) : star (f.mulVec a) = f.conjTranspose.transpose.mulVec (star a) := by
    funext j
    simp [Matrix.mulVec, dotProduct, mul_comm]
  simp only [aux, Matrix.mulVec_mulVec]
  constructor
  · intro h
    ext j i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun (h (Pi.single i 1)) j
  · intro h a
    rw [h]
theorem OMA.solution : type_of% @OMA.S_mo_410771.main := by
  intro I J A B _ _ _ _ _ _ _ _ _ _ _ _ _ _ e g ha hb f
  refine ⟨coeff e ha, ?_, ?_⟩
  · simp only [recover, ← coeff g hb]
    exact slide _ _ _
  · simp only [recover, ← coeff e ha]
    simpa using slide (cup g) (cup e) f.conjTranspose
