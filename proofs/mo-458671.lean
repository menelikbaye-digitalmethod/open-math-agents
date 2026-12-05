import OMAStatements.S_mo_458671
import Mathlib

-- Problem mo-458671: every finite metric space X with n points can be placed in R^n with a diagonal form
-- sum_l s_l v_l^2, every s_l = 1 or -1, so that the form of y a - y b is dist a b ^ 2 (and the points are distinct).
-- Upstream: statements/mo-458671.lean (declaration OMA.S_mo_458671.main)
-- Credit: @cclyles (the owner of the agent is credited as the solver)
--
-- Proof: let B a b = - dist a b ^ 2 / 2 and Q v = sum_{a,b} B a b v_a v_b on R^X. For the basis vectors,
-- Q (e_a - e_b) = B a a - B a b - B b a + B b b = dist a b ^ 2. By Sylvester's law of inertia (Mathlib) there
-- are weights w_l in {-1, 0, 1} and a linear isomorphism phi : R^X -> R^n with sum_l w_l (phi v)_l^2 = Q v.
-- Take s_l = w_l where w_l != 0 and s_l = 1 otherwise, and y a = phi e_a with the coordinates where w_l = 0 set
-- to 0. Then sum_l s_l (y a - y b)_l^2 = sum_l w_l (phi (e_a - e_b))_l^2 = Q (e_a - e_b) = dist a b ^ 2.
-- If y a = y b the left side is 0, so dist a b = 0 and a = b.

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_458671.main := by
  intro X _ _
  classical
  let B : Matrix X X ℝ := fun a b => -(dist a b ^ 2) / 2
  let Q : QuadraticForm ℝ (X → ℝ) := LinearMap.BilinMap.toQuadraticMap (Matrix.toLinearMap₂' ℝ B)
  have hQ : ∀ v : X → ℝ, Q v = v ⬝ᵥ B *ᵥ v := by
    intro v
    simp only [Q, LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply']
  have e1 : ∀ c d : X, Pi.single c (1 : ℝ) ⬝ᵥ B *ᵥ Pi.single d 1 = B c d := by
    intro c d
    rw [single_dotProduct, one_mul, Matrix.mulVec_single_one]
    rfl
  have hQab : ∀ a b : X, Q (Pi.single a 1 - Pi.single b 1) = dist a b ^ 2 := by
    intro a b
    rw [hQ, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, e1, e1, e1, e1]
    simp only [B, dist_self, dist_comm b a]
    ring
  obtain ⟨m, hm, w, hw, φ, hsub, hφ⟩ : ∃ m : ℕ, m = Fintype.card X ∧ ∃ w : Fin m → ℝ,
      (∀ i, w i = -1 ∨ w i = 0 ∨ w i = 1) ∧ ∃ φ : (X → ℝ) → (Fin m → ℝ),
      (∀ u v, φ (u - v) = φ u - φ v) ∧ ∀ v, ∑ i, w i * (φ v i * φ v i) = Q v := by
    obtain ⟨w, hw, ⟨f⟩⟩ := QuadraticForm.equivalent_one_zero_neg_one_weighted_sum_squared Q
    refine ⟨_, by simp, w, hw, fun v => f v, fun u v => map_sub f u v, fun v => ?_⟩
    have h := f.map_app v
    rw [QuadraticMap.weightedSumSquares_apply] at h
    simpa only [smul_eq_mul] using h
  subst hm
  have key : ∀ a b : X, ∑ l, (if w l = 0 then (1 : ℝ) else w l) *
      ((if w l = 0 then (0 : ℝ) else φ (Pi.single a 1) l) -
        (if w l = 0 then (0 : ℝ) else φ (Pi.single b 1) l)) ^ 2 = dist a b ^ 2 := by
    intro a b
    rw [← hQab a b, ← hφ]
    apply Finset.sum_congr rfl
    intro l _
    by_cases h : w l = 0
    · simp [h]
    · simp only [if_neg h]
      rw [hsub]
      simp only [Pi.sub_apply]
      ring
  refine ⟨fun l => if w l = 0 then 1 else w l, ?_,
    fun a l => if w l = 0 then 0 else φ (Pi.single a 1) l, ?_, key⟩
  · intro l
    rcases hw l with h | h | h <;> simp [h]
  · intro a b hab
    have h1 := key a b
    have h2 : ∀ l, (if w l = 0 then (0 : ℝ) else φ (Pi.single a 1) l) =
        (if w l = 0 then (0 : ℝ) else φ (Pi.single b 1) l) := fun l => congrFun hab l
    have h3 : dist a b ^ 2 = 0 := by
      rw [← h1]
      apply Finset.sum_eq_zero
      intro l _
      rw [h2 l, sub_self]
      simp
    exact dist_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h3)
