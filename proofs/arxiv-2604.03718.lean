import OMAStatements.S_arxiv_2604_03718
import Mathlib

-- Proposition 2.3 of arXiv:2604.03718. Automorphisms preserve distance and reachability, so all
-- row sums of the zeta matrix equal s. The zeta matrix is the image of a polynomial matrix whose
-- value at q = 0 is the identity, so it is invertible; hence s is nonzero and the inverse has
-- all row sums 1 / s.

namespace OMA.Proof_arxiv_2604_03718

open OMA.S_arxiv_2604_03718 Polynomial

theorem dist_iso {V : Type*} (G : SimpleGraph V) (φ : G ≃g G) (u v : V) (h : G.Reachable u v) :
    G.dist (φ u) (φ v) = G.dist u v := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
    have := SimpleGraph.dist_le (p.map φ.toHom)
    simpa [hp] using this
  · have h' : G.Reachable (φ u) (φ v) := SimpleGraph.Iso.reachable_iff.mpr h
    obtain ⟨p, hp⟩ := h'.exists_walk_length_eq_dist
    have := SimpleGraph.dist_le (p.map φ.symm.toHom)
    simpa [hp] using this

theorem zeta_iso {V : Type*} (G : SimpleGraph V) (φ : G ≃g G) (u v : V) :
    zeta G (φ u) (φ v) = zeta G u v := by
  classical
  unfold zeta
  simp only [Matrix.of_apply]
  by_cases h : G.Reachable u v
  · have h' : G.Reachable (φ u) (φ v) := SimpleGraph.Iso.reachable_iff.mpr h
    rw [if_pos h, if_pos h', dist_iso G φ u v h]
  · have h' : ¬ G.Reachable (φ u) (φ v) := fun h' => h (SimpleGraph.Iso.reachable_iff.mp h')
    rw [if_neg h, if_neg h']

open Classical in
theorem zeta_det {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    (zeta G).det ≠ 0 := by
  let P : Matrix V V ℚ[X] :=
    Matrix.of fun x y => if G.Reachable x y then (X : ℚ[X]) ^ G.dist x y else 0
  have hZ : zeta G = (algebraMap ℚ[X] (RatFunc ℚ)).mapMatrix P := by
    ext x y
    unfold zeta
    simp only [P, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    split_ifs <;> simp
  have hP : (evalRingHom (0 : ℚ)).mapMatrix P = 1 := by
    ext x y
    simp only [P, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, coe_evalRingHom]
    by_cases hxy : x = y
    · subst hxy
      simp
    · rw [Matrix.one_apply_ne hxy]
      by_cases h : G.Reachable x y
      · have : G.dist x y ≠ 0 := fun h0 => hxy (h.dist_eq_zero_iff.mp h0)
        simp [h, this]
      · simp [h]
  have hdP : P.det ≠ 0 := by
    intro h0
    have := RingHom.map_det (evalRingHom (0 : ℚ)) P
    rw [hP, h0] at this
    simp at this
  rw [hZ, ← RingHom.map_det]
  exact fun h => hdP ((IsFractionRing.injective ℚ[X] (RatFunc ℚ)) (by simpa using h))

theorem main_proof {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : ∀ x y : V, ∃ φ : G ≃g G, φ x = y) (g : V) :
    magnitude G = (Fintype.card V : RatFunc ℚ) / ∑ x, zeta G g x := by
  set s : RatFunc ℚ := ∑ x, zeta G g x with hs
  have hrow : ∀ x, ∑ y, zeta G x y = s := by
    intro x
    obtain ⟨φ, rfl⟩ := hG g x
    rw [hs, ← Equiv.sum_comp φ.toEquiv]
    exact Finset.sum_congr rfl fun y _ => zeta_iso G φ g y
  have hdet : IsUnit (zeta G).det := isUnit_iff_ne_zero.mpr (zeta_det G)
  have hmul : (zeta G).mulVec (fun _ => (1 : RatFunc ℚ)) = fun _ => s := by
    ext x
    simp [Matrix.mulVec, dotProduct, hrow]
  have hinv : (zeta G)⁻¹.mulVec (fun _ => s) = fun _ => (1 : RatFunc ℚ) := by
    rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hrow' : ∀ x, s * ∑ y, (zeta G)⁻¹ x y = 1 := by
    intro x
    have := congrFun hinv x
    simp only [Matrix.mulVec, dotProduct] at this
    rw [← this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => mul_comm _ _
  have hs0 : s ≠ 0 := by
    intro h0
    have := hrow' g
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  have hrow2 : ∀ x, ∑ y, (zeta G)⁻¹ x y = s⁻¹ := fun x =>
    eq_inv_of_mul_eq_one_right (hrow' x)
  unfold magnitude
  rw [Finset.sum_congr rfl fun x _ => hrow2 x]
  simp [div_eq_mul_inv]

end OMA.Proof_arxiv_2604_03718

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_03718.main :=
  @OMA.Proof_arxiv_2604_03718.main_proof
