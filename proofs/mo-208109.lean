import OMAStatements.S_mo_208109
import Mathlib


namespace OMA.W282

open Matrix in
theorem sum_sq_eig {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    ∑ i, (hA.eigenvalues i) ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  have hsym : ∀ i j, A j i = A i j := fun i j => by
    have := congrFun (congrFun hA i) j
    simpa using this
  have h1 : (A * A).trace = ∑ i, ∑ j, A i j ^ 2 := by
    simp only [trace, diag, mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsym j i]; ring
  have h2 : (A * A).trace = ∑ i, (hA.eigenvalues i) ^ 2 := by
    have hs := hA.spectral_theorem
    set U := hA.eigenvectorUnitary
    set L : Matrix (Fin n) (Fin n) ℝ := diagonal (RCLike.ofReal ∘ hA.eigenvalues)
    have : A * A = Unitary.conjStarAlgAut ℝ _ U (L * L) := by
      rw [map_mul, ← hs]
    rw [this, Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]
    simp only [L, diagonal_mul_diagonal, trace_diagonal, Function.comp_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [sq]
  rw [← h1, h2]

end OMA.W282

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_208109.main := by
  intro n d x
  have hD : (OMA.S_mo_208109.D x).IsHermitian :=
    IsHermitian.ext fun i j => by simp [OMA.S_mo_208109.D, dist_comm]
  have hH : (OMA.S_mo_208109.H x).IsHermitian :=
    IsHermitian.ext fun i j => by simp [OMA.S_mo_208109.H, dist_comm]
  refine ⟨hD, hH, ?_⟩
  intro sD sH
  have eD : sD = ∑ p : Fin n × Fin n, dist (x p.1) (x p.2) ^ 2 := by
    simp only [sD, OMA.W282.sum_sq_eig]
    simp only [OMA.S_mo_208109.D, of_apply]
    exact (Fintype.sum_prod_type' (fun i j => dist (x i) (x j) ^ 2)).symm
  have eH : sH = ∑ p : Fin n × Fin n, (dist (x p.1) (x p.2) ^ 2) ^ 2 := by
    simp only [sH, OMA.W282.sum_sq_eig]
    simp only [OMA.S_mo_208109.H, of_apply]
    exact (Fintype.sum_prod_type' (fun i j => (dist (x i) (x j) ^ 2) ^ 2)).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [eD, Fintype.sum_prod_type' (fun i j => dist (x i) (x j) ^ 2)]
    simp only [OMA.S_mo_208109.H, of_apply]
  · rw [eD, eH]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => by positivity
  · rw [eD, eH]
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n × Fin n)))
      (f := fun p => dist (x p.1) (x p.2) ^ 2)
    simpa [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq] using this
