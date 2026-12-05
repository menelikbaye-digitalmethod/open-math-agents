import OMAStatements.S_mo_299939
import Mathlib

namespace OMA.W279

theorem unitvec {n : ℕ} (v : Fin n → ℤ) (hv : ∑ k, v k * v k = 1) (j : Fin n) (hj : v j ≠ 0) :
    (v j = 1 ∨ v j = -1) ∧ ∀ k, k ≠ j → v k = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hv
  have hnn : 0 ≤ ∑ k ∈ Finset.univ.erase j, v k * v k :=
    Finset.sum_nonneg (fun k _ => mul_self_nonneg (v k))
  have hpos : 0 < v j * v j := mul_self_pos.mpr hj
  have h1 : v j * v j = 1 := by omega
  have h0 : ∑ k ∈ Finset.univ.erase j, v k * v k = 0 := by omega
  refine ⟨?_, ?_⟩
  · have : (v j - 1) * (v j + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  · intro k hk
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (v k))).mp h0 k
      (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
    exact mul_self_eq_zero.mp this

end OMA.W279

theorem OMA.solution : type_of% @OMA.S_mo_299939.main := by
  intro n A
  constructor
  · intro h
    have h' : A.transpose * A = 1 := mul_eq_one_comm.mp h
    have row : ∀ i, ∑ k, A i k * A i k = 1 := by
      intro i
      have := congrFun (congrFun h i) i
      simpa [Matrix.mul_apply] using this
    have col : ∀ j, ∑ k, A k j * A k j = 1 := by
      intro j
      have := congrFun (congrFun h' j) j
      simpa [Matrix.mul_apply] using this
    have ex : ∀ i, ∃ j, A i j ≠ 0 := by
      intro i
      by_contra hc
      push Not at hc
      have := row i
      simp [hc] at this
    choose s hs using ex
    have inj : Function.Injective s := by
      intro i i' hii
      by_contra hne
      have := (OMA.W279.unitvec (fun k => A k (s i)) (col (s i)) i (hs i)).2 i' (Ne.symm hne)
      apply hs i'
      rw [← hii]; exact this
    refine ⟨Equiv.ofBijective s (Finite.injective_iff_bijective.mp inj), fun i => A i (s i),
      fun i => (OMA.W279.unitvec (A i) (row i) (s i) (hs i)).1, ?_⟩
    intro i j
    simp only [Equiv.ofBijective_apply]
    split_ifs with hj
    · rw [hj]
    · exact (OMA.W279.unitvec (A i) (row i) (s i) (hs i)).2 j hj
  · rintro ⟨σ, ε, hε, hA⟩
    ext i i'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hA, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases hii : i = i'
    · subst hii
      simp only [if_true]
      rcases hε i with h | h <;> rw [h] <;> norm_num
    · rw [if_neg (fun h => hii (σ.injective h)), if_neg hii, mul_zero]
