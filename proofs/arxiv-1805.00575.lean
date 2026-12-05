import OMAStatements.S_arxiv_1805_00575
import Mathlib

open OMA.S_arxiv_1805_00575

namespace OMA.P1805

lemma trace_edge (n : ℕ) (hn : 0 < n) (a b : Fin n) :
    ∑ u, edgeMatrix n a b u u = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  unfold edgeMatrix
  rw [Finset.sum_sub_distrib]
  by_cases h : a = b
  · subst h
    simp
    field_simp
    norm_num
  · have h1 : ∀ u : Fin n, ¬ (u = a ∧ u = b) := fun u hu => h (hu.1.symm.trans hu.2)
    simp [h1, h]

lemma vt_fixed {m n : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (B : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ) (i0 : Fin (m + 1)) (hfix : σ i0 = i0)
    (htr : ∑ u, B i0 u u = 0) : vertexTensor σ B = 0 := by
  have hk : ∀ j : Fin m, ∃ k : Fin m, i0.succAbove k = σ (i0.succAbove j) := by
    intro j
    apply Fin.exists_succAbove_eq
    intro h
    have h2 : σ (i0.succAbove j) = σ i0 := h.trans hfix.symm
    exact Fin.succAbove_ne i0 j (σ.injective h2)
  choose κ hκ using hk
  have key : ∀ (u : Fin n) (y : Fin m → Fin n),
      ∏ i, B i ((Fin.insertNth i0 u y : Fin (m + 1) → Fin n) i)
          ((Fin.insertNth i0 u y : Fin (m + 1) → Fin n) (σ i))
        = B i0 u u * ∏ j, B (i0.succAbove j) (y j) (y (κ j)) := by
    intro u y
    rw [Fin.prod_univ_succAbove _ i0, hfix, Fin.insertNth_apply_same]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    rw [← hκ j, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
  unfold vertexTensor
  rw [← (Fin.insertNthEquiv (fun _ => Fin n) i0).sum_comp, Fintype.sum_prod_type]
  have e2 : ∀ (u : Fin n) (y : Fin m → Fin n),
      ∏ i, B i ((Fin.insertNthEquiv (fun _ => Fin n) i0) (u, y) i)
          ((Fin.insertNthEquiv (fun _ => Fin n) i0) (u, y) (σ i))
        = B i0 u u * ∏ j, B (i0.succAbove j) (y j) (y (κ j)) := fun u y => key u y
  simp only [e2]
  simp only [← Finset.mul_sum]
  rw [← Finset.sum_mul, htr, zero_mul]

lemma antisym_zero (n : ℕ) (B : Fin (n + 1) → Matrix (Fin n) (Fin n) ℝ) :
    ∑ σ : Equiv.Perm (Fin (n + 1)), ((Equiv.Perm.sign σ : ℤ) : ℝ) * vertexTensor σ B = 0 := by
  unfold vertexTensor
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro x _
  obtain ⟨r, r', hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt x (by simp)
  have hdet := Matrix.det_zero_of_row_eq
    (M := (Matrix.of fun r c => B c (x c) (x r) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) hne
    (by
      ext c
      simp [heq])
  rw [Matrix.det_apply'] at hdet
  simp only [Matrix.of_apply] at hdet
  exact hdet

lemma tangle_sum_zero (n : ℕ) (B : Fin (n + 1) → Matrix (Fin n) (Fin n) ℝ)
    (htr : ∀ i, ∑ u, B i u u = 0) :
    ∑ σ : Tangle (n + 1), ((Equiv.Perm.sign σ.val : ℤ) : ℝ) * vertexTensor σ.val B = 0 := by
  rw [← Finset.sum_subtype
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) => ∀ i, σ i ≠ i)) (by simp)
    (fun σ => ((Equiv.Perm.sign σ : ℤ) : ℝ) * vertexTensor σ B)]
  have hsub := Finset.sum_subset
    (Finset.filter_subset (fun σ : Equiv.Perm (Fin (n + 1)) => ∀ i, σ i ≠ i) Finset.univ)
    (f := fun σ => ((Equiv.Perm.sign σ : ℤ) : ℝ) * vertexTensor σ B)
    (by
      intro σ _ hσ
      have h1 : ¬ ∀ i, σ i ≠ i := fun h => hσ (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, h⟩)
      have h2 : ∃ i, σ i = i := by
        by_contra hc
        exact h1 (fun i hi => hc ⟨i, hi⟩)
      obtain ⟨i0, hi0⟩ := h2
      show ((Equiv.Perm.sign σ : ℤ) : ℝ) * vertexTensor σ B = 0
      rw [vt_fixed σ B i0 hi0 (htr i0), mul_zero])
  rw [hsub]
  exact antisym_zero n B

lemma alg (s k N v A C : ℝ) (hk : k ≠ 0) :
    s * k * (N * k⁻¹ * v * (A * C)) = N * v * C * (s * A) := by
  linear_combination (s * N * v * A * C) * (mul_inv_cancel₀ hk)

end OMA.P1805

open OMA.P1805 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1805_00575.main := by
  intro n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨fun σ => ((Equiv.Perm.sign σ.val : ℤ) : ℝ)
    * (n : ℝ) ^ σ.val.cycleFactorsFinset.card, ?_, ?_⟩
  · intro h
    have hsupp : (finRotate (n + 1)).support = Finset.univ :=
      support_finRotate_of_le (by omega)
    have hder : ∀ i, finRotate (n + 1) i ≠ i := by
      intro i
      have hi : i ∈ (finRotate (n + 1)).support := by
        rw [hsupp]
        exact Finset.mem_univ i
      exact Equiv.Perm.mem_support.mp hi
    have h2 : ((Equiv.Perm.sign (finRotate (n + 1)) : ℤ) : ℝ)
        * (n : ℝ) ^ (finRotate (n + 1)).cycleFactorsFinset.card = 0 :=
      congrFun h ⟨finRotate (n + 1), hder⟩
    rcases mul_eq_zero.mp h2 with h3 | h3
    · rcases Int.units_eq_one_or (Equiv.Perm.sign (finRotate (n + 1))) with h4 | h4
      · rw [h4] at h3
        norm_num at h3
      · rw [h4] at h3
        norm_num at h3
    · exact pow_ne_zero _ hn0 h3
  · intro τ
    have step : ∀ σ : Tangle (n + 1),
        (((Equiv.Perm.sign σ.val : ℤ) : ℝ) * (n : ℝ) ^ σ.val.cycleFactorsFinset.card)
            * pairing n σ τ
          = ∑ a : Fin (n + 1) → Fin n, ∑ b : Fin (n + 1) → Fin n,
              ((n : ℝ) ^ (n + 1) * vertexScale n τ
                  * vertexTensor τ.val (fun i => edgeMatrix n (a i) (b i)))
                * (((Equiv.Perm.sign σ.val : ℤ) : ℝ)
                  * vertexTensor σ.val (fun i => edgeMatrix n (a i) (b i))) := by
      intro σ
      have hk : (n : ℝ) ^ σ.val.cycleFactorsFinset.card ≠ 0 := pow_ne_zero _ hn0
      have e1 : pairing n σ τ = ∑ a : Fin (n + 1) → Fin n, ∑ b : Fin (n + 1) → Fin n,
          ((n : ℝ) ^ (n + 1) * vertexScale n σ * vertexScale n τ)
            * (vertexTensor σ.val (fun i => edgeMatrix n (a i) (b i))
              * vertexTensor τ.val (fun i => edgeMatrix n (a i) (b i))) := by
        unfold pairing tensorPairing
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum]
      rw [e1, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      exact alg _ _ _ _ _ _ hk
    refine (Finset.sum_congr rfl (fun σ _ => step σ)).trans ?_
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro b _
    rw [← Finset.mul_sum,
      tangle_sum_zero n (fun i => edgeMatrix n (a i) (b i))
        (fun i => trace_edge n hn (a i) (b i)), mul_zero]
