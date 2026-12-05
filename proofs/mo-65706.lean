import OMAStatements.S_mo_65706
import Mathlib
open OMA.S_mo_65706 ProbabilityTheory
open scoped BigOperators NNReal

private theorem marginal {n m : ℕ} (f : Fin n → Fin m → ℝ) (g : Fin m → ℝ) (i : Fin n) :
    (∑ z : Fin n → Fin m, (∏ j, f j (z j)) * g (z i)) =
    (∑ a, f i a * g a) * ∏ j ∈ Finset.univ.erase i, ∑ a, f j a := by
  classical
  let h (j : Fin n) (a : Fin m) := f j a * (if j = i then g a else 1)
  have hz (z : Fin n → Fin m) : (∏ j, h j (z j)) = (∏ j, f j (z j)) * g (z i) := by
    simp only [h, Finset.prod_mul_distrib]
    simp
  simp_rw [← hz]
  rw [← Fintype.prod_sum, ← Finset.mul_prod_erase Finset.univ (fun j => ∑ a, h j a) (Finset.mem_univ i)]
  congr 1
  · simp [h]
  · apply Finset.prod_congr rfl
    intro j hj
    simp [h, (Finset.mem_erase.mp hj).1]

theorem OMA.solution : type_of% @OMA.S_mo_65706.main := by
  classical
  intro n m k hk hkn hm w p hw hnorm hp v hv x s hcard hrank
  let f (i : Fin n) := weight w p v (x i)
  let d (i : Fin n) := ∑ a, f i a
  haveI : NeZero m := ⟨by omega⟩
  have hd (i : Fin n) : 0 < d i := by
    apply Finset.sum_pos
    · intro a ha
      exact mul_pos (hw a) (gaussianPDFReal_pos _ _ _ hv)
    · exact Finset.univ_nonempty
  change _ = (∑ z : Fin n → Fin m, (∏ i, f i (z i)) * (∑ i ∈ s, p (z i))) / (∑ z : Fin n → Fin m, ∏ i, f i (z i))
  rw [← Fintype.prod_sum]
  apply (eq_div_iff (ne_of_gt (Finset.prod_pos fun i _ => hd i))).2
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := s)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [marginal, ← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i)]
  change ((∑ a, f i a * p a) / d i) * (d i * _) = _
  rw [← mul_assoc, div_mul_cancel₀ _ (hd i).ne']
