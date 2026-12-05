import OMAStatements.S_mo_236825
import Mathlib
open OMA.S_mo_236825 Polynomial Finset

theorem OMA.solution : type_of% @OMA.S_mo_236825.main := by
  intro K _ _ r hr b hd hu a ha hres
  classical
  let f : I r → K[X] := fun i => ∏ j ∈ univ.erase i, (X - C (a j))
  have ev (i : I r) (t : K) : (f i).eval t = ∏ j ∈ univ.erase i, (t - a j) := by simp [f, eval_prod]
  have nz (i : I r) : (f i).eval (a i) ≠ 0 := by
    rw [ev, prod_ne_zero_iff]; intro j hj; exact sub_ne_zero.mpr (fun h => (mem_erase.mp hj).1 (ha h).symm)
  have off (i j : I r) (h : j ≠ i) : (f j).eval (a i) = 0 := by
    rw [ev]; exact prod_eq_zero (mem_erase.mpr ⟨Ne.symm h, mem_univ _⟩) (sub_self _)
  have deg (i : I r) : (f i).natDegree = r := by simp [f, natDegree_finsetProd_X_sub_C_eq_card, I]
  have cf (i : I r) : (f i).coeff r = 1 := by
    rw [← deg i]; exact (monic_prod_of_monic _ _ (fun j _ => monic_X_sub_C (a j))).coeff_natDegree
  refine ⟨f, ?_, fun i => ⟨(deg i).le, cf i⟩, fun i => ⟨nz i, off i⟩, ?_, by simpa only [cf] using hu⟩
  · rw [Fintype.linearIndependent_iff]; intro g hg i
    have e := congrArg (eval (a i)) hg
    simp only [eval_finsetSum, eval_smul, smul_eq_mul, eval_zero] at e
    rw [sum_eq_single i (fun j _ hj => by rw [off i j hj, mul_zero]) (by simp)] at e
    exact (mul_eq_zero.mp e).resolve_right (nz i)
  · intro t
    by_cases ht : ∃ i, a i = t
    · obtain ⟨k,rfl⟩ := ht
      unfold quad; apply sum_eq_zero; intro i _; apply sum_eq_zero; intro j _
      by_cases hi : i = k <;> by_cases hj : j = k <;> simp [hi,hj,hd,off]
    · let P := ∏ i, (t - a i)
      have d (i : I r) : t - a i ≠ 0 := sub_ne_zero.mpr (fun h => ht ⟨i,h.symm⟩)
      have E (i : I r) : (f i).eval t = P / (t-a i) := by
        apply (eq_div_iff (d i)).2; rw [ev]; exact prod_erase_mul _ _ (mem_univ i)
      let c := fun i j => b i j / (a i-a j)
      have term (i j : I r) : b i j * (f i).eval t * (f j).eval t = P^2 * (c i j / (t-a i) - c i j / (t-a j)) := by
        by_cases h : i = j
        · subst j; simp [hd,c]
        · simp only [E,c]; field_simp [d, sub_ne_zero.mpr (ha.ne h)]; ring
      unfold quad; simp_rw [term, ← mul_sum]; suffices H : (∑ i, ∑ j, (c i j / (t-a i) - c i j / (t-a j))) = 0 by rw [H,mul_zero]
      simp_rw [sum_sub_distrib]; rw [sum_comm (f := fun i j => c i j / (t-a j)), ← sum_sub_distrib]; apply sum_eq_zero; intro i _
      rw [← sum_div, ← sum_div, ← sub_div, ← sum_sub_distrib]; have H := hres i
      have hh (j : I r) : c i j - c j i = (b i j + b j i) / (a i-a j) := by dsimp [c]; rw [← neg_sub (a i) (a j), div_neg, sub_neg_eq_add, add_div]
      simp_rw [hh]; rw [H,zero_div]
