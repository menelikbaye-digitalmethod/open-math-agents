import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R1_H3_R1_H2_R2

open MvPolynomial Finset
open scoped Classical BigOperators

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R1_H3_R1_H2_R2.H1 := by
  intro t d htd point lineEq hlin hon hoff hinj W hW
  classical
  let Poly := MvPolynomial (Fin 2) ℝ
  let P := restrictTotalDegree (Fin 2) ℝ d
  let I := Fin t × Fin 4
  let ev : P →ₗ[ℝ] (I → ℝ) :=
    LinearMap.pi fun a : I => (aeval (point a.1 a.2) : Poly →ₐ[ℝ] ℝ).toLinearMap.comp P.subtype
  have ev_apply (F : P) (a : I) : ev F a = eval (point a.1 a.2) F.val := rfl
  let otherLines (i : Fin t) : Poly := ∏ j ∈ univ.erase i, lineEq j
  let otherPoints (i : Fin t) (k : Fin 4) : Poly :=
    ∏ l ∈ univ.erase k, ((X (0 : Fin 2) : Poly) - C (point i l 0))
  let kernelPoly (a : I) : Poly := otherLines a.1 * otherPoints a.1 a.2
  have hdeg (a : I) : (kernelPoly a).totalDegree ≤ d := by
    obtain ⟨i, k⟩ := a
    have hL : (otherLines i).totalDegree ≤ t - 1 := by
      apply (totalDegree_finsetProd _ _).trans
      calc
        (∑ j ∈ univ.erase i, (lineEq j).totalDegree) ≤ ∑ _j ∈ univ.erase i, (1 : ℕ) :=
          sum_le_sum fun j _ => hlin j
        _ = t - 1 := by simp
    have hP : (otherPoints i k).totalDegree ≤ 3 := by
      have hfactor (l : Fin 4) :
          ((X (0 : Fin 2) : Poly) - C (point i l 0)).totalDegree ≤ 1 :=
        (totalDegree_sub_C_le _ _).trans (totalDegree_X _).le
      calc
        (otherPoints i k).totalDegree ≤
            ∑ l ∈ univ.erase k, ((X (0 : Fin 2) : Poly) - C (point i l 0)).totalDegree :=
          totalDegree_finsetProd (univ.erase k) _
        _ ≤ ∑ _l ∈ univ.erase k, (1 : ℕ) :=
          sum_le_sum (f := fun l : Fin 4 => ((X (0 : Fin 2) : Poly) - C (point i l 0)).totalDegree)
            (g := fun _ => 1) (fun l _ => hfactor l)
        _ = 3 := by simp
    have ht : 0 < t := Fin.pos i
    change (otherLines i * otherPoints i k).totalDegree ≤ d
    exact (totalDegree_mul _ _).trans (by omega)
  have hv (a : I) : eval (point a.1 a.2) (kernelPoly a) ≠ 0 := by
    obtain ⟨i, k⟩ := a
    simp only [kernelPoly, otherLines, otherPoints, map_mul, map_prod, map_sub, eval_X, eval_C]
    refine mul_ne_zero (prod_ne_zero_iff.mpr fun j hj => hoff i j (mem_erase.mp hj).1.symm k) ?_
    exact prod_ne_zero_iff.mpr fun l hl =>
      sub_ne_zero.mpr fun h => (mem_erase.mp hl).1 (hinj i h).symm
  have hv_zero (a b : I) (h : a ≠ b) :
      eval (point b.1 b.2) (kernelPoly a) = 0 := by
    obtain ⟨i, k⟩ := a
    obtain ⟨j, l⟩ := b
    simp only [kernelPoly, otherLines, otherPoints, map_mul, map_prod, map_sub, eval_X, eval_C]
    by_cases hji : j = i
    · subst j
      have hlk : l ≠ k := fun he => h (by rw [he])
      rw [prod_eq_zero (mem_erase.mpr ⟨hlk, mem_univ _⟩) (sub_self _), mul_zero]
    · rw [prod_eq_zero (mem_erase.mpr ⟨hji, mem_univ _⟩) (hon j l), zero_mul]
  let Q (a : I) : P :=
    ⟨C ((eval (point a.1 a.2) (kernelPoly a))⁻¹) * kernelPoly a,
      (mem_restrictTotalDegree _ _ _).mpr ((totalDegree_mul _ _).trans
        (by simpa using hdeg a))⟩
  have hQ (a b : I) : ev (Q a) b = if a = b then 1 else 0 := by
    rw [ev_apply]
    change eval (point b.1 b.2)
      (C ((eval (point a.1 a.2) (kernelPoly a))⁻¹) * kernelPoly a) = _
    by_cases h : a = b
    · subst b
      simp [hv]
    · simp [h, hv_zero a b h]
  have hsurj : Function.Surjective ev := by
    intro f
    refine ⟨∑ a : I, f a • Q a, ?_⟩
    ext b
    simp [map_sum, Finset.sum_apply, hQ]
    exact Fintype.sum_ite_eq' b f
  have hker : LinearMap.ker ev = W := by
    ext F
    rw [LinearMap.mem_ker, hW]
    constructor
    · intro h i k
      exact congrFun h (i, k)
    · intro h
      ext a
      exact h a.1 a.2
  have hd := ev.finrank_range_add_finrank_ker
  rw [hker, LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, Fintype.card_prod] at hd
  simpa [P, I, mul_comm, add_comm] using hd
