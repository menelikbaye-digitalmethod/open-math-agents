import OMAStatements.S_mo_353230

-- Credit: @menelikbaye-digitalmethod

open Matrix OMA.S_mo_353230

private def A : Matrix (Fin 3) (Fin 3) ℝ := !![0,1,1; 1,0,1; 1,1,0]
private def S : Matrix (Fin 3) (Fin 3) ℝ := !![0,1,1; -1,0,1; -1,-1,0]

private lemma third {α : Type*} (a : α) (tail : Fin 2 → α) :
    Matrix.vecCons a tail (2 : Fin 3) = tail 1 := rfl

private lemma greatest {r : ℝ} (hr : IsRealEigenvalue A r) : r ≤ 2 := by
  obtain ⟨v,hv,h⟩ := hr
  by_contra! hgt
  have rows (i : Fin 3) : (A *ᵥ v) i = r*v i := congrFun h i
  have h0 := rows 0
  have h1 := rows 1
  have h2 := rows 2
  norm_num [A, mulVec, dotProduct, Fin.sum_univ_three, third] at h0 h1 h2
  have hs : (r-2)*(v 0+v 1+v 2)=0 := by linarith only [h0,h1,h2]
  have hz := (mul_eq_zero.mp hs).resolve_left (by linarith)
  apply hv
  funext i
  change v i = 0
  apply (mul_eq_zero.mp (show (r+1)*v i=0 from ?_)).resolve_left (by linarith)
  fin_cases i <;> dsimp <;> linarith

private lemma only_zero {z : ℂ} (hz : IsComplexEigenvalue (A+S) z) : z=0 := by
  obtain ⟨v,hv,h⟩ := hz
  by_contra hn
  have rows (i : Fin 3) : ((A+S).map Complex.ofReal *ᵥ v) i = z*v i := congrFun h i
  have h0 := rows 0
  have h1 := rows 1
  have h2 := rows 2
  norm_num [A, S, mulVec, dotProduct, Fin.sum_univ_three, Matrix.map_apply, third] at h0 h1 h2
  have h2' : v 2=0 := h2.resolve_left hn
  rw [h2', mul_zero] at h1
  have h1' : v 1=0 := (mul_eq_zero.mp h1.symm).resolve_left hn
  simp only [h2', h1', mul_zero, add_zero] at h0
  have h0' : v 0=0 := (mul_eq_zero.mp h0.symm).resolve_left hn
  exact hv (funext fun i => by fin_cases i <;> assumption)

private lemma small_norm : specNorm S ≤ 7/4 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  let y := Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) S v
  have bound : ‖y‖^2 ≤ 3*‖v‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    change (∑ i : Fin 3, ((S *ᵥ (WithLp.ofLp v)) i)^2) ≤ _
    simp [S, mulVec, dotProduct, Fin.sum_univ_three]
    nlinarith [sq_nonneg (v 0-v 1+v 2)]
  change ‖y‖ ≤ 7/4*‖v‖
  nlinarith [norm_nonneg y, norm_nonneg v, sq_nonneg (‖v‖),
    sq_nonneg (‖y‖-7/4*‖v‖)]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_353230.main) := by
  intro h
  have hA : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hS : S.transpose = -S := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [S]
  have h2 : IsRealEigenvalue A 2 := by
    refine ⟨fun _ => 1, fun he => one_ne_zero (congrFun he 0), ?_⟩
    ext i
    fin_cases i <;> norm_num [A, mulVec, dotProduct, Fin.sum_univ_three, third]
  obtain ⟨z,hz,_,hb⟩ := h 3 A S 2 hA hS h2 (fun _ => greatest)
  rw [only_zero hz] at hb
  norm_num at hb
  linarith [small_norm]
