import OMAStatements.S_mo_320947

open OMA.S_mo_320947
open scoped Topology

namespace HarmonicRankExample

private def f (p : Point 3) : Point 3 :=
  ![(1 - 5*(p 2)^2)*p 0 - p 2*p 1, (1 - 5*(p 2)^2)*p 1 + p 2*p 0, p 2]

private def w (p : Point 3) : Point 3 :=
  ![((p 0)^2 + (p 1)^2 - 4*(p 2)^2)*p 0 - p 2*p 1,
    ((p 0)^2 + (p 1)^2 - 4*(p 2)^2)*p 1 + p 2*p 0, p 2]

private lemma coord (p : Point 3) (i : Fin 3) : AnalyticAt ℝ (fun q : Point 3 => q i) p :=
  (ContinuousLinearMap.proj (R := ℝ) i : Point 3 →L[ℝ] ℝ).analyticAt p

private lemma fAnalytic (p : Point 3) (i : Fin 3) : AnalyticAt ℝ (fun q => f q i) p := by
  fin_cases i <;>
    first
    | exact ((analyticAt_const.sub (analyticAt_const.mul ((coord p 2).pow 2))).mul
        (coord p 0)).sub ((coord p 2).mul (coord p 1))
    | exact ((analyticAt_const.sub (analyticAt_const.mul ((coord p 2).pow 2))).mul
        (coord p 1)).add ((coord p 2).mul (coord p 0))
    | exact coord p 2

private lemma wAnalytic (p : Point 3) (i : Fin 3) : AnalyticAt ℝ (fun q => w q i) p := by
  have hc : AnalyticAt ℝ (fun q : Point 3 => (q 0)^2 + (q 1)^2 - 4*(q 2)^2) p :=
    (((coord p 0).pow 2).add ((coord p 1).pow 2)).sub (analyticAt_const.mul ((coord p 2).pow 2))
  fin_cases i
  · exact (hc.mul (coord p 0)).sub ((coord p 2).mul (coord p 1))
  · exact (hc.mul (coord p 1)).add ((coord p 2).mul (coord p 0))
  · exact coord p 2

private lemma jf (p : Point 3) : jac f p =
    !![1-5*(p 2)^2, -(p 2), -10*p 2*p 0 - p 1;
       p 2, 1-5*(p 2)^2, -10*p 2*p 1 + p 0;
       0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp (disch := fun_prop) [jac, partialAt, f, Function.update_apply, deriv_fun_add,
      deriv_fun_sub, deriv_fun_mul, deriv_fun_pow', Finset.sum_range_succ] <;> ring <;> simp

private lemma jw (p : Point 3) : jac w p =
    !![3*(p 0)^2+(p 1)^2-4*(p 2)^2, 2*p 1*p 0-p 2, -8*p 2*p 0-p 1;
       2*p 0*p 1+p 2, (p 0)^2+3*(p 1)^2-4*(p 2)^2, -8*p 2*p 1+p 0;
       0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp (disch := fun_prop) [jac, partialAt, w, Function.update_apply, deriv_fun_add,
      deriv_fun_sub, deriv_fun_mul, deriv_fun_pow', Finset.sum_range_succ] <;> ring <;> simp

private lemma harmonic (p : Point 3) (i : Fin 3) :
    ∑ j, partialAt (partialAt (fun q => w q i) j) j p = 0 := by
  change ∑ j, partialAt (fun q => jac w q i j) j p = 0
  simp_rw [jw]
  fin_cases i <;>
    simp (disch := fun_prop) [Fin.sum_univ_succ, partialAt, Function.update_apply, deriv_fun_add,
      deriv_fun_sub, deriv_fun_mul, deriv_fun_pow', Finset.sum_range_succ] <;> ring <;> simp

private lemma inside (p : Point 3) (hp : radiusSq p < 1) : diskJac w p = jac w p := by
  have hc : Continuous (fun q : Point 3 => radiusSq q) := by unfold radiusSq; fun_prop
  have hn : disk 3 ∈ 𝓝 p := Filter.mem_of_superset ((isOpen_lt hc continuous_const).mem_nhds hp)
    (fun q (hq : radiusSq q < 1) => (show radiusSq q ≤ 1 from hq.le))
  ext i j
  unfold diskJac jac partialAt
  rw [fderivWithin_of_mem_nhds hn]
  exact ((wAnalytic p i).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    (p j) (hasDerivAt_update p j (p j)) (by simp)).deriv.symm

private lemma data : DirichletData f w := by
  refine ⟨fun p _ i => fAnalytic p i, ?_, ?_, ?_, ?_⟩
  · intro p _
    rw [jf, Matrix.det_fin_three]
    simp
    by_cases hz : p 2 = 0
    · simp [hz]
    · nlinarith [sq_nonneg (1-5*(p 2)^2), sq_pos_of_ne_zero hz]
  · exact (continuous_pi fun i => continuous_iff_continuousAt.2
      (fun p => (wAnalytic p i).continuousAt)).continuousOn
  · exact fun p _ i => ⟨(wAnalytic p i).contDiffAt, harmonic p i⟩
  · intro p hp
    simp [radiusSq, Fin.sum_univ_succ] at hp
    ext i
    fin_cases i <;> simp [f,w] <;> first | (left; linarith) | linarith

private def axis (t : ℝ) : Point 3 := ![0,0,t]

private lemma axisDet (t : ℝ) (ht : t^2 < 1) :
    (diskJac w (axis t)).det = 16*t^4 + t^2 := by
  rw [inside, jw, Matrix.det_fin_three]
  · simp [axis]; ring
  · simpa [axis, radiusSq, Fin.sum_univ_succ] using ht

private lemma accumulates : axis 0 ∈ closure {q | q ∈ disk 3 ∧ 0 < (diskJac w q).det} := by
  apply Metric.mem_closure_iff.2
  intro ε hε
  let t := min ε 1 / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have hte : t < ε := by dsimp [t]; linarith [min_le_left ε 1]
  have hto : t < 1 := by dsimp [t]; linarith [min_le_right ε 1]
  have hsq : t^2 < 1 := by nlinarith [mul_pos (sub_pos.mpr hto) (by linarith : 0 < 1+t)]
  refine ⟨axis t, ⟨?_, ?_⟩, ?_⟩
  · simpa [disk, radiusSq, axis, Fin.sum_univ_succ] using le_of_lt hsq
  · rw [axisDet t hsq]; positivity
  · apply (dist_pi_lt_iff hε).2
    intro j
    fin_cases j <;> simp [axis, Real.dist_eq, abs_of_pos ht, hε, hte]

private lemma rankBound : (diskJac w (axis 0)).rank ≤ 1 := by
  have h : diskJac w (axis 0) = Matrix.vecMulVec (![0,0,1] : Point 3) ![0,0,1] := by
    rw [inside, jw]
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.vecMulVec, axis] <;> rfl
    · norm_num [radiusSq, axis, Fin.sum_univ_succ]
  rw [h]
  exact Matrix.rank_vecMulVec_le _ _

end HarmonicRankExample

open HarmonicRankExample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_320947.main) := by
  intro h
  obtain ⟨strong, weak⟩ := h 3 f w data
  have hp : axis 0 ∈ disk 3 := by
    change radiusSq (axis 0) ≤ 1
    simp only [radiusSq, Fin.sum_univ_three]
    change (0 : ℝ)^2 + 0^2 + 0^2 ≤ 1
    norm_num
  have hs : (diskJac w (axis 0)).det = 0 := by rw [axisDet 0 (by norm_num)]; norm_num
  have h₁ := strong _ hp
  have h₂ := weak _ hp hs accumulates
  have h₃ := rankBound
  omega
