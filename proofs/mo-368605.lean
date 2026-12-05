import OMAStatements.S_mo_368605
import Mathlib

/-!
For an eigenvector v and an index i maximizing |v i|, |λ| |v i| = |Σ_j A_ij v_j| ≤ (Σ_j |A_ij|) |v i|,
so |λ| ≤ S := Σ_{i,j} |A_ij|. Hence λ ∈ L² (S is a finite sum of L² functions), and Chebyshev gives
P(|λ − Eλ| ≥ c) ≤ Var λ / c² ≤ E[λ²] / c² ≤ E[S²] / c².
-/

namespace OMA.P368605

open MeasureTheory ProbabilityTheory

theorem eig_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (l : ℝ)
    (h : Module.End.HasEigenvalue (Matrix.toLin' A) l) :
    |l| ≤ ∑ i : Fin n, ∑ j : Fin n, |A i j| := by
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  have hv0 : v ≠ 0 := hv.2
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra hc
    apply hv0
    funext k
    exact absurd ⟨k, Finset.mem_univ k⟩ hc
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun k => |v k|) hne
  have hvi : 0 < |v i| := by
    by_contra hc
    apply hv0
    funext k
    have := hi k (Finset.mem_univ k)
    have h0 : |v k| = 0 := le_antisymm (le_trans this (not_lt.1 hc)) (abs_nonneg _)
    simpa using h0
  have e : l * v i = ∑ j, A i j * v j := by
    have := congrFun hv.apply_eq_smul i
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct] at this
    linarith
  have h1 : |l| * |v i| ≤ (∑ j, |A i j|) * |v i| := by
    rw [← abs_mul, e, Finset.sum_mul]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hi j (Finset.mem_univ j)) (abs_nonneg _)
  have h2 : |l| ≤ ∑ j, |A i j| := le_of_mul_le_mul_right h1 hvi
  exact le_trans h2 (Finset.single_le_sum (f := fun i => ∑ j, |A i j|)
    (fun k _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i))

theorem solve {Ω : Type*} {m : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (A : Ω → Matrix (Fin n) (Fin n) ℝ)
    (lam : Ω → ℝ)
    (hA : ∀ i j : Fin n, Measurable fun ω => (A ω) i j)
    (hA2 : ∀ i j : Fin n, Integrable (fun ω => (A ω i j)^2) μ)
    (hlam : Measurable lam)
    (heig : ∀ ω, Module.End.HasEigenvalue (Matrix.toLin' (A ω)) (lam ω) ∧
       (∀ z : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (A ω)) z → z ≤ lam ω))
    (c : ℝ) (hc : 0 < c) :
    μ {ω | c ≤ |lam ω - μ[lam]|} ≤
         ENNReal.ofReal
            ((∫ ω, (∑ i : Fin n, ∑ j : Fin n, |A ω i j|)^2 ∂μ) / c^2) := by
  set Sf : Ω → ℝ := fun ω => ∑ i : Fin n, ∑ j : Fin n, |A ω i j| with hSf
  have hmemA : ∀ i j, MemLp (fun ω => |A ω i j|) 2 μ := by
    intro i j
    have hm : MemLp (fun ω => A ω i j) 2 μ :=
      (memLp_two_iff_integrable_sq (hA i j).aestronglyMeasurable).2 (hA2 i j)
    exact hm.abs
  have hS : MemLp Sf 2 μ := by
    exact memLp_finset_sum (Finset.univ : Finset (Fin n))
      (fun i _ => memLp_finset_sum (Finset.univ : Finset (Fin n)) (fun j _ => hmemA i j))
  have hbound : ∀ ω, |lam ω| ≤ Sf ω := fun ω => eig_bound (A ω) (lam ω) (heig ω).1
  have hL : MemLp lam 2 μ := by
    refine hS.of_le hlam.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact le_trans (hbound ω) (le_abs_self _)
  refine le_trans (meas_ge_le_variance_div_sq hL hc) (ENNReal.ofReal_le_ofReal ?_)
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine le_trans (variance_le_expectation_sq hlam.aestronglyMeasurable) ?_
  apply integral_mono hL.integrable_sq hS.integrable_sq
  intro ω
  have h0 : 0 ≤ |lam ω| := abs_nonneg _
  have := hbound ω
  show lam ω ^ 2 ≤ Sf ω ^ 2
  nlinarith [sq_abs (lam ω)]

end OMA.P368605

theorem OMA.solution : type_of% @OMA.S_mo_368605.main := by
  intro Ω m μ _ n A lam hA hA2 hlam heig c hc
  exact OMA.P368605.solve μ n A lam hA hA2 hlam heig c hc
