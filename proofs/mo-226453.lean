import OMAStatements.S_mo_226453
import Mathlib
open MeasureTheory OMA.S_mo_226453
open scoped ComplexConjugate
private def f (w : I → ℂ) (k : ℕ) (x : I) := (x.val : ℂ)^k * w x
private theorem hf {ν : Measure I} {w : I → ℂ} (h : Integrable w ν) (k : ℕ) : Integrable (f w k) ν := by
  apply h.mono _ (Filter.Eventually.of_forall fun x => ?_)
  · exact ((Continuous.pow (Complex.continuous_ofReal.comp continuous_subtype_val) k).aestronglyMeasurable.mul h.aestronglyMeasurable)
  · dsimp [f]; rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) (abs_le.mpr x.property))
private theorem hk (n : ℕ) (x y : I) : kernel n x y = ∑ k ∈ Finset.range n, ((x.val : ℂ)*(y.val : ℂ))^k := by
  unfold kernel; dsimp only; split_ifs with h
  · simp [h]
  · exact (geom_sum_eq h n).symm
private theorem energy {ν : Measure I} {w : I → ℂ} (h : Integrable w ν) (n : ℕ) :
    (∫ x, (∫ y, kernel n x y * w x * conj (w y) ∂ν) ∂ν).re = ∑ k ∈ Finset.range n, ‖moment ν w k‖^2 := by
  have inner (x : I) : (∫ y, kernel n x y * w x * conj (w y) ∂ν) = ∑ k ∈ Finset.range n, f w k x * conj (moment ν w k) := by
    simp_rw [hk, Finset.sum_mul]
    have eqn (k : ℕ) (y : I) : ((x.val : ℂ)*(y.val : ℂ))^k * w x * conj (w y) = f w k x * conj (f w k y) := by simp [f, mul_pow, mul_comm, mul_assoc]
    simp_rw [eqn]
    have hc (k : ℕ) : Integrable (fun y => conj (f w k y)) ν := Complex.conjCLE.integrable_comp_iff.mpr (hf h k)
    rw [integral_finsetSum _ (f := fun k y => f w k x * conj (f w k y)) (fun k _ => (hc k).const_mul _)]
    simp only [integral_const_mul, integral_conj, moment, f]
  simp_rw [inner]
  rw [integral_finsetSum _ (f := fun k x => f w k x * conj (moment ν w k)) (fun k _ => (hf h k).mul_const _)]
  simp [integral_mul_const, f, moment, Complex.mul_conj, Complex.sq_norm, Complex.re_sum]
theorem OMA.solution : type_of% @OMA.S_mo_226453.main := by
  intro ν _ w h
  simp_rw [energy h]
  constructor
  · intro hs; exact ⟨_, fun n => hs.sum_le_tsum _ (fun _ _ => sq_nonneg _)⟩
  · rintro ⟨B,hB⟩; apply summable_of_sum_le (fun _ => sq_nonneg _) (c := B); intro s
    obtain ⟨n, hn⟩ := s.exists_nat_subset_range
    exact (Finset.sum_le_sum_of_subset_of_nonneg hn (fun _ _ _ => sq_nonneg _)).trans (hB n)
