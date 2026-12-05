import OMAStatements.S_mo_156684
import Mathlib

open MeasureTheory ComplexConjugate

theorem OMA.solution : type_of% @OMA.S_mo_156684.main := by
  intro Ω _ μ _ n x G _ _ hint horth i
  set a : Fin n → ℂ := fun j => (1 - G) i j with ha
  have hw : ∀ ω, ((1 - G).mulVec (x ω)) i = ∑ j, a j * x ω j := fun ω => rfl
  have hpt : ∀ ω, ((‖((1 - G).mulVec (x ω)) i‖ ^ 2 : ℝ) : ℂ) =
      ∑ j, ∑ k, a j * conj (a k) * (x ω j * conj (x ω k)) := by
    intro ω
    rw [hw, Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul]; ring
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [hpt]
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun k _ =>
    (hint j k).const_mul _)]
  simp_rw [integral_finsetSum _ (fun k _ => (hint _ k).const_mul _), integral_const_mul, horth]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
  simp only [if_true, mul_one]
  rw [Complex.mul_conj']
