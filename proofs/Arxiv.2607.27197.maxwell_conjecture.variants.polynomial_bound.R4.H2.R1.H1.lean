import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R4_H2_R1
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Construct a vanishing polynomial from the kernel of evaluation on a finite sample. -/

open scoped BigOperators
open MvPolynomial

namespace OMA.MaxwellSurfaceInterpolation

/-- Fewer than (m^3) points lie on a nonzero hypersurface of total degree at most (3m). -/
theorem exists_vanishing_polynomial (T : Finset (EuclideanSpace ℝ (Fin 3))) (m : ℕ)
    (hT : T.card < m^3) :
    ∃ P : MvPolynomial (Fin 3) ℝ, P ≠ 0 ∧ P.totalDegree ≤ 3*m ∧
      ∀ x ∈ T, eval (fun i => x i) P = 0 := by
  classical
  let I := Fin 3 → Fin m
  let exponents (j : I) : Fin 3 →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (j i : ℕ))
  have hExp : Function.Injective exponents := by
    intro j k hjk
    have hfun := Finsupp.equivFunOnFinite.symm.injective hjk
    funext i
    exact Fin.ext (congrFun hfun i)
  let ev (x : T) (j : I) : ℝ :=
    (exponents j).prod (fun i e => (x.val i) ^ e)
  let E : (I → ℝ) →ₗ[ℝ] (T → ℝ) :=
    { toFun := fun c x => ∑ j, c j * ev x j
      map_add' := by
        intro c d
        ext x
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro r c
        ext x
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_assoc, Finset.mul_sum] }
  have hnoninj : ¬ Function.Injective E := by
    intro hi
    have hdim := LinearMap.finrank_le_finrank_of_injective hi
    have hle : m^3 ≤ T.card := by
      simpa [Module.finrank_pi_fintype, Fintype.card_fun, I] using hdim
    exact (not_le_of_gt hT) hle
  obtain ⟨c, hc, hcz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun he => hnoninj (LinearMap.ker_eq_bot.mp he))
  have hEc : E c = 0 := LinearMap.mem_ker.mp hc
  let P : MvPolynomial (Fin 3) ℝ := ∑ j : I, monomial (exponents j) (c j)
  have hCoeff (j : I) : coeff (exponents j) P = c j := by
    unfold P
    rw [coeff_sum, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      rw [coeff_monomial, if_neg (fun he => hkj (hExp he))]
    · simp
  refine ⟨P, ?_, ?_, ?_⟩
  · intro he
    apply hcz
    funext j
    simpa only [he, coeff_zero, Pi.zero_apply] using (hCoeff j).symm
  · apply totalDegree_finsetSum_le
    intro j _
    refine (totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_fintype]
    · calc
        _ ≤ ∑ _i : Fin 3, m := Finset.sum_le_sum fun i _ => Nat.le_of_lt (j i).isLt
        _ = _ := by simp
    · intro i
      rfl
  · intro x hx
    have he := congrFun hEc ⟨x, hx⟩
    change (∑ j, c j * ev (⟨x, hx⟩ : T) j) = 0 at he
    simpa only [P, map_sum, eval_monomial, ev] using he


end OMA.MaxwellSurfaceInterpolation

theorem OMA.solution : OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R4_H2_R1.H1 :=
  OMA.MaxwellSurfaceInterpolation.exists_vanishing_polynomial

/-- The remaining single-surface estimate suffices for the original conjecture. -/
theorem OMA.maxwell_polynomial_bound_of_single_surface :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R4_H2_R1.H2 →
    type_of% @Arxiv.«2607.27197».maxwell_conjecture.variants.polynomial_bound :=
  OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R4_H2_R1.polynomial_bound_of_surface OMA.MaxwellSurfaceInterpolation.exists_vanishing_polynomial
