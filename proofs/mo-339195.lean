import OMAStatements.S_mo_339195
import Mathlib

namespace OMA.P339195

open Matrix in
theorem jacobi {n : ℕ} (M : ℝ → Matrix (Fin n) (Fin n) ℂ) (M' : Matrix (Fin n) (Fin n) ℂ) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun s => M s i j) (M' i j) t) :
    HasDerivAt (fun s => (M s).det) (∑ i, ((M t).updateCol i (fun k => M' k i)).det) t := by
  have e : (fun s => (M s).det) =
      fun s => ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, M s (σ i) i :=
    funext fun s => det_apply' _
  rw [e]
  have hd : HasDerivAt (fun s => ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, M s (σ i) i)
      (∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∑ i, (∏ j ∈ Finset.univ.erase i, M t (σ j) j) • M' (σ i) i) t := by
    apply HasDerivAt.fun_sum
    intro σ _
    apply HasDerivAt.const_mul
    apply HasDerivAt.fun_finsetProd
    intro i _
    exact h (σ i) i
  convert hd using 1
  simp_rw [det_apply', Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), smul_eq_mul, updateCol_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [updateCol_ne (Finset.ne_of_mem_erase hj)]

end OMA.P339195

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_339195.main := by
  intro n X A hX y₁ hy₁ y₂ hy₂
  apply Polynomial.funext
  intro lam
  rw [eval_charpoly, eval_charpoly]
  have hder : ∀ t > 0, HasDerivAt (fun s => (scalar (Fin n) lam - X s).det) 0 t := by
    intro t ht
    have hj := OMA.P339195.jacobi (fun s => scalar (Fin n) lam - X s)
      ((scalar (Fin n) lam - X t) * A t - A t * (scalar (Fin n) lam - X t)) t (by
        intro i j
        have h1 : HasDerivAt (fun s => (scalar (Fin n) lam - X s) i j)
            (-(-(A t * X t - X t * A t) i j)) t := (hX t ht i j).const_sub _
        refine h1.congr_deriv ?_
        have hc : A t * scalar (Fin n) lam = scalar (Fin n) lam * A t :=
          (scalar_commute lam (fun r => Commute.all _ _) (A t)).eq.symm
        rw [mul_sub, sub_mul, hc]
        simp only [Matrix.sub_apply]
        ring_nf)
    convert hj using 1
    set M := scalar (Fin n) lam - X t
    have hcr : ∀ i, (M.updateCol i (fun k => (M * A t - A t * M) k i)).det
        = ∑ k, adjugate M i k * (M * A t - A t * M) k i := by
      intro i
      rw [← cramer_apply, cramer_eq_adjugate_mulVec]
      rfl
    simp_rw [hcr]
    have htr : ∑ i, ∑ k, adjugate M i k * (M * A t - A t * M) k i
        = trace (adjugate M * (M * A t - A t * M)) := by
      simp [trace, mul_apply]
    rw [htr, mul_sub, trace_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      trace_mul_comm (adjugate M * A t) M, ← Matrix.mul_assoc, mul_adjugate, adjugate_mul]
    simp
  exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun t ht => (hder t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hder t ht).deriv) hy₁ hy₂
