import OMAStatements.S_mo_436238
import Mathlib
open OMA.S_mo_436238 Set
private theorem bd : SmoothBoundary (Icc (-1 : ℝ) 1) := by
  intro x hx
  rw [frontier_Icc (by norm_num : (-1:ℝ) ≤ 1)] at hx
  refine ⟨univ, isOpen_univ, mem_univ _, fun y => y^2-1, (by fun_prop), ?_, ?_⟩
  · have h := ((hasDerivAt_pow 2 x).sub_const 1).hasFDerivAt.fderiv
    rw [h]
    intro he
    have hh := DFunLike.congr_fun he (1:ℝ)
    change (1:ℝ) * (↑(2:ℕ) * x^(2-1)) = 0 at hh
    change x = -1 ∨ x = 1 at hx
    rcases hx with rfl|rfl <;> norm_num at hh
  · intro y _
    rw [frontier_Icc (by norm_num : (-1:ℝ) ≤ 1)]
    simp only [mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro (rfl|rfl) <;> norm_num
    · intro h
      rcases eq_or_ne y (-1) with e|e
      · exact Or.inl e
      · exact Or.inr (sub_eq_zero.mp ((mul_eq_zero.mp (show (y+1)*(y-1)=0 by nlinarith)).resolve_left (by intro hz; apply e; linarith)))
private theorem mor : Morse (fun x : ℝ => x^2) := by
  refine ⟨by fun_prop, ?_⟩
  intro x _ v hv
  specialize hv 1
  unfold Hess at hv
  simp only [smul_eq_mul, mul_one] at hv
  have h (t : ℝ) : deriv (fun s : ℝ => (x+t*v+s)^2) 0 = 2*(x+t*v) := by
    have hd := (((hasDerivAt_id (0:ℝ)).const_add (x+t*v)).pow 2).deriv
    change deriv (fun s : ℝ => (x+t*v+s)^2) 0 = _ at hd
    rw [hd]; simp
  simp_rw [h] at hv
  have hh := ((((hasDerivAt_id (0:ℝ)).mul_const v).const_add x).const_mul 2).deriv
  change deriv (fun t : ℝ => 2*(x+t*v)) 0 = _ at hh
  rw [hh] at hv
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_436238.main) := by
  intro H
  obtain ⟨e⟩ := H ℝ (Icc (-1) 1) (fun x => x^2) isCompact_Icc bd mor (-1) (1/2) (by norm_num) (by
    intro x hx
    have h := hx.1
    rw [frontier_Icc (by norm_num : (-1:ℝ) ≤ 1)] at h
    change x = -1 ∨ x = 1 at h
    rcases h with rfl|rfl <;> norm_num [mem_Icc])
  let y := e.invFun ⟨0, by norm_num⟩
  have h := y.property.2
  nlinarith [sq_nonneg y.val]
