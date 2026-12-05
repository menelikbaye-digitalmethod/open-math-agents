import OMAStatements.S_mo_275765
import Mathlib
open OMA.S_mo_275765 MvPolynomial
namespace CircleExample
abbrev P := MvPolynomial (Fin 2) ℝ
noncomputable def a : P := X 0 ^ 2 + X 1 ^ 2 - C 4
noncomputable def b : P := X 0 ^ 2 + X 1 ^ 2 - X 0
noncomputable def F : Fin 1 → P := fun _ => a*b
private lemma av (x : Pt 2) : eval x a = x 0 ^ 2 + x 1 ^ 2 - 4 := by simp [a]
private lemma bv (x : Pt 2) : eval x b = x 0 ^ 2 + x 1 ^ 2 - x 0 := by simp [b]
private lemma gx (x : Pt 2) : grad (a*b) x 0 = 2*x 0 * eval x b + eval x a * (2*x 0-1) := by simp [grad,a,b,pderiv_X]; ring
private lemma gy (x : Pt 2) : grad (a*b) x 1 = 2*x 1 * eval x b + eval x a * (2*x 1) := by simp [grad,a,b,pderiv_X]; ring
private lemma sep (x : Pt 2) (h : eval x a = 0) : eval x b ≠ 0 := by rw [av] at h; rw [bv]; intro e; nlinarith [sq_nonneg (x 1),sq_nonneg (x 0-4)]
end CircleExample
open CircleExample
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_275765.main) := by
  intro H
  have origin : (0 : Pt 2) ∈ zeros F := by intro i; simp [F,b]
  have reg : ∀ x ∈ zeros F, LinearIndependent ℝ (fun i => grad (F i) x) := by
    intro x hx
    apply linearIndependent_unique_iff.mpr
    intro z
    have u := congrFun z (0 : Fin 2)
    have v := congrFun z (1 : Fin 2)
    change grad (a*b) x 0 = 0 at u
    change grad (a*b) x 1 = 0 at v
    rw [gx] at u
    rw [gy] at v
    have e := hx (0 : Fin 1)
    change eval x (a*b) = 0 at e
    rw [map_mul,mul_eq_zero] at e
    rcases e with e|e
    · have d := sep x e
      simp [e,d] at u v
      rw [av] at e
      nlinarith
    · have d : eval x a ≠ 0 := fun h => sep x h e
      simp [e,d] at u v
      rw [bv] at e
      nlinarith
  obtain ⟨U,_,sub,fin⟩ := H 2 1 (by decide) (by decide) F ⟨_,origin⟩ reg
  have hf := (fin 0 (sub origin)).image (fun s : Pt 2 × Pt 1 => s.1 0)
  apply (Set.Ioo_infinite (show (0:ℝ) < 1 by norm_num)).not_finite
  apply hf.subset
  intro t ht
  obtain ⟨ht0,ht1⟩ := ht
  let x : Pt 2 := ![t,Real.sqrt (4-t^2)]
  have hsq := Real.sq_sqrt (show 0 ≤ 4-t^2 by nlinarith [mul_nonneg (le_of_lt ht0) (le_of_lt (show 0 < 1-t by linarith))])
  have e : eval x a = 0 := by rw [av]; change t^2 + Real.sqrt (4-t^2)^2-4=0; linarith
  refine ⟨(x,fun _ => (2*eval x b)⁻¹), ⟨?_,?_⟩,rfl⟩
  · intro i; simp [F,e]
  · intro j
    fin_cases j <;> simp [F,gx,gy,e] <;> field_simp [sep x e]
