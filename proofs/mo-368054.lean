import OMAStatements.S_mo_368054
import Mathlib
open Polynomial OMA.S_mo_368054

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_368054.main) := by
  intro h
  let T : P := X^2-1
  let A : P := X^2+3
  have hA : A.natDegree = 2 := by dsimp [A]; compute_degree <;> norm_num
  have ht (x : K) : x^2-1=0 ↔ x=1 ∨ x= -1 := by
    rw [show x^2-1=(x-1)*(x+1) by ring, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  have h1 : CellMap (A^3) (27*T^2) := by
    refine ⟨?_, ?_, ?_, ?_, ⟨A,1,one_ne_zero,by simp,by simp⟩, ⟨X*(X^2-9),by dsimp [A,T]; ring,?_⟩, ?_⟩
    · intro e
      have := congrArg (eval (0:K)) e
      norm_num [T] at this
    · dsimp [T]; compute_degree <;> norm_num [hA]
    · intro x
      simpa [T] using ht x
    · intro x hx
      simp [T] at hx
      rcases (ht x).mp hx with rfl|rfl <;> norm_num [A]
    · intro x hx
      simp at hx
      rcases hx with hx|hx
      · subst x; norm_num [derivative_mul, derivative_pow]
      · simp [derivative_mul, derivative_pow]; intro e
        have hz : (18:K)=0 := by linear_combination e - 3*hx
        norm_num at hz
    · intro x hx
      simp [A,T,derivative_mul, derivative_pow] at hx ⊢
      have he : x*(x^2+3)^2*(x^2-1)*(x^2-9)=0 := by linear_combination hx/54
      rcases mul_eq_zero.mp he with he|he
      · rcases mul_eq_zero.mp he with he|he
        · rcases mul_eq_zero.mp he with he|he
          · subst x; right; left; norm_num
          · left; simp_all
        · right;right; simp [he]
      · right;left; linear_combination x^2*(x^2-9)*he
  have h2 : CellMap (X^4) (4*T) := by
    refine ⟨?_, ?_, ?_, ?_, ⟨X,X,X_ne_zero,by ring,by simp⟩, ⟨X^2-2,by dsimp [T]; ring,?_⟩, ?_⟩
    · intro e
      have := congrArg (eval (0:K)) e
      norm_num [T] at this
    · dsimp [T]; compute_degree <;> norm_num
    · intro x; simpa [T] using ht x
    · intro x hx
      simp [T] at hx
      rcases (ht x).mp hx with rfl|rfl <;> norm_num
    · intro x hx
      simp [derivative_pow] at *
      intro hx'; subst x; norm_num at hx
    · intro x hx
      simp [T,derivative_mul,derivative_pow] at hx ⊢
      have he : x^3*(x^2-2)=0 := by linear_combination hx/8
      rcases mul_eq_zero.mp he with he|he
      · left; simp_all
      · right;left; linear_combination (x^2-2)*he
  have hd := h _ _ _ _ h1 h2
  simp [natDegree_pow,hA] at hd
