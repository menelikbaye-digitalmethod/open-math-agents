import OMAStatements.S_mo_319051
import Mathlib

open OMA.S_mo_319051 MvPolynomial

private def f (x : Aff 4) : Aff 3 := ![x 0, (x 0*x 1-1)*x 2, (x 0*x 1-1)*x 3]
private def s (u : Aff 1) : Aff 4 := ![0,u 0,0,0]
private def b (u : Aff 2) : Aff 4 := ![1,1,u 0,u 1]
private def r (x : Aff 4) : Aff 2 := ![x 2,x 3]

theorem OMA.solution : type_of% @OMA.S_mo_319051.main := by
  refine ⟨3,1,by decide, ![1,-1,1,1], f, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨(![X 0,(X 0*X 1-1)*X 2,(X 0*X 1-1)*X 3] : Fin 3 → MvPolynomial (Fin 4) ℂ) i, ?_⟩
    intro x
    fin_cases i <;> simp [f]
  · intro t x i
    have h : (t : ℂ) ≠ 0 := t.ne_zero
    fin_cases i <;> simp [f] <;> field_simp <;> ring
  · refine ⟨s,fun x _ => x 1, ?_, ?_, ?_, ?_⟩
    · intro i
      refine ⟨(![0,X 0,0,0] : Fin 4 → MvPolynomial (Fin 1) ℂ) i, ?_⟩
      intro x
      fin_cases i <;> simp [s]
    · intro i
      exact ⟨X 1, fun _ => by simp⟩
    · intro x
      funext i
      fin_cases i <;> rfl
    · ext x
      constructor
      · rintro ⟨u,rfl⟩
        change f (s u) = 0
        funext i
        fin_cases i <;> simp [f,s]
      · intro hx
        change f x = 0 at hx
        have a := congrFun hx 0
        have c := congrFun hx 1
        have e := congrFun hx 2
        simp [f] at a
        simp [f,a] at c e
        refine ⟨fun _ => x 1, ?_⟩
        funext i
        fin_cases i <;> simp [s,a,c,e]
  · refine ⟨![1,0,0], ?_, b, r, ?_, ?_, ?_, ?_⟩
    · intro h
      simpa using congrFun h 0
    · intro i
      refine ⟨(![1,1,X 0,X 1] : Fin 4 → MvPolynomial (Fin 2) ℂ) i, ?_⟩
      intro x
      fin_cases i <;> simp [b]
    · intro i
      refine ⟨(![X 2,X 3] : Fin 2 → MvPolynomial (Fin 4) ℂ) i, ?_⟩
      intro x
      fin_cases i <;> simp [r]
    · intro x
      funext i
      fin_cases i <;> rfl
    · intro x
      funext i
      fin_cases i <;> simp [f,b]
