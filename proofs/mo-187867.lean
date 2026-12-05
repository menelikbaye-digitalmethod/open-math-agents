import OMAStatements.S_mo_187867
import Mathlib
open OMA.S_mo_187867
namespace OMA
private def j (x v : V) : V := ![-v 1,v 0,-v 3,v 2,x 0*v 4-(1+x 0^2)*v 5,v 4-x 0*v 5]
private def e : V := ![1,0,0,0,0,0]
private def f : V := ![0,0,0,0,1,0]
end OMA
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_187867.main) := by
 intro h
 specialize h OMA.j ?_ ?_ ?_ ?_ ?_ 0 OMA.e OMA.f
 · intro z hz
   have h₁ (i : Fin 6) : AnalyticAt ℝ (fun x : V × V => x.1 i) z := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) i).comp (ContinuousLinearMap.fst ℝ V V)).analyticAt _
   have h₂ (i : Fin 6) : AnalyticAt ℝ (fun x : V × V => x.2 i) z := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) i).comp (ContinuousLinearMap.snd ℝ V V)).analyticAt _
   apply AnalyticAt.pi
   intro i
   fin_cases i <;> simp [OMA.j] <;> fun_prop (disch := first | apply h₁ | apply h₂)
 · intro x u v
   ext i
   fin_cases i <;> simp [OMA.j] <;> ring
 · intro x r v
   ext i
   fin_cases i <;> simp [OMA.j] <;> ring
 · intro x v
   ext i
   fin_cases i <;> simp [OMA.j] <;> ring
 · intro p q
   ext i
   fin_cases i <;> simp [OMA.j,inc,ii]
 have hh := congrFun h 5
 simp [nij,d,OMA.j,OMA.e,OMA.f] at hh
