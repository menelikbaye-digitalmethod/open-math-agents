import Mathlib
/-!
# A mixed root-degree term in the Lie algebra differential
In sl₂, let E,F,H be the standard positive-root, negative-root, and
Cartan matrices, and let η be 1 on H and 0 on E,F. Then the
Chevalley–Eilenberg differential satisfies dη(E,F)=−1. Thus the
differential of a Cartan one-form has a nonzero positive/negative mixed
component, an obstruction to a strict three-term differential that raises
only one of the three root degrees at a time.
Source: https://mathoverflow.net/questions/376719
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_376719

noncomputable def E : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;0,0]
noncomputable def F : Matrix (Fin 2) (Fin 2) ℂ := !![0,0;1,0]
noncomputable def H : Matrix (Fin 2) (Fin 2) ℂ := !![1,0;0,-1]
noncomputable def eta (A : Matrix (Fin 2) (Fin 2) ℂ) : ℂ := (A 0 0-A 1 1)/2
noncomputable def bracket (A B : Matrix (Fin 2) (Fin 2) ℂ) := A*B-B*A

theorem main : bracket E F = H ∧ eta E=0 ∧ eta F=0 ∧ eta H=1 ∧
  -(eta (bracket E F)) = -1 ∧
  eta (bracket H E)=0 ∧ eta (bracket H F)=0 := by sorry
end OMA.S_mo_376719