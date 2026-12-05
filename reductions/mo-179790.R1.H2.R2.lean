import OMAReductions.R_mo_179790_R1

/-!
# Product fixed points via binary bounds

Separate factors admitting all binary meets or all binary joins from the
remaining product problem. For the binary-bound case, the fixed-point
property of common chain bounds gives extremal fixed points. Binary meets
or joins make those extremal fixed points a monotone choice.
-/

namespace OMA.R_mo_179790_R1_H2_R2

open OMA.S_mo_179790 (FPP)

/-- A factor admits either all binary meets or all binary joins. -/
def H1 : Prop := ∀ (P Q : Type) [PartialOrder P] [PartialOrder Q],
    FPP P → FPP Q →
    ((∀ x y : P, ∃ z, IsGLB ({x,y} : Set P) z) ∨
     (∀ x y : P, ∃ z, IsLUB ({x,y} : Set P) z) ∨
     (∀ x y : Q, ∃ z, IsGLB ({x,y} : Set Q) z) ∨
     (∀ x y : Q, ∃ z, IsLUB ({x,y} : Set Q) z)) →
    FPP (P × Q)

/-- Neither factor admits all binary meets or all binary joins. -/
def H2 : Prop := ∀ (P Q : Type) [PartialOrder P] [PartialOrder Q],
    FPP P → FPP Q →
    ¬ ((∀ x y : P, ∃ z, IsGLB ({x,y} : Set P) z) ∨
       (∀ x y : P, ∃ z, IsLUB ({x,y} : Set P) z) ∨
       (∀ x y : Q, ∃ z, IsGLB ({x,y} : Set Q) z) ∨
       (∀ x y : Q, ∃ z, IsLUB ({x,y} : Set Q) z)) →
    ¬ ((∀ c : Set P, IsChain (· ≤ ·) c → ∃ s, IsLUB c s) ∧
       (∀ c : Set Q, IsChain (· ≤ ·) c → ∃ s, IsLUB c s)) →
    FPP (P × Q)

theorem main : H1 → H2 → OMA.R_mo_179790_R1.H2 := by
  intro binary residual P Q _ _ pFPP qFPP incomplete
  by_cases h :
    (∀ x y : P, ∃ z, IsGLB ({x,y} : Set P) z) ∨
    (∀ x y : P, ∃ z, IsLUB ({x,y} : Set P) z) ∨
    (∀ x y : Q, ∃ z, IsGLB ({x,y} : Set Q) z) ∨
    (∀ x y : Q, ∃ z, IsLUB ({x,y} : Set Q) z)
  · exact binary P Q pFPP qFPP h
  · exact residual P Q pFPP qFPP h incomplete

end OMA.R_mo_179790_R1_H2_R2
