import Mathlib

/-!
# Adjoint spectrum, range defects and ladder operators

Source: https://mathoverflow.net/questions/349310

For a densely defined Hilbert-space operator the adjoint eigenspace is the
orthogonal complement of the shifted range. For a closed operator the
resolvent sets are complex conjugate. On the maximal square-summable
sequence domains the annihilator has every eigenvalue and the creator
has none, while no shifted creator is onto. Even generalized eigenvectors
of the creator vanish on every continuous test-space rigging in which the
finite oscillator vectors are dense and the annihilator acts as usual.
-/

namespace OMA.S_mo_349310
open Complex
open scoped LinearPMap
noncomputable def shifted {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T:E →ₗ.[ℂ] E) (z:ℂ) : T.domain →ₗ[ℂ] E :=
  T.toFun-z • T.domain.subtype
def inverseAt {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T:E →ₗ.[ℂ] E) (z:ℂ) : Prop :=
  ∃ R:E→L[ℂ] E,(∀ x:T.domain,R (shifted T z x)=x.val) ∧
    ∀ v:E,∃ x:T.domain,x.val=R v ∧ shifted T z x=v
def sqSeq (x:ℕ→ℂ) := Summable (fun n => ‖x n‖^2)
noncomputable def lower (x:ℕ→ℂ) (n:ℕ) : ℂ := Real.sqrt (n+1:ℝ)*x (n+1)
noncomputable def raiseOp (x:ℕ→ℂ) : ℕ→ℂ
  | 0 => 0
  | n+1 => Real.sqrt (n+1:ℝ)*x n

theorem main : (∀ (E:Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T:E →ₗ.[ℂ] E),Dense (T.domain:Set E) → ∀ z:ℂ,
    (∀ y:E,(∃ h:y∈T.adjoint.domain,T.adjoint ⟨y,h⟩=star z • y) ↔
      y∈(LinearMap.range (shifted T z)).orthogonal) ∧
    (T.IsClosed → (inverseAt T z ↔ inverseAt T.adjoint (star z)))) ∧
  (∀ z:ℂ,
    (∃ x:ℕ→ℂ,x 0=1 ∧ sqSeq x ∧ sqSeq (lower x) ∧ ∀ n,lower x n=z*x n) ∧
    (∀ x:ℕ→ℂ,(∀ n,raiseOp x n=z*x n) → x=0) ∧
    ¬∃ x:ℕ→ℂ,sqSeq x ∧ ∀ n,raiseOp x n-z*x n=if n=0 then 1 else 0) ∧
  ∀ (V:Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (b:ℕ→V)
    (A:V→ₗ[ℂ]V),Dense (Submodule.span ℂ (Set.range b):Set V) →
    A (b 0)=0 → (∀ n,A (b (n+1))=(Real.sqrt (n+1:ℝ):ℂ) • b n) →
    ∀ (z:ℂ) (F:V→L[ℂ]ℂ),(∀ x,F (A x)=z*F x) → F=0 := by
  sorry

end OMA.S_mo_349310
