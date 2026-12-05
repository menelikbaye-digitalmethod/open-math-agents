import Mathlib
/-! # Functional dependent on the inverse function
https://mathoverflow.net/questions/485952

First variation along paths of diffeomorphisms. The two coordinate evaluations of `D` are the partial derivatives of the Lagrangian. -/
namespace OMA.S_mo_485952
open MeasureTheory Set Filter
noncomputable section
def A (L : ℝ → ℝ → ℝ → ℝ) (T : ℝ → ℝ ≃ ℝ) (s x : ℝ) := L x (T s x) ((T s).symm x)
theorem main : ∀ (a b : ℝ) (T : ℝ → ℝ ≃ ℝ) (L : ℝ → ℝ → ℝ → ℝ)
 (B D : ℝ → ℝ → (ℝ × ℝ →L[ℝ] ℝ)),
 (∀ s x, HasFDerivAt (fun p : ℝ × ℝ => T p.1 p.2) (B s x) (s,x)) →
 (∀ s x, DifferentiableAt ℝ (fun t => (T t).symm x) s) →
 (∀ s x, HasFDerivAt (fun p : ℝ × ℝ => L x p.1 p.2) (D s x) (T s x,(T s).symm x)) →
 (∀ s x, B s x (0,1) ≠ 0) → T 0 a = a → T 0 b = b →
 Continuous (fun x => B 0 x) → Continuous (fun x => D 0 x) →
 Continuous (T 0).symm → (∀ s, Continuous (A L T s)) →
 let v := fun s x => B s x (1,0)
 let j := fun s x => B s x (0,1)
 let w := fun s y => -v s ((T s).symm y) / j s ((T s).symm y)
 let F := fun s x => D s x (v s x,w s x)
 (∃ M : ℝ, ∀ s ∈ Ioo (-1 : ℝ) 1, ∀ x ∈ uIcc a b, |F s x| ≤ M) →
 (∀ s y, HasDerivAt (fun t => (T t).symm y) (w s y) s) ∧
 HasDerivAt (fun s => ∫ x in a..b, A L T s x)
 (∫ x in a..b, (D 0 x (1,0) - D 0 (T 0 x) (0,1)) * v 0 x) 0 := by sorry
end
end OMA.S_mo_485952
