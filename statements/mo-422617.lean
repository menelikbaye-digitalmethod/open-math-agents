import Mathlib
/-! # Problems arising from Trudinger's paper: absorption in the tested weak identity
https://mathoverflow.net/questions/422617
-/
namespace OMA.S_mo_422617
open MeasureTheory
noncomputable def G (q l x : ℝ) := if x ≤ l then x ^ (2*q-1) else l^(q-1)*(q*l^(q-1)*x-(q-1)*l^q)
noncomputable def D (q l x : ℝ) := if x ≤ l then (2*q-1)*x^(2*q-2) else q*(l^(q-1))^2
/-- Intrinsic metric form: `v` and `w` are the gradients of the positive part and cutoff. The tested identity only uses their fiberwise inner products. -/
theorem main : ∀ {M E : Type} [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : Measure M) (n : ℕ) (hn : 2 < n) (q l : ℝ) (_ : 1 < q) (_ : 0 < l)
    (x η R : M → ℝ) (v w : M → E) (S K : ℝ) (_ : ∀ p, 0 ≤ x p) (_ : ∀ p, |R p| ≤ K),
    let A : ℝ := 4*((n:ℝ)-1)/((n:ℝ)-2)
    let N : ℝ := 2*n/((n:ℝ)-2)
    let energy := fun p => A*(η p)^2*D q l (x p)*‖v p‖^2
    let cross := fun p => 2*A*η p*G q l (x p)*inner ℝ (v p) (w p)
    let pot := fun p => R p*x p*(η p)^2*G q l (x p)
    let source := fun p => S*(x p)^(N-1)*(η p)^2*G q l (x p)
    let bound := fun p => (2*A*‖w p‖^2+K*(η p)^2)*x p*G q l (x p)+ abs S * (x p)^(N-1)*(η p)^2*G q l (x p)
    Integrable energy m → Integrable cross m → Integrable pot m → Integrable source m → Integrable bound m →
    (∫ p, energy p + cross p + pot p ∂m) = ∫ p, source p ∂m →
    (∫ p, energy p ∂m) ≤ 2 * ∫ p, bound p ∂m := by sorry
end OMA.S_mo_422617
