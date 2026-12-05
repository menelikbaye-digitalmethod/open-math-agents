import Mathlib

/-!
# A good way to bound the following exponential sum over $\mathbb{Z}/q\mathbb{Z}$ involving linear forms?

Source: https://mathoverflow.net/questions/330386
Credit: @marcusbuffett
-/

namespace OMA.S_mo_330386

open scoped BigOperators

open Matrix

/-- The residue triple is primitive when its coordinates generate the unit
ideal in `ZMod q`, equivalently when their joint gcd with `q` is one. -/
def Primitive (q : ℕ) (a : Fin 3 → ZMod q) : Prop :=
  ∃ b : Fin 3 → ZMod q, a ⬝ᵥ b = 1

/-- The complete exponential sum in the question. `stdAddChar` is
(x \mapsto \exp(2\pi i x/q)). -/
noncomputable def completeSum (n q : ℕ) [NeZero q] (A : Matrix (Fin 3) (Fin n) ℤ) : ℂ := by
  classical
  exact ∑ a ∈ Finset.univ.filter (Primitive q), ∑ h : Fin n → ZMod q,
    ZMod.stdAddChar (a ⬝ᵥ (A.map fun x => (x : ZMod q)) *ᵥ h)

/-- The rank-three hypothesis is expressed by surjectivity over the rationals.
For every sufficiently large modulus the sum vanishes, giving the requested
power-saving estimate. -/
theorem main : ∀ (n : ℕ) (A : Matrix (Fin 3) (Fin n) ℤ),
    Function.Surjective (fun v : Fin n → ℚ => (A.map fun x => (x : ℚ)) *ᵥ v) →
    ∃ Q : ℕ, ∀ (q : ℕ) [NeZero q], Q < q → completeSum n q A = 0 := by
  sorry

end OMA.S_mo_330386
