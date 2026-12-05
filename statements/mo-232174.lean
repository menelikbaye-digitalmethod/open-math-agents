import Mathlib
/-! # How do you understand the Moy-Prasad filtration of G_2?
https://mathoverflow.net/questions/232174

Split affine-root calculation at α(x)=0, β(x)=1/3 (α short).
We use the dual first positive piece, so its cubic is the ordinary symmetric
cube rather than its divided-power dual. We give the reductive root datum
and the torus and divided root operators (pinned root-string coordinates).
-/
namespace OMA.S_mo_232174
abbrev W := ℤ × ℤ
def pos : Finset W := {(1,0),(0,1),(1,1),(2,1),(3,1),(3,2)}
def roots := pos ∪ pos.image (fun v => (-v.1,-v.2))
/-- Gradient of an affine root of depth d/3 iff b+3n=d. -/
def layer (d : ℤ) := roots.filter (fun v => 3 ∣ d-v.2)
def coord (v : W) : W := (v.1-v.2,2*v.2-v.1)
/-- α-coroot in simple root coordinates. -/
def pairing (v : W) := 2*v.1-3*v.2
/-- Length backwards along the α-string (before the i-th divided operator). -/
def back (v : W) (s : ℤ) : ℕ := ((Finset.Icc 1 3).filter (fun j : ℕ => (v.1-s*j,v.2) ∈ roots)).card
/-- Dual action: a coefficient at v is pulled back from the action on v-i sα. -/
def dualCoeff (v : W) (s : ℤ) (i : ℕ) : ℕ := if (v.1-s*i,v.2) ∈ roots then Nat.choose (back (v.1-s*i,v.2) s + i) i else 0
/-- Comparison with GL₂ root datum, then with the weights and both unipotent
substitution coefficients of det² ⊗ Sym³(standard dual) plus det (equivalently
Sym³(standard) ⊗ det⁻¹ plus det⁻¹ after reversing the central convention as appropriate).
We use dual weights; below the central cubic twist is read directly from the pair. -/
theorem main : Function.Bijective coord ∧ (∀ v, pairing v = (coord v).1 - (coord v).2) ∧ (layer 0).image coord = {(1,-1),(-1,1)} ∧ layer 1 = {(0,1),(1,1),(2,1),(3,1),(-3,-2)} ∧ (∀ j : Fin 4, coord (j,1) = ((j:ℤ)-1,2-(j:ℤ))) ∧ coord (-3,-2) = (-1,-1) ∧ (∀ j : Fin 4, ∀ i : ℕ, dualCoeff (j,1) 1 i = Nat.choose j i ∧ dualCoeff (j,1) (-1) i = Nat.choose (3-j.val) i) ∧ (∀ i : ℕ, 0 < i → dualCoeff (-3,-2) 1 i = 0 ∧ dualCoeff (-3,-2) (-1) i = 0) := by sorry
end OMA.S_mo_232174
