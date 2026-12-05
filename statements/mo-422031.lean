import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.FieldTheory.Finite.Basic

/-!
# Centraliser of a maximal $k$-split torus of a reductive $k$-group

Source: https://mathoverflow.net/questions/422031.
Credit: @yhay81

For a connected reductive group `G` over a field `k` and a maximal `k`-split `k`-torus `S` of `G`,
the question asks whether `Z_G(S)(k) = Z_{G(k)}(S(k))`. A comment answers that this is often but
not always true: for `G = SL₂` and `k = 𝔽₂` it fails.

Stated here: that counterexample. `S` is the diagonal torus `t ↦ diag(t, t⁻¹)` of `SL₂`, a maximal
`k`-split torus. Its group of `𝔽₂`-points is `S(𝔽₂) = {diag(t, t⁻¹) : t ∈ 𝔽₂ˣ}`. The
`𝔽₂`-points of the centralizer `Z_G(S)` are the `g ∈ SL₂(𝔽₂)` that commute with `S(K)` for an
algebraically closed field `K ⊇ 𝔽₂` (here `K` is the algebraic closure of `𝔽₂`; `S(K)` is
Zariski dense in `S`). The claim: these two subsets of `SL₂(𝔽₂)` differ.

Not stated here: the general question, and for which `G` and `k` the equality holds.
-/

namespace OMA.S_mo_422031

/-- The algebraic closure of `𝔽₂`. -/
abbrev K : Type := AlgebraicClosure (ZMod 2)

/-- `diag(t, t⁻¹)` over a commutative ring `R`. -/
def diag {R : Type} [CommRing R] (t : Rˣ) : Matrix (Fin 2) (Fin 2) R :=
  !![(t : R), 0; 0, ((t⁻¹ : Rˣ) : R)]

/-- `S(𝔽₂)`, as a subset of `SL₂(𝔽₂)`. -/
def Sk : Set (Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)) :=
  {g | ∃ t : (ZMod 2)ˣ, (g : Matrix (Fin 2) (Fin 2) (ZMod 2)) = diag t}

/-- `Z_G(S)(𝔽₂)`: the elements of `SL₂(𝔽₂)` commuting with `S(K)`. -/
def ZGSk : Set (Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)) :=
  {g | ∀ t : Kˣ, (g : Matrix (Fin 2) (Fin 2) (ZMod 2)).map (algebraMap (ZMod 2) K) * diag t =
    diag t * (g : Matrix (Fin 2) (Fin 2) (ZMod 2)).map (algebraMap (ZMod 2) K)}

/-- `Z_G(S)(𝔽₂) ≠ Z_{G(𝔽₂)}(S(𝔽₂))` for `G = SL₂`. -/
theorem main : ZGSk ≠ {g | ∀ s ∈ Sk, g * s = s * g} := by
  sorry

end OMA.S_mo_422031
