import Mathlib

/-!
# MathOverflow 512682: Galois cohomology of unit groups in concrete number fields

Source: https://mathoverflow.net/questions/512682
Credit: @YevhenDiachenko0

The post fixes `G = S₃ = ⟨σ, τ | σ² = τ² = (στ)³ = 1⟩` acting on the unit lattice `E ≅ ℤ⁵`
(exponent vectors in the five fundamental units, as in the post) through the post's integer
matrices `S` (for `σ`) and `T` (for `τ`), acting on column vectors exactly as in the post's
cocycle matrix `𝓜`. It computes `ker 𝓜 = im N` and concludes `H¹(S₃, E) = 0`, and asks whether
this is correct, i.e. whether `H¹(S₃, E)` is really trivial.

We model `S₃` by `DihedralGroup 3` with `σ = sr 0`, `τ = sr 1` (so `στ = r 1`), acting through
`ρ (r i) = (S T)^i`, `ρ (sr i) = S (S T)^i` (a group homomorphism with `ρ σ = S`, `ρ τ = T`).
The statement says `H¹ = 0`: every crossed homomorphism `f` (`f (g h) = f g + ρ g • f h`) is a
coboundary `g ↦ ρ g • m - m`.
-/

namespace OMA.S_mo_512682

/-- The post's matrix of `σ` on the unit lattice `ℤ⁵`. -/
def S : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, -1, 0, 0, 1;
     0, -1, 0, 0, 0;
     0, 0, 1, -1, 0;
     0, 0, 0, -1, 0;
     0, 0, 0, 0, -1]

/-- The post's matrix of `τ` on the unit lattice `ℤ⁵`. -/
def T : Matrix (Fin 5) (Fin 5) ℤ :=
  !![-1, 0, 0, 0, 0;
     -1, 1, 0, 0, 0;
     0, 0, -1, 0, 0;
     0, 0, -1, 1, 0;
     0, 0, 0, 0, -1]

/-- The action of `S₃ = DihedralGroup 3` (with `σ = sr 0`, `τ = sr 1`, `στ = r 1`). -/
def ρ : DihedralGroup 3 → Matrix (Fin 5) (Fin 5) ℤ
  | .r i => (S * T) ^ i.val
  | .sr i => S * (S * T) ^ i.val

theorem main : ∀ f : DihedralGroup 3 → (Fin 5 → ℤ),
    (∀ g h, f (g * h) = f g + (ρ g).mulVec (f h)) →
    ∃ m : Fin 5 → ℤ, ∀ g, f g = (ρ g).mulVec m - m := by
  sorry

end OMA.S_mo_512682
