import Mathlib
/-! # A split nodal cubic: numerical evidence for singular curves
Source: https://mathoverflow.net/questions/299912
The projective cubic Y²Z = X²(X+Z) has one point at infinity [0:1:0].
`Points` is its affine solution set together with that point. This gives
numerical evidence for a singular geometrically connected curve, uniformly
in all finite fields of odd characteristic and all their finite extensions.
-/
namespace OMA.S_mo_299912
abbrev Points (K : Type*) [Field K] := Option {p : K × K // p.2 ^ 2 = p.1 ^ 2 * (p.1 + 1)}
theorem main :
 (∀ (K : Type) [Field K] [Fintype K], (2 : K) ≠ 0 → Nat.card (Points K) = Fintype.card K) ∧
 (∀ (k K : Type) [Field k] [Fintype k] [Field K] [Fintype K] [Algebra k K],
 (2 : K) ≠ 0 → Nat.card (Points K) = Fintype.card k ^ Module.finrank k K) := by sorry
end OMA.S_mo_299912
