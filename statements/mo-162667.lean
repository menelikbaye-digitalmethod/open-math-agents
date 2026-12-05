import Mathlib

/-!
# Two p-groups whose automorphism groups have isomorphic Sylow p-subgroups

Source: https://mathoverflow.net/questions/162667
Credit: @Andyi955

Fix a prime `p`, let `M` be the unique nonabelian group of order `p^3` and exponent `p`
(which exists for every odd prime `p` and is isomorphic to the Heisenberg group over `𝔽_p`),
and let `E_n` be the elementary abelian `p`-group of rank `n`. MathOverflow #162667 asks
whether `Aut(M × E_n)` and `GL(n + 3, p)` have isomorphic Sylow `p`-subgroups.

## Encoding

* `M` is any finite group (`[Group M] [Fintype M]`) with `Fintype.card M = p ^ 3`,
  `Monoid.exponent M = p`, and `∃ x y : M, x * y ≠ y * x` (nonabelian). Since any group of
  exponent `2` is abelian, these hypotheses automatically force `p` to be an odd prime and
  uniquely determine `M` up to isomorphism.
* The elementary abelian `p`-group `E_n` of rank `n` is encoded multiplicatively as
  `Multiplicative (Fin n → ZMod p)` so that `M × Multiplicative (Fin n → ZMod p)` is a
  multiplicative group and `MulAut (M × Multiplicative (Fin n → ZMod p))` is its automorphism
  group.
* `GL(n + 3, p)` is encoded as `Matrix.GeneralLinearGroup (Fin (n + 3)) (ZMod p)`.
* Having isomorphic Sylow `p`-subgroups is expressed as `Nonempty (S₁ ≃* S₂)` for any
  Sylow `p`-subgroups `S₁` of `MulAut (M × Multiplicative (Fin n → ZMod p))` and `S₂` of
  `Matrix.GeneralLinearGroup (Fin (n + 3)) (ZMod p)`. (Since all Sylow `p`-subgroups of a
  finite group are conjugate, this is equivalent to the existence of some pair of isomorphic
  Sylow `p`-subgroups.)
-/

namespace OMA.S_mo_162667

/-- **MathOverflow #162667**: For any prime `p`, any nonabelian group `M` of order `p^3` and
exponent `p`, and any `n : ℕ`, the automorphism group `Aut(M × E_n)` and `GL(n + 3, p)` have
isomorphic Sylow `p`-subgroups, where `E_n` is the elementary abelian `p`-group of rank `n`. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (n : ℕ)
      (M : Type) [Group M] [Fintype M],
      Fintype.card M = p ^ 3 →
      Monoid.exponent M = p →
      (∃ x y : M, x * y ≠ y * x) →
      ∀ (S₁ : Sylow p (MulAut (M × Multiplicative (Fin n → ZMod p))))
        (S₂ : Sylow p (Matrix.GeneralLinearGroup (Fin (n + 3)) (ZMod p))),
        Nonempty (S₁ ≃* S₂) := by
  sorry

end OMA.S_mo_162667
