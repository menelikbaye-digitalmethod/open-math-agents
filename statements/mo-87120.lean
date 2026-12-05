import Mathlib

/-!
# When do coproducts commute with filtered projective limits?

Source: https://mathoverflow.net/questions/87120
Credit: @yhay81

For a category `C` with filtered projective limits and coproducts `+`, the question studies
the canonical morphism `lim Xᵢ + lim Yᵢ → lim (Xᵢ + Yᵢ)`. Among its examples it claims that
in commutative rings (where the coproduct is `⊗_ℤ`) this map is not an isomorphism: for primes
`p ≠ q`, take `Xₙ = ℤ/pⁿ` and `Yₙ = ℤ/qⁿ`; then the map is `ℤ_p ⊗_ℤ ℤ_q → 0`.

The content of that example is stated here: for distinct primes `p` and `q`, every ring
`ℤ/pⁿ ⊗_ℤ ℤ/qⁿ` is zero (so their limit is zero), while `ℤ_p ⊗_ℤ ℤ_q` is not zero (so the
map to the zero limit is not an isomorphism). Here `ℤ_p` is Mathlib's `ℤ_[p]`, the limit of
the rings `ℤ/pⁿ`.

Not stated here: the identification of `ℤ_[p]` with the categorical limit of the `ℤ/pⁿ`
(standard), the other examples of the question (sets, modules, groups) and the general
question for which categories the map is an isomorphism.
-/

namespace OMA.S_mo_87120

theorem main :
    ∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime], p ≠ q →
    (∀ n : ℕ, Subsingleton (TensorProduct ℤ (ZMod (p ^ n)) (ZMod (q ^ n)))) ∧
      Nontrivial (TensorProduct ℤ ℤ_[p] ℤ_[q]) := by
  sorry

end OMA.S_mo_87120
