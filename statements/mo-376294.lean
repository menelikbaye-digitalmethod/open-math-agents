import Mathlib

/-!
# Stabilisation of crossed modules?

Source: https://mathoverflow.net/questions/376294
Credit: @bry789123-star

The post recalls Conduché's definition of a stable crossed module: a group morphism
`f : L → M` with a map `M × M → L`, `(m, m') ↦ [[m, m']]`, such that
`f [[m, m']] = [m, m']`, `[[f ℓ, f ℓ']] = [ℓ, ℓ']`, `[[m', m]] = [[m, m']]⁻¹` and
`[[m m', m'']] = [[m m' m⁻¹, m m'' m⁻¹]] [[m, m'']]`, and states that with the action
`ᵐℓ := [[m, f ℓ]] ℓ` a stable crossed module is in particular a crossed module.
That last claim is stated here: the formula defines an action of `M` on `L` by
automorphisms (a homomorphism `M →* MulAut L`) for which `f` is equivariant,
`f (ᵐℓ) = m (f ℓ) m⁻¹`, and the Peiffer identity `ᶠ⁽ℓ⁾ℓ' = ℓ ℓ' ℓ⁻¹` holds
(the standard definition of a crossed module).
The group commutator is taken as `[a, b] = a b a⁻¹ b⁻¹` (the post's convention is
not written out; this is the one matching its left conjugations `m m' m⁻¹`).
The post's actual question (existence of a stabilisation functor) is not stated here.
-/

namespace OMA.S_mo_376294

universe u

theorem main : ∀ (L M : Type u) [Group L] [Group M] (f : L →* M) (br : M → M → L),
    (∀ m m' : M, f (br m m') = m * m' * m⁻¹ * m'⁻¹) →
    (∀ l l' : L, br (f l) (f l') = l * l' * l⁻¹ * l'⁻¹) →
    (∀ m m' : M, br m' m = (br m m')⁻¹) →
    (∀ m m' m'' : M, br (m * m') m'' = br (m * m' * m⁻¹) (m * m'' * m⁻¹) * br m m'') →
    ∃ φ : M →* MulAut L,
      (∀ m l, φ m l = br m (f l) * l) ∧
      (∀ m l, f (φ m l) = m * f l * m⁻¹) ∧
      (∀ l l', φ (f l) l' = l * l' * l⁻¹) := by
  sorry

end OMA.S_mo_376294
