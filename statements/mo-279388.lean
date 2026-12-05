import Mathlib

/-!
# Factoring isomorphisms of HNN extensions using automorphisms

Source: https://mathoverflow.net/questions/279388
-- Credit: @max-otc

Claim (the asker's question, stated as a universal claim): let `H = ⟨S⟩` be a group with
Serre's property FA, and let `G₁ = H *_{A₁^{t₁} = B₁}` and `G₂ = H *_{A₂^{t₂} = B₂}` be HNN
extensions of `H`, so `G₁ = ⟨S, t₁⟩` and `G₂ = ⟨S, t₂⟩`. If `α : G₁ ≃* G₂` is an isomorphism,
then there is an automorphism `β` of `G₂` such that `α = β ∘ id`, where `id : G₁ → G₂` is the
map with `id s = s` for `s ∈ S` and `id t₁ = t₂`.

Conventions: `HNNExtension H A B φ` is Mathlib's HNN extension, with stable letter
`t` satisfying `t * a * t⁻¹ = φ a` for `a ∈ A` (so `t A t⁻¹ = B`). The associated subgroups
`A₁ B₁ A₂ B₂` and the isomorphisms `φ₁ φ₂` are arbitrary. The condition `α = β ∘ id` is
expressed on the generators `S ∪ {t}`: `β (of s) = α (of s)` for all `s ∈ S` and
`β t₂ = α t₁`. This is equivalent to the factorisation, because `β` is determined by its
values on the generators of `G₂`, and then `id = β⁻¹ ∘ α` on generators.

Property FA: every action of `H` on a tree (a simplicial graph that is a tree) by graph
automorphisms and without inversion has a global fixed vertex. "Without inversion" means no
element swaps the two endpoints of an edge.
-/

namespace OMA.S_mo_279388

/-- Serre's property FA: every action without inversion on a tree has a global fixed vertex. -/
def HasFA (H : Type) [Group H] : Prop :=
  ∀ (V : Type) (T : SimpleGraph V) (_ : MulAction H V), T.IsTree →
    (∀ (h : H) (v w : V), T.Adj v w → T.Adj (h • v) (h • w)) →
    (∀ (h : H) (v w : V), T.Adj v w → ¬ (h • v = w ∧ h • w = v)) →
    ∃ v : V, ∀ h : H, h • v = v

theorem main :
    ∀ (H : Type) [Group H], HasFA H →
    ∀ (S : Set H), Subgroup.closure S = ⊤ →
    ∀ (A₁ B₁ A₂ B₂ : Subgroup H) (φ₁ : A₁ ≃* B₁) (φ₂ : A₂ ≃* B₂)
      (α : HNNExtension H A₁ B₁ φ₁ ≃* HNNExtension H A₂ B₂ φ₂),
    ∃ β : HNNExtension H A₂ B₂ φ₂ ≃* HNNExtension H A₂ B₂ φ₂,
      (∀ s ∈ S,
        β (HNNExtension.of s : HNNExtension H A₂ B₂ φ₂) =
          α (HNNExtension.of s : HNNExtension H A₁ B₁ φ₁)) ∧
      β (HNNExtension.t : HNNExtension H A₂ B₂ φ₂) =
        α (HNNExtension.t : HNNExtension H A₁ B₁ φ₁) := by
  sorry

end OMA.S_mo_279388
