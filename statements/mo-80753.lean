import Mathlib

/-!
# Automorphisms of local fields

Source: https://mathoverflow.net/questions/80753
Credit: @zarnab222-dev

The source states: any completion of the field Q has trivial automorphism group as an abstract field,
i.e. when ignoring the topology (for the reals via the ordering, for the p-adic numbers via a result
characterising the p-adic units by roots), and then asks for a conceptual explanation and about
finite extensions.
This states that claim for every completion of Q: every ring automorphism of the real numbers is the
identity, and for every prime p every ring automorphism of the p-adic numbers is the identity.
Field automorphisms are the same as ring automorphisms, written here as ring equivalences, with no
continuity assumed.
-/

namespace OMA.S_mo_80753

theorem main : (∀ σ : ℝ ≃+* ℝ, ∀ x : ℝ, σ x = x) ∧
    ∀ (p : ℕ) [Fact p.Prime], ∀ σ : ℚ_[p] ≃+* ℚ_[p], ∀ x : ℚ_[p], σ x = x := by
  sorry

end OMA.S_mo_80753
