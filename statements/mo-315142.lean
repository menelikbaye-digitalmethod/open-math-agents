import Mathlib

/-! # Action of Weyl group element on Weyl vector
Source: https://mathoverflow.net/questions/315142

For a basic classical Lie superalgebra, the even Weyl group preserves the parity
and multiplicity of roots. After choosing positive roots, each positive root is
therefore sent to a positive or negative root of the same parity. The theorem
below is the resulting inversion-sum formula, with finite index types retaining
root-space multiplicity. -/
namespace OMA.S_mo_315142

theorem main :
  ∀ (E I J : Type) [AddCommGroup E] [Module ℚ E] [Fintype I] [Fintype J]
    (even : I → E) (odd : J → E) (w : E ≃ₗ[ℚ] E)
    (σ : Equiv.Perm I) (τ : Equiv.Perm J)
    (ne : I → Prop) (no : J → Prop) [DecidablePred ne] [DecidablePred no],
    (∀ i, w (even i) = if ne i then -even (σ i) else even (σ i)) →
    (∀ j, w (odd j) = if no j then -odd (τ j) else odd (τ j)) →
    let ρ := (1 / 2 : ℚ) • ((∑ i, even i) - ∑ j, odd j)
    w ρ = ρ + (∑ j, if no j then odd (τ j) else 0) -
      (∑ i, if ne i then even (σ i) else 0) := by sorry
end OMA.S_mo_315142
