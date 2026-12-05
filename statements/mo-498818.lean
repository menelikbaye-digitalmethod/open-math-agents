import Mathlib

/-!
# Strange metrics on finite groups

Source: https://mathoverflow.net/questions/498818
Credit: @zarnab222-dev

For a finite group G and a prime p the source defines d_c(a, b) = min nu_p(|H|) over normal subgroups H
containing an h with a^h = b (and d_c(a, b) = infinity if a, b are not conjugate), and
d_t(a, b) = min nu_p(|H|) over normal subgroups H with a b^(-1) in H, and asserts the triangle inequality
d(a, c) <= d(a, b) + d(b, c) for both (property (3) of the source, with a proof for d_c).
This states the triangle inequality for d_c and for d_t, for every finite group and every prime p.
Conventions: a^h = h^(-1) a h; the minimum is an infimum in the extended naturals, so an empty set of
admissible H gives infinity (for d_t the whole group is always admissible); nu_p is `padicValNat p`.
-/

namespace OMA.S_mo_498818

/-- The conjugation distance d_c. -/
noncomputable def dc {G : Type} [Group G] (p : ℕ) (a b : G) : ℕ∞ :=
  sInf {k | ∃ H : Subgroup G, H.Normal ∧ (∃ h ∈ H, h⁻¹ * a * h = b) ∧
    k = (padicValNat p (Nat.card H) : ℕ∞)}

/-- The translation distance d_t. -/
noncomputable def dt {G : Type} [Group G] (p : ℕ) (a b : G) : ℕ∞ :=
  sInf {k | ∃ H : Subgroup G, H.Normal ∧ a * b⁻¹ ∈ H ∧ k = (padicValNat p (Nat.card H) : ℕ∞)}

theorem main : ∀ (G : Type) [Group G] [Finite G] (p : ℕ), p.Prime → ∀ a b c : G,
    dc p a c ≤ dc p a b + dc p b c ∧ dt p a c ≤ dt p a b + dt p b c := by
  sorry

end OMA.S_mo_498818
