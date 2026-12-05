import Mathlib

/-!
# MathOverflow 278218: Maximal subgroups of finite simple groups isomorphic to `ℤₚ ⋊ ℤ_q`

Source: https://mathoverflow.net/questions/278218
Credit: Sudharsan Rajendiran

Let `G` be a finite simple group. Suppose `L ≤ G` is a (minimal) subgroup isomorphic to `ℤₚ` and
`M` is a maximal subgroup of `G` isomorphic to `ℤₚ ⋊ ℤ_q` for primes `p`, `q`, such that `M` is the
only nontrivial proper subgroup of `G` properly containing `L`. If `L'`, `M'` are subgroups
isomorphic to `ℤ_r` and `ℤ_r ⋊ ℤ_s` for primes `r`, `s` satisfying the same conditions, the asker
claims (and asks to show) that `p = r` and `q = s`. We state this claim.

Conventions: `ℤₚ` is `Multiplicative (ZMod p)`; `ℤₚ ⋊ ℤ_q` means `SemidirectProduct` for some
action `φ : ℤ_q →* MulAut ℤₚ` (any action is allowed); a subgroup of prime order `p` is
isomorphic to `ℤₚ` and is automatically minimal; maximal means a coatom of the subgroup lattice;
the uniqueness condition says every proper subgroup `H` with `L < H` equals `M`.
-/

namespace OMA.S_mo_278218

/-- The configuration of the question for primes `p`, `q` and subgroups `L < M` of `G`. -/
def Config (G : Type*) [Group G] (p q : ℕ) (L M : Subgroup G) : Prop :=
  p.Prime ∧ q.Prime ∧ Nat.card L = p ∧ IsCoatom M ∧
    (∃ φ : Multiplicative (ZMod q) →* MulAut (Multiplicative (ZMod p)),
      Nonempty (M ≃* SemidirectProduct (Multiplicative (ZMod p)) (Multiplicative (ZMod q)) φ)) ∧
    L < M ∧ ∀ H : Subgroup G, L < H → H ≠ ⊤ → H = M

theorem main :
    ∀ (G : Type*) [Group G] [Finite G], IsSimpleGroup G →
      ∀ (p q r s : ℕ) (L M L' M' : Subgroup G),
        Config G p q L M → Config G r s L' M' → p = r ∧ q = s := by
  sorry

end OMA.S_mo_278218
