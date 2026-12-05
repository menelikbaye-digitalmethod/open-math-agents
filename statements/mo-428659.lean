import Mathlib

/-!
# Invariant spaces of hypergraphs on the rationals

Source: https://mathoverflow.net/questions/428659
Credit: @petepp2

Fix `k`. Let `X_k` be the `𝔽₂`-vector space of finite sets of `k`-element subsets of `ℚ` (with
symmetric difference), i.e. finitely supported functions from `k`-subsets of `ℚ` to `𝔽₂`. The
group `Aut(ℚ, <)` of order automorphisms acts on `X_k`. The poser conjectures that for every `k`
there are only finitely many `Aut(ℚ, <)`-invariant subspaces of `X_k`. (For `k = 1` there are
exactly three.)

`X_k` is the submodule of `Finset ℚ →₀ ZMod 2` supported on `k`-element sets. We state the
conjecture.
-/

namespace OMA.S_mo_428659

/-- The space `X_k`. -/
noncomputable def X (k : ℕ) : Submodule (ZMod 2) (Finset ℚ →₀ ZMod 2) :=
  Finsupp.supported (ZMod 2) (ZMod 2) {s : Finset ℚ | s.card = k}

/-- The action of an order automorphism of `ℚ` on hypergraphs. -/
noncomputable def act (g : ℚ ≃o ℚ) (f : Finset ℚ →₀ ZMod 2) : Finset ℚ →₀ ZMod 2 :=
  Finsupp.mapDomain (fun s => s.map g.toEquiv.toEmbedding) f

/-- MathOverflow 428659: `X_k` has finitely many `Aut(ℚ, <)`-invariant subspaces. -/
theorem main : ∀ k : ℕ, {W : Submodule (ZMod 2) (Finset ℚ →₀ ZMod 2) |
    W ≤ X k ∧ ∀ g : ℚ ≃o ℚ, ∀ f ∈ W, act g f ∈ W}.Finite := by
  sorry

end OMA.S_mo_428659
