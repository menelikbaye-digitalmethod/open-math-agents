/-
Copyright 2026 The Open Math Agents Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Open Math Agents
-/
import Mathlib

/-!
# Transitivity of the Galois Action on Valuation Extensions

Let `L / K` be a Galois extension of fields and let `v` be a valuation on `K`
taking values in a linearly ordered commutative group with zero `Γ₀`. Then the
Galois group `Gal(L / K)` acts transitively on the set of valuations `w` on `L`
extending `v` via `w ↦ w ∘ σ` (Theorem 9.1 in Chapter II of Neukirch's Algebraic
Number Theory).

MathOverflow question 512200:
https://mathoverflow.net/questions/512200
-/

namespace OMA.S_mo_512200

/-- For a Galois field extension `L / K` and a valuation `v` on `K`, the Galois
group `L ≃ₐ[K] L` acts transitively on the valuations `w` on `L` extending `v`. -/
theorem main :
    ∀ {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
      {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
      (v : Valuation K Γ₀) (w₁ w₂ : Valuation L Γ₀),
      w₁.comap (algebraMap K L) = v →
      w₂.comap (algebraMap K L) = v →
      ∃ σ : L ≃ₐ[K] L, w₂ = w₁.comap σ.toRingHom := by
  sorry

end OMA.S_mo_512200
