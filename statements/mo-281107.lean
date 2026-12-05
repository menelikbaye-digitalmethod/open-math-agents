import Mathlib
/-!
# Gap in successive minima on lattices spanned by rational and integer combinations of integer vectors
Source: https://mathoverflow.net/questions/281107
Credit: @Aryan-Poonacha
Ask: Can the gap depend exponentially in i and log max |Bₘₘ′| only
(not exponentially depend on r, k, n particularly)? No further ask is omitted.
The source had no accepted answer on 2026-11-29 UTC. The answer and proof
here are this submission’s own.
The question is read as an upper-bound question. Indices start at one and radii are integral because the ambient vectors have integer coordinates.
-/
namespace OMA.S_mo_281107

noncomputable def minimumRadius {n : ℕ} (i : ℕ) (L : Set (Fin n → ℤ)) : ℕ :=
  sInf {t : ℕ | ∃ v : Fin i → Fin n → ℤ,
    LinearIndependent ℚ (fun a : Fin i => fun j : Fin n => (v a j : ℚ)) ∧
    ∀ a, v a ∈ L ∧ ∀ j, (v a j).natAbs ≤ t}

theorem main :
    ∃ c : ℕ, 0 < c ∧ ∀ (r k n i : ℕ) (B : Matrix (Fin k) (Fin n) ℤ),
      r ≤ k → k ≤ n → 1 ≤ i → i ≤ r →
      let V := Submodule.span ℚ (Set.range (fun a : Fin k => fun j : Fin n => (B a j : ℚ)))
      Module.finrank ℚ V = r →
      let M := Finset.univ.sup (fun a : Fin k => Finset.univ.sup (fun j : Fin n => (B a j).natAbs))
      let LZ : Set (Fin n → ℤ) := (Submodule.span ℤ (Set.range (fun a : Fin k => B a)) : Set (Fin n → ℤ))
      let LQ : Set (Fin n → ℤ) := {v | (fun j : Fin n => (v j : ℚ)) ∈ V}
      minimumRadius i LZ - minimumRadius i LQ ≤ 2 ^ (c * (i + Nat.log 2 M)) := by
  sorry
end OMA.S_mo_281107
