import Mathlib

/-!
# No irreducible subrepresentations

Source: https://mathoverflow.net/questions/376079
Credit: @Aryan-Poonacha

The question asks for a proof that the smooth mod p representation compactly
induced from the trivial representation of GL₂(ℤₚ) to GL₂(ℚₚ) does not
contain any irreducible subrepresentation: Could you please give an argument
why this should be the case? There are no other asks.
There was no accepted answer on 2026-11-29. A comment suggests looking at
the central scalar p. The finite-support difference proof here is our own.

For the trivial inducing representation, right invariance under the open
subgroup identifies compact induction with finitely supported functions on
the discrete left coset space. The group acts by left translation.
-/

namespace OMA.S_mo_376079

abbrev G (p : ℕ) [Fact p.Prime] := Matrix.GeneralLinearGroup (Fin 2) ℚ_[p]

noncomputable def K (p : ℕ) [Fact p.Prime] : Subgroup (G p) :=
  (Matrix.GeneralLinearGroup.map (n := Fin 2) (algebraMap ℤ_[p] ℚ_[p])).range

abbrev Cosets (p : ℕ) [Fact p.Prime] := G p ⧸ K p

noncomputable def translate {p : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    (g : G p) : (Cosets p →₀ k) →ₗ[k] (Cosets p →₀ k) :=
  Finsupp.lmapDomain k k (fun x => g • x)

def stable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    (W : Submodule k (Cosets p →₀ k)) : Prop :=
  ∀ (g : G p) (v : Cosets p →₀ k), v ∈ W → translate g v ∈ W

theorem main : ∀ (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p],
    ¬ ∃ W : Submodule k (Cosets p →₀ k),
      stable W ∧ W ≠ ⊥ ∧
      ∀ U : Submodule k (Cosets p →₀ k),
        stable U → U ≤ W → U = ⊥ ∨ U = W := by
  sorry

end OMA.S_mo_376079
