import Mathlib.Data.Fin.Basic
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Group.Defs

/-!
# A392129: Integers k such that there are i groups of order k+i up to isomorphism, for 1 <= i <= 6.

Source: https://oeis.org/A392129
Credit: @scipher888

Conjecture: The sequence A392129 is infinite (conjectured on OEIS under Bateman-Horn).
-/

namespace OMA.S_oeis_a392129

/-- Isomorphism equivalence relation on group structures on `Fin n`. -/
def groupIsoSetoid (n : ℕ) : Setoid (Group (Fin n)) where
  r G₁ G₂ := ∃ f : Fin n ≃ Fin n, ∀ a b : Fin n, f (G₁.mul a b) = G₂.mul (f a) (f b)
  iseqv := ⟨
    fun _ => ⟨Equiv.refl _, fun _ _ => rfl⟩,
    fun ⟨f, hf⟩ => ⟨f.symm, fun a b => by
      apply f.injective
      rw [hf, f.apply_symm_apply, f.apply_symm_apply, f.apply_symm_apply]⟩,
    fun ⟨f, hf⟩ ⟨g, hg⟩ => ⟨f.trans g, fun a b => by
      simp [Equiv.trans_apply, hf, hg]⟩
  ⟩

/-- The number of groups of order `n` up to isomorphism (OEIS A000001). -/
noncomputable def numGroups (n : ℕ) : ℕ :=
  Nat.card (Quotient (groupIsoSetoid n))

/-- `k` belongs to OEIS A392129: for every `1 ≤ i ≤ 6`, there are exactly `i` groups
of order `k + i` up to isomorphism. -/
def InA392129 (k : ℕ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ 6 → numGroups (k + i) = i

theorem main : {k : ℕ | InA392129 k}.Infinite := by
  sorry

end OMA.S_oeis_a392129
