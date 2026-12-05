import OMAStatements.S_arxiv_1809_08324
import Mathlib
/-!
# Reduction arxiv-1809.08324.R2: split at `k = 1`
For `k = 1` the hypothesis reads `α + β > 1`, and the claim is a pair `a, b` with `r a b` and
`s b a` (a cycle of length `2`): this is a double count of the arc pairs.
* `H1`: the case `k = 1`;
* `H2`: all `k ≥ 2` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_arxiv_1809_08324_R2

/-- The case `k = 1`: a `2`-cycle. -/
def H1 : Prop :=
  ∀ α β : ℝ, 0 < α → 0 < β → 1 < α + β →
    ∀ (A B : Type) [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
      (r : A → B → Prop) (s : B → A → Prop) [∀ a, DecidablePred (r a)]
      [∀ b, DecidablePred (s b)],
      (∀ a, β * Fintype.card B ≤ (Finset.univ.filter (r a)).card) →
      (∀ b, α * Fintype.card A ≤ (Finset.univ.filter (s b)).card) →
      ∃ a b, r a b ∧ s b a

/-- All `k ≥ 2` (the open core). -/
def H2 : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ α β : ℝ, 0 < α → 0 < β → 1 < k * α + β →
    ∀ (A B : Type) [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
      (r : A → B → Prop) (s : B → A → Prop) [∀ a, DecidablePred (r a)]
      [∀ b, DecidablePred (s b)],
      (∀ a, β * Fintype.card B ≤ (Finset.univ.filter (r a)).card) →
      (∀ b, α * Fintype.card A ≤ (Finset.univ.filter (s b)).card) →
      ∃ j, 1 ≤ j ∧ j ≤ k ∧ ∃ (a : ℕ → A) (b : ℕ → B), a j = a 0 ∧
        ∀ i < j, r (a i) (b i) ∧ s (b i) (a (i + 1))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1809_08324.main := by
  intro h1 h2 k hk α β hα hβ hkab A B _ _ _ _ r s _ _ hr hs
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · have hk1 : k = 1 := by omega
    subst hk1
    obtain ⟨a, b, hab, hba⟩ := h1 α β hα hβ (by simpa using hkab) A B r s hr hs
    exact ⟨1, le_refl _, le_refl _, fun _ => a, fun _ => b, rfl, fun _ _ => ⟨hab, hba⟩⟩
  · exact h2 k hk2 α β hα hβ hkab A B r s hr hs

end OMA.R_arxiv_1809_08324_R2
