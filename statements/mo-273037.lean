import Mathlib

/-!
# Critical relations and the minimum rank of a relation

Source: https://mathoverflow.net/questions/273037
Credit: @yhay81

For a reflexive relation `R` on `[n]`, its rank is the smallest rank of a real
`n × n` matrix with nonzero diagonal entries whose entries vanish outside `R`.
A reflexive relation `R` is critical if every proper reflexive sub-relation of
`R` has strictly larger rank. A comment on the question suggests that every
proper reflexive sub-relation of a critical relation is again critical. That
claim is stated here.
-/

namespace OMA.S_mo_273037

/-- The rank of a relation: the least rank of a real matrix supported on `R`
with nonzero diagonal. -/
noncomputable def rk {n : ℕ} (R : Fin n → Fin n → Prop) : ℕ :=
  sInf {r | ∃ M : Matrix (Fin n) (Fin n) ℝ,
    (∀ i, M i i ≠ 0) ∧ (∀ i j, ¬ R i j → M i j = 0) ∧ M.rank = r}

/-- `S` is a proper reflexive sub-relation of `R`. -/
def ProperSub {n : ℕ} (S R : Fin n → Fin n → Prop) : Prop :=
  (∀ i, S i i) ∧ (∀ i j, S i j → R i j) ∧ ∃ i j, R i j ∧ ¬ S i j

/-- `R` is reflexive and every proper reflexive sub-relation has larger rank. -/
def Critical {n : ℕ} (R : Fin n → Fin n → Prop) : Prop :=
  (∀ i, R i i) ∧ ∀ S, ProperSub S R → rk R < rk S

theorem main :
    ∀ (n : ℕ) (R S : Fin n → Fin n → Prop), Critical R → ProperSub S R → Critical S := by
  sorry

end OMA.S_mo_273037
