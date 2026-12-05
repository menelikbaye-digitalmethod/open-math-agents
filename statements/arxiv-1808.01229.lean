import Mathlib

/-!
# Incompatible intersection properties: Conjecture 2 implies Conjecture 1

Source: https://arxiv.org/abs/1808.01229 (Peter Frankl and Andrey Kupavskii, Incompatible
intersection properties)

Abstract: let `F ⊂ 2^[n]` be a family in which any three sets have non-empty intersection and any
two sets have at least 38 elements in common; the bound `|F| ≤ 2^(n-2)` is proved. The authors
believe that 38 can be replaced by 3 and provide a simple-looking conjecture that would imply this.

This file formalizes the last claim of that sentence, which the paper proves in Section 2:
Conjecture 2 implies Conjecture 1. It does not state either conjecture as true.

Definitions (Section 1 of the paper). A family `F ⊂ 2^[n]` is `r`-wise `t`-intersecting if
`|F₁ ∩ … ∩ F_r| ≥ t` for all `F₁, …, F_r ∈ F` (not necessarily distinct); `t = 1` is called
intersecting. The immediate shadow is `∂F = {G : ∃ F ∈ F, G ⊂ F, |F \ G| = 1}` (Mathlib's
`Finset.shadow`), and `σ(F) = F ∪ ∂F`.

* Conjecture 1: if `F ⊂ 2^[n]` is 3-wise 1-intersecting and 2-wise 3-intersecting, then
  `|F| ≤ 2^(n-2)`, written here as `4 |F| ≤ 2^n` (the same inequality, avoiding truncated
  subtraction for `n < 2`).
* Conjecture 2: if `F ⊂ 2^[n]` is 3-wise intersecting, then `|σ(F)| ≥ 2 |F|`.

Before Conjecture 2 the paper says that, unless otherwise stated, the families considered are
tacitly up-sets. To cover both readings, the hypothesis below is Conjecture 2 for up-sets only
(the weaker hypothesis), and the conclusion is Conjecture 1 for arbitrary families (the stronger
conclusion). The ground set `[n]` is modelled as `Fin n`.
-/

namespace OMA.S_arxiv_1808_01229

/-- `F` is 3-wise `t`-intersecting. -/
def ThreeWiseInt {n : ℕ} (t : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, t ≤ (A ∩ B ∩ C).card

/-- `F` is 2-wise `t`-intersecting. -/
def TwoWiseInt {n : ℕ} (t : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, t ≤ (A ∩ B).card

/-- `F` is an up-set: it is closed under taking supersets inside `[n]`. -/
def IsUpSet {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ F, ∀ H : Finset (Fin n), A ⊆ H → H ∈ F

/-- `σ(F) = F ∪ ∂F`. -/
def sigma {n : ℕ} (F : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  F ∪ F.shadow

/-- Conjecture 2 (for up-sets) implies Conjecture 1. -/
theorem main :
    (∀ (n : ℕ) (F : Finset (Finset (Fin n))), IsUpSet F → ThreeWiseInt 1 F →
        2 * F.card ≤ (sigma F).card) →
      ∀ (n : ℕ) (F : Finset (Finset (Fin n))), ThreeWiseInt 1 F → TwoWiseInt 3 F →
        4 * F.card ≤ 2 ^ n := by
  sorry

end OMA.S_arxiv_1808_01229
