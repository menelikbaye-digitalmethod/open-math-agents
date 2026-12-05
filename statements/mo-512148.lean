import Mathlib

/-!
# MathOverflow 512148

Source: https://mathoverflow.net/questions/512148

The source: let `𝓑 = {B₁, …, B_m}`, `𝓒 = {C₁, …, C_m}`, `𝓓 = {D₁, …, D_m}` be three families of
sets and `A` another set with `A ∉ 𝓑, 𝓒, 𝓓`, such that
* `A ∩ Bᵢ ∩ Cⱼ = A ∩ Bᵢ ∩ Dⱼ = A ∩ Cᵢ ∩ Dⱼ = ∅` for all `i, j`;
* any two different sets taken from `A, 𝓑, 𝓒, 𝓓` are incomparable (neither contains the
  other), unless they belong to a same family;
* `𝓑 ∩ 𝓒 = 𝓑 ∩ 𝓓 = 𝓒 ∩ 𝓓 = 𝓑 ∩ 𝓒 ∩ 𝓓`;
* `Bᵢ ∪ Cⱼ ≠ C_r ∪ D_s`, `Bᵢ ∪ Dⱼ ≠ C_r ∪ D_s` and `Bᵢ ∪ Dⱼ ≠ B_r ∪ C_s` for all `i, j, r, s`,
  unless the sets involved all belong to `𝓑 ∩ 𝓒 ∩ 𝓓`.
Let `𝓖 = {A ∪ Bᵢ, A ∪ Cᵢ, A ∪ Dᵢ, Bᵢ ∪ Cⱼ, Bᵢ ∪ Dⱼ, Cᵢ ∪ Dⱼ : 1 ≤ i, j ≤ m}`.
It asks to prove or disprove `|𝓖| ≥ min (m, 6 m^{2/3})`, or `|𝓖| ≥ min (m, k m^{2/3})` with
some `k ≥ 2.802`.

Formalization notes:
* `main` states the first proposed bound (constant `6`). The second request (some constant
  `k ≥ 2.802`) is a separate sub-question and is not stated here.
* The sets are subsets of an arbitrary type `α`; the families are injective maps `Fin m → Set α`
  (a family of `m` sets has `m` distinct members). `A ∉ 𝓑, 𝓒, 𝓓` is `A ≠ Bᵢ, Cᵢ, Dᵢ`.
* "Two different sets ... unless they belong to a same family": for `X ∈ 𝓑`, `Y ∈ 𝓒` (and the
  other pairs of families, and `A` against every member) with `X ≠ Y`, neither `X ⊆ Y` nor
  `Y ⊆ X`.
* `𝓑 ∩ 𝓒` etc. are intersections of the families as sets of sets (`Set.range`).
* The exception in the union inequalities is read as: equality is allowed only when all four
  sets in that equality lie in `𝓑 ∩ 𝓒 ∩ 𝓓` (the source says "the three sets involved"; this is
  the reading used in the accepted answer).
* The answer on the source page gives a construction with `|𝓖| ≈ 5.67 m^{2/3}`, so the
  bound with constant `6` is expected to be false (a proof of `¬ main` would settle it).
* `|𝓖|` is `Set.ncard` of `𝓖` (which is finite), compared in `ℝ` with `min m (6 m^{2/3})`.
-/

namespace OMA.S_mo_512148

/-- Neither set contains the other. -/
def Incomparable {α : Type} (X Y : Set α) : Prop := ¬ X ⊆ Y ∧ ¬ Y ⊆ X

/-- The family `𝓖` of generated sets. -/
def genFamily {α : Type} {m : ℕ} (A : Set α) (B C D : Fin m → Set α) : Set (Set α) :=
  {X | ∃ i, X = A ∪ B i ∨ X = A ∪ C i ∨ X = A ∪ D i} ∪
  {X | ∃ i j, X = B i ∪ C j ∨ X = B i ∪ D j ∨ X = C i ∪ D j}

theorem main : ∀ (α : Type) (m : ℕ) (A : Set α) (B C D : Fin m → Set α),
    Function.Injective B → Function.Injective C → Function.Injective D →
    (∀ i, A ≠ B i ∧ A ≠ C i ∧ A ≠ D i) →
    (∀ i j, A ∩ B i ∩ C j = ∅ ∧ A ∩ B i ∩ D j = ∅ ∧ A ∩ C i ∩ D j = ∅) →
    (∀ i, Incomparable A (B i) ∧ Incomparable A (C i) ∧ Incomparable A (D i)) →
    (∀ i j, (B i ≠ C j → Incomparable (B i) (C j)) ∧ (B i ≠ D j → Incomparable (B i) (D j)) ∧
      (C i ≠ D j → Incomparable (C i) (D j))) →
    (let E := Set.range B ∩ Set.range C ∩ Set.range D
     Set.range B ∩ Set.range C = E ∧ Set.range B ∩ Set.range D = E ∧
      Set.range C ∩ Set.range D = E) →
    (∀ i j r s,
      let E := Set.range B ∩ Set.range C ∩ Set.range D
      (B i ∪ C j = C r ∪ D s → B i ∈ E ∧ C j ∈ E ∧ C r ∈ E ∧ D s ∈ E) ∧
      (B i ∪ D j = C r ∪ D s → B i ∈ E ∧ D j ∈ E ∧ C r ∈ E ∧ D s ∈ E) ∧
      (B i ∪ D j = B r ∪ C s → B i ∈ E ∧ D j ∈ E ∧ B r ∈ E ∧ C s ∈ E)) →
    min (m : ℝ) (6 * (m : ℝ) ^ ((2 : ℝ) / 3)) ≤ ((genFamily A B C D).ncard : ℝ) := by
  sorry

end OMA.S_mo_512148
