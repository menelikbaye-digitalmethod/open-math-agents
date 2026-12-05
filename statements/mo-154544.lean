import Mathlib

/-!
# Extending a Ramsey filter

Source: https://mathoverflow.net/questions/154544
Credit: @stoyanov-x

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_mo_154544

/-- A strategy for ZERO after `j + 1` plays by PLUS.  Its argument records
`k 0, ..., k j`; its value is the next set `A (j + 1)`. -/
abbrev ZeroStrategy : Type :=
  (j : ℕ) → (Fin (j + 1) → ℕ) → Set ℕ

/-- The sets chosen by ZERO when using a strategy, with `A 0 = ω`. -/
def zeroMoves (σ : ZeroStrategy) (k : ℕ → ℕ) : ℕ → Set ℕ
  | 0 => Set.univ
  | j + 1 => σ j (fun i : Fin (j + 1) => k i)

/-- Every move prescribed by the strategy is legal: it lies in `F` and is a
subset of the preceding set. -/
def IsLegalStrategy (F : Filter ℕ) (σ : ZeroStrategy) : Prop :=
  ∀ (j : ℕ) (k : ℕ → ℕ),
    zeroMoves σ k (j + 1) ∈ (F.sets : Set (Set ℕ)) ∧
      zeroMoves σ k (j + 1) ⊆ zeroMoves σ k j

/-- A legal strategy for ZERO which defeats every legal sequence of moves by
PLUS.  The initial move `k 0` lies in `A 0 = ω`, so only later membership is
needed in the hypothesis. -/
def IsWinningStrategy (F : Filter ℕ) (σ : ZeroStrategy) : Prop :=
  IsLegalStrategy F σ ∧
    ∀ k : ℕ → ℕ,
      (∀ j : ℕ, k (j + 1) ∈ zeroMoves σ k (j + 1)) →
        Set.range k ∉ (F.sets : Set (Set ℕ))

/-- The source's internal definition of a Ramsey filter: it contains every
cofinite set and ZERO has no winning strategy in the associated game. -/
def IsRamseyFilter (F : Filter ℕ) : Prop :=
  F ≤ Filter.cofinite ∧ ∀ σ : ZeroStrategy, ¬ IsWinningStrategy F σ

/-- The question stated at MathOverflow: for a `⊆*`-decreasing sequence `S`
whose complements are not in `F`, is there a pseudo-intersection `T` of all
`S n` whose complement is also not in `F`? -/
theorem main :
    ∀ F : Filter ℕ, IsRamseyFilter F →
      ∀ S : ℕ → Set ℕ,
        (∀ n : ℕ, (S (n + 1) \ S n).Finite) →
        (∀ n : ℕ, (Set.univ \ S n) ∉ (F.sets : Set (Set ℕ))) →
        ∃ T : Set ℕ,
          (∀ n : ℕ, (T \ S n).Finite) ∧
            (Set.univ \ T) ∉ (F.sets : Set (Set ℕ)) := by
  sorry

end OMA.S_mo_154544

