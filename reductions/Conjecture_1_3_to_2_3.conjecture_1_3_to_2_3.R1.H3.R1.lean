import OMAReductions.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R1

-- The two criteria below remove posets with a nonidentity automorphism and
-- posets admitting an exchange valid on at least two thirds of all extensions.
-- The exchange criterion can apply even when the poset is rigid.
-- The symmetry case is classical (Pouzet); @wispiANt previously formalized it
-- for bijective ranks in wp-1-3-2-3-conjecture.R1. The present argument counts
-- the OrderHom extensions of the original Formal Conjectures statement.
namespace OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R1_H3_R1

def H1 : Prop := ∀ (P : Type) [Finite P] [PartialOrder P] [DecidableEq P]
    (E : Set (P →o ℕ)) (hE : ∀ f, f ∈ E ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (symmetry_or_exchange : (∃ (e : P ≃o P) (x : P), e x ≠ x) ∨
      ∃ x y : P, x ≠ y ∧ 2 * E.ncard ≤
        3 * {f ∈ E | Monotone ((f : P → ℕ) ∘ Equiv.swap x y)}.ncard),
    ∃ x y : P, ({f ∈ E | f x < f y}.ncard / E.ncard : ℚ) ∈ Set.Icc (1/3) (2/3)

def H2 : Prop := ∀ (P : Type) [Finite P] [PartialOrder P] [DecidableEq P]
    (not_total : ¬ Std.Total (α := P) (· ≤ ·))
    (three : ∃ a b c : P, ¬ a ≤ b ∧ ¬ b ≤ a ∧ ¬ a ≤ c ∧ ¬ c ≤ a ∧ ¬ b ≤ c ∧ ¬ c ≤ b)
    (fat : ∃ x : P, 7 ≤ Set.ncard {y : P | ¬ x ≤ y ∧ ¬ y ≤ x})
    (rigid : ∀ (e : P ≃o P) (x : P), e x = x)
    (E : Set (P →o ℕ)) (hE : ∀ f, f ∈ E ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (few_exchanges : ∀ x y : P, x ≠ y → 3 * {f ∈ E |
      Monotone ((f : P → ℕ) ∘ Equiv.swap x y)}.ncard < 2 * E.ncard),
    ∃ x y : P, ({f ∈ E | f x < f y}.ncard / E.ncard : ℚ) ∈ Set.Icc (1/3) (2/3)

theorem main : H1 → H2 → OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R1.H3 := by
  classical
  intro hcase hrest P _ _ hnt three fat E hE
  by_cases moved : ∃ (e : P ≃o P) (x : P), e x ≠ x
  · exact hcase P E hE (Or.inl moved)
  by_cases swap : ∃ x y : P, x ≠ y ∧ 2 * E.ncard ≤
      3 * {f ∈ E | Monotone ((f : P → ℕ) ∘ Equiv.swap x y)}.ncard
  · exact hcase P E hE (Or.inr swap)
  · exact hrest P hnt three fat (fun e x => Classical.byContradiction
      (fun hne => moved ⟨e, x, hne⟩)) E hE
      (fun x y hxy => lt_of_not_ge fun h => swap ⟨x, y, hxy, h⟩)

end OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R1_H3_R1
