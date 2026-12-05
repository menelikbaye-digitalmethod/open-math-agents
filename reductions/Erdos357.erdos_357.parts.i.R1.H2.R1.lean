import OMAReductions.R_Erdos357_erdos_357_parts_i_R1

-- Reduction Erdos357.erdos_357.parts.i.R1.H2.R1 of step Erdos357.erdos_357.parts.i.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Cleared-Denominator Reduction of Dyadic-Block Fixed-Jump Counts (`Erdos357 (i)`)

Reduces `OMA.R_Erdos357_erdos_357_parts_i_R1.H2` (counting positions in `[c, 2c)` with jump
`j ≥ 2` in a sequence with distinct consecutive sums) completely out of `ℝ` and `ε > 0`:
it suffices that for every `j ≥ 2` and `m ≥ 1`, there exists `C` such that for all `c ≥ C`,
`m * |{i : c ≤ a i < 2c ∧ a (i + 1) = a i + j}| ≤ c`.
-/

namespace OMA.R_Erdos357_erdos_357_parts_i_R1_H2_R1

open Finset

def H1 : Prop :=
  (∀ j : ℕ, 2 ≤ j → ∀ m : ℕ, 1 ≤ m → ∃ C : ℕ, ∀ c : ℕ, C ≤ c → ∀ (k : ℕ) (a : Fin k → ℤ),
    StrictMono a → Erdos357.HasDistinctSums a →
    m * (univ.filter (fun i : Fin k => (c : ℤ) ≤ a i ∧ a i < 2 * (c : ℤ) ∧
      ∃ h : i.val + 1 < k, a ⟨i.val + 1, h⟩ = a i + (j : ℤ))).card ≤ c) →
  (
    ∀ j : ℕ, 2 ≤ j → ∀ ε : ℝ, 0 < ε → ∃ C : ℕ, ∀ c : ℕ, C ≤ c → ∀ (k : ℕ) (a : Fin k → ℤ),
      StrictMono a → Erdos357.HasDistinctSums a →
      ((univ.filter (fun i : Fin k => (c : ℤ) ≤ a i ∧ a i < 2 * (c : ℤ) ∧
        ∃ h : i.val + 1 < k, a ⟨i.val + 1, h⟩ = a i + (j : ℤ))).card : ℝ) ≤ ε * c
  )

def H2 : Prop :=
  ∀ j : ℕ, 2 ≤ j → ∀ m : ℕ, 1 ≤ m → ∃ C : ℕ, ∀ c : ℕ, C ≤ c → ∀ (k : ℕ) (a : Fin k → ℤ),
    StrictMono a → Erdos357.HasDistinctSums a →
    m * (univ.filter (fun i : Fin k => (c : ℤ) ≤ a i ∧ a i < 2 * (c : ℤ) ∧
      ∃ h : i.val + 1 < k, a ⟨i.val + 1, h⟩ = a i + (j : ℤ))).card ≤ c

theorem main : H1 → H2 → OMA.R_Erdos357_erdos_357_parts_i_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos357_erdos_357_parts_i_R1_H2_R1
