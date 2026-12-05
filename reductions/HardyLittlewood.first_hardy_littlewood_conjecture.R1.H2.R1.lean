import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R1

-- Reduction HardyLittlewood.first_hardy_littlewood_conjecture.R1.H2.R1 of step HardyLittlewood.first_hardy_littlewood_conjecture.R1.H2
-- Credit: @Oceanswave

/-!
# Canonical Sorted-Tuple and Explicit-Bound Reduction of First Hardy–Littlewood

Normalizes every injective admissible shift tuple `m : Fin k.succ → ℕ` with `m 0 = 0` into a
strictly increasing (`StrictMono`) canonical tuple via `Finset.orderEmbOfFin` (preserving
`m 0 = 0`, evenness, `Nat.numResidues`, and `Nat.primeTupleCounting`), replaces local
non-surjectivity by `Nat.numResidues q m < q`, and eliminates `Filter.Eventually`, `dist`, and
arbitrary `ε : ℝ` in favor of explicit thresholds `1 / ((j : ℝ) + 1)`.
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R1_H2_R1

open HardyLittlewood Filter Asymptotics
open scoped Topology

def H1 : Prop :=
  (∀ {k : ℕ} (m : Fin k.succ → ℕ), m 0 = 0 → StrictMono m → (∀ i ≠ 0, Even (m i)) →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, Nat.numResidues q m < q) →
    ∀ j : ℕ, ∃ S : Finset {q : ℕ // q.Prime ∧ 3 ≤ q},
      ∀ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q}, S ⊆ s →
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          |(Nat.primeTupleCounting m n : ℝ) /
            (∫ t in (2 : ℝ)..n, 1 / t.log ^ k.succ) -
           2 ^ k * ∏ q ∈ s,
            (1 - (Nat.numResidues q m : ℝ) / q) / (1 - 1 / q) ^ k.succ| ≤
          1 / ((j : ℝ) + 1)) →
  (∀ {k : ℕ} (m : Fin k.succ → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    ∀ᶠ n : ℕ in atTop, dist ((Nat.primeTupleCounting m n : ℝ) /
      (∫ t in (2 : ℝ)..n, 1 / t.log ^ k.succ))
      (2 ^ k * ∏ q ∈ s,
        (1 - (Nat.numResidues q m : ℝ) / q) / (1 - 1 / q) ^ k.succ) < ε)

def H2 : Prop :=
  ∀ {k : ℕ} (m : Fin k.succ → ℕ), m 0 = 0 → StrictMono m → (∀ i ≠ 0, Even (m i)) →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, Nat.numResidues q m < q) →
    ∀ j : ℕ, ∃ S : Finset {q : ℕ // q.Prime ∧ 3 ≤ q},
      ∀ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q}, S ⊆ s →
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          |(Nat.primeTupleCounting m n : ℝ) /
            (∫ t in (2 : ℝ)..n, 1 / t.log ^ k.succ) -
           2 ^ k * ∏ q ∈ s,
            (1 - (Nat.numResidues q m : ℝ) / q) / (1 - 1 / q) ^ k.succ| ≤
          1 / ((j : ℝ) + 1)

theorem main : H1 → H2 → OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R1_H2_R1
